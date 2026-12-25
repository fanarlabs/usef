//! The checked program: every module, every declaration, every name
//! resolved and every expression typed.
//!
//! `usef_check` builds it from the syntax trees. Later stages (the logic
//! core, code generation, the verifier) read this and never the raw
//! syntax tree.

use std::fmt;

use usef_span::{FileId, Span};

mod ty;

pub use ty::{Fit, Ty};

/// A module of the program, by its index in [`Program::modules`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct ModuleId(pub u32);

/// One declaration: its module and its index in that module's `defs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct DefId {
    pub module: ModuleId,
    pub index: u32,
}

#[derive(Debug, Default)]
pub struct Program {
    pub modules: Vec<Module>,
    pub systems: Vec<System>,
    /// What exposed reads and actions return that holds a collection with
    /// no written size bound: a bound must be proven (`usef consistency`).
    pub size_goals: Vec<SizeGoal>,
}

/// A result that must be proven to hold at most some number of elements.
#[derive(Debug, Clone)]
pub struct SizeGoal {
    /// The exposed read or action.
    pub def: DefId,
    pub span: Span,
    /// Where in the result the collection is, for messages.
    pub at: String,
}

impl Program {
    pub fn module(&self, id: ModuleId) -> &Module {
        &self.modules[id.0 as usize]
    }

    pub fn def(&self, id: DefId) -> &Def {
        &self.module(id.module).defs[id.index as usize]
    }

    /// `Module.name` for a declaration, as messages show it.
    pub fn qualified_name(&self, id: DefId) -> String {
        format!("{}.{}", self.module(id.module).name, self.def(id).name)
    }

    pub fn find_module(&self, path: &str) -> Option<ModuleId> {
        self.modules
            .iter()
            .position(|m| m.path == path)
            .map(|i| ModuleId(i as u32))
    }

    /// Every proof obligation in the program.
    pub fn obligations(&self) -> impl Iterator<Item = &Obligation> {
        self.modules.iter().flat_map(|m| m.obligations.iter())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ModuleKind {
    /// `module M`: implemented by the AI, proven by the verifier.
    Module,
    /// `external module M`: assumed, never implemented by us.
    External,
}

#[derive(Debug)]
pub struct Module {
    /// The name the module declares, such as `Text`.
    pub name: String,
    /// The path other files `use`, such as `Std/Text` or `Todos`.
    pub path: String,
    pub kind: ModuleKind,
    /// Whether this module ships with the compiler (a `Std/` module).
    pub is_std: bool,
    pub file: FileId,
    /// The modules this one uses.
    pub uses: Vec<ModuleId>,
    pub defs: Vec<Def>,
    /// Refinements written in place, referred to by [`Ty::Refined`].
    pub refinements: Vec<Refinement>,
    pub obligations: Vec<Obligation>,
}

impl Module {
    pub fn trust_count(&self) -> usize {
        self.defs.iter().filter(|d| d.trust.is_some()).count()
    }
}

#[derive(Debug)]
pub struct Def {
    pub name: String,
    pub span: Span,
    pub is_pub: bool,
    /// The reason on the `trust` line, without quotes.
    pub trust: Option<String>,
    pub kind: DefKind,
}

#[derive(Debug)]
pub enum DefKind {
    Type(TypeDef),
    Error(ErrorDef),
    State(StateDef),
    Rule(RuleDef),
    Fn(FnDef),
    Lemma(LemmaDef),
    Action(ActionDef),
    Migration(MigrationDef),
    Store(StoreDef),
}

impl DefKind {
    /// What the declaration is, as messages say it.
    pub fn describe(&self) -> &'static str {
        match self {
            DefKind::Type(_) => "type",
            DefKind::Error(_) => "error",
            DefKind::State(_) => "state",
            DefKind::Rule(_) => "rule",
            DefKind::Fn(_) => "fn",
            DefKind::Lemma(_) => "lemma",
            DefKind::Action(a) if a.auto.is_some() => "auto action",
            DefKind::Action(_) => "action",
            DefKind::Migration(_) => "migration",
            DefKind::Store(_) => "store",
        }
    }
}

/// A generic parameter: `T` or `T: Bound`.
#[derive(Debug, Clone)]
pub struct TypeParam {
    pub name: String,
    pub bound: Option<Ty>,
}

#[derive(Debug)]
pub struct TypeDef {
    pub params: Vec<TypeParam>,
    pub body: TypeBody,
}

#[derive(Debug)]
pub enum TypeBody {
    /// No body: a value nobody can look inside. Needs a trust line.
    Opaque,
    /// `type A = B { facts }`: another name for `B`, maybe refined.
    Alias {
        ty: Ty,
        refinement: Option<Refinement>,
    },
    /// `type A { x: Int  rule r = ... }`
    Record {
        fields: Vec<Field>,
        rules: Vec<NamedFact>,
    },
    /// `type A { B  C { x: Int } }`
    Variants(Vec<Variant>),
}

/// `{ facts }` on a type: each fact is a Bool about `it`.
#[derive(Debug, Clone)]
pub struct Refinement {
    pub facts: Vec<Expr>,
}

#[derive(Debug, Clone)]
pub struct Field {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Debug)]
pub struct NamedFact {
    pub name: String,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug)]
pub struct Variant {
    pub name: String,
    pub fields: Option<Vec<Field>>,
    pub span: Span,
}

#[derive(Debug)]
pub struct ErrorDef {
    pub fields: Vec<Field>,
}

#[derive(Debug)]
pub struct StateDef {
    pub ty: Ty,
    /// The store lines whose value reads this state.
    pub stores: Vec<DefId>,
}

#[derive(Debug)]
pub struct RuleDef {
    pub expr: Expr,
}

#[derive(Debug)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Debug)]
pub struct FnDef {
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub ret: Ty,
    /// `None` for an opaque function, which needs a trust line.
    pub body: Option<Expr>,
    /// Whether the function reads state, directly or through another
    /// function of its module.
    pub reads_state: bool,
}

#[derive(Debug)]
pub struct LemmaDef {
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub body: Expr,
}

#[derive(Debug)]
pub struct ActionDef {
    pub params: Vec<Param>,
    pub result: Option<Param>,
    pub errors: Vec<DefId>,
    pub locals: Vec<Local>,
    pub needs: Option<Vec<Expr>>,
    pub fails: Option<Vec<Expr>>,
    pub changes: Option<Vec<Expr>>,
    pub then: Option<Vec<Expr>>,
    /// For an `auto action`: when it is due and how late it may be.
    pub auto: Option<AutoTrigger>,
}

#[derive(Debug)]
pub struct AutoTrigger {
    pub on: Vec<Expr>,
    pub within: Expr,
}

#[derive(Debug)]
pub struct Local {
    pub name: String,
    pub ty: Ty,
    pub expr: Expr,
    /// The action this local calls, when it is a call local.
    pub calls: Option<DefId>,
    pub span: Span,
}

#[derive(Debug)]
pub struct MigrationDef {
    pub changes: Vec<Expr>,
    pub then: Vec<Expr>,
}

/// `store P = E`: the place `P` always holds exactly `E`.
#[derive(Debug)]
pub struct StoreDef {
    /// The one state the value reads.
    pub state: DefId,
    /// The module the place belongs to.
    pub provider: ModuleId,
    /// The place function, such as `Postgres.table`.
    pub place_fn: DefId,
    /// The place: a call of that function, which reads its module's state.
    pub place: Expr,
    /// The value, read from this module's state.
    pub value: Expr,
}

#[derive(Debug)]
pub struct System {
    pub name: String,
    pub file: FileId,
    pub uses: Vec<ModuleId>,
    pub exposes: Vec<DefId>,
    pub performs: Vec<DefId>,
}

// ---- expressions

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
}

/// Which state a state reference reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StateView {
    /// `x` in a rule, fn or lemma, where there is one state.
    Current,
    /// `before.x`
    Before,
    /// `after.x`
    After,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(String),
    Decimal(String),
    String(String),
    Bool(bool),
    Null,
    /// A duration literal such as `10.minutes`, in milliseconds.
    Duration {
        count: Box<Expr>,
        unit: DurationUnit,
    },
    /// A parameter, local, lambda parameter or record field in scope.
    Var(String),
    It,
    State {
        def: DefId,
        view: StateView,
    },
    /// A variant with no fields, such as `Status.Paid`.
    Variant {
        ty: DefId,
        variant: String,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Is {
        expr: Box<Expr>,
        ty: DefId,
        variant: String,
    },
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Box<Expr>,
    },
    /// `E when c` in `fails`.
    When {
        error: Box<Expr>,
        cond: Box<Expr>,
    },
    Field {
        expr: Box<Expr>,
        name: String,
        safe: bool,
    },
    Index {
        expr: Box<Expr>,
        key: Box<Expr>,
    },
    /// A call to a declared function or action.
    Call {
        def: DefId,
        view: StateView,
        type_args: Vec<Ty>,
        args: Vec<Expr>,
    },
    /// A record, error or variant built from its fields in order.
    Construct {
        def: DefId,
        variant: Option<String>,
        args: Vec<Expr>,
    },
    /// A built-in operation such as `.filter`, `.length` or `List.of`.
    Builtin {
        op: Builtin,
        receiver: Option<Box<Expr>>,
        args: Vec<Expr>,
    },
    Lambda {
        params: Vec<String>,
        body: Box<Expr>,
    },
    /// `eventually(condition, within)`
    Eventually {
        cond: Box<Expr>,
        within: Box<Expr>,
    },
    /// Something that failed to check. A diagnostic was reported.
    Error,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DurationUnit {
    Second,
    Minute,
    Hour,
    Day,
}

impl DurationUnit {
    pub fn millis(self) -> u64 {
        match self {
            DurationUnit::Second => 1_000,
            DurationUnit::Minute => 60_000,
            DurationUnit::Hour => 3_600_000,
            DurationUnit::Day => 86_400_000,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    Elvis,
    Add,
    Sub,
    Mul,
    Div,
}

/// Built-in operations on core types and collections.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Builtin {
    // strings
    Length,
    StartsWith,
    EndsWith,
    Contains,
    Matches,
    // decimals
    Scale,
    // collections
    All,
    Any,
    None,
    Filter,
    Find,
    Map,
    Sum,
    Count,
    Size,
    IsDistinct,
    SortedBy,
    Take,
    TakeLast,
    Keys,
    Values,
    /// A set as a list, in no promised order.
    ToList,
    /// A list as a set.
    ToSet,
    /// A list as a map from position (0, 1, ...) to element.
    Indexed,
    /// `.map` whose lambda gives a collection, all of them joined.
    FlatMap,
    Each,
    // collection values
    ListEmpty,
    ListOf,
    SetEmpty,
    SetOf,
    MapEmpty,
}

impl Builtin {
    pub fn name(self) -> &'static str {
        match self {
            Builtin::Length => "length",
            Builtin::StartsWith => "startsWith",
            Builtin::EndsWith => "endsWith",
            Builtin::Contains => "contains",
            Builtin::Matches => "matches",
            Builtin::Scale => "scale",
            Builtin::All => "all",
            Builtin::Any => "any",
            Builtin::None => "none",
            Builtin::Filter => "filter",
            Builtin::Find => "find",
            Builtin::Map => "map",
            Builtin::Sum => "sum",
            Builtin::Count => "count",
            Builtin::Size => "size",
            Builtin::IsDistinct => "isDistinct",
            Builtin::SortedBy => "sortedBy",
            Builtin::Take => "take",
            Builtin::TakeLast => "takeLast",
            Builtin::Keys => "keys",
            Builtin::Values => "values",
            Builtin::ToList => "toList",
            Builtin::ToSet => "toSet",
            Builtin::Indexed => "indexed",
            Builtin::FlatMap => "flatMap",
            Builtin::Each => "each",
            Builtin::ListEmpty => "List.empty",
            Builtin::ListOf => "List.of",
            Builtin::SetEmpty => "Set.empty",
            Builtin::SetOf => "Set.of",
            Builtin::MapEmpty => "Map.empty",
        }
    }
}

// ---- proof obligations

/// Something the checker could not settle by types alone, handed to the
/// verifier: "narrowing by proof" in the spec.
#[derive(Debug, Clone)]
pub struct Obligation {
    pub kind: ObligationKind,
    pub span: Span,
    /// The declaration the expression is in.
    pub def: DefId,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ObligationKind {
    /// The value is not null.
    NonNull,
    /// The value fits this (refined) type.
    Fits(Ty),
    /// The divisor is not zero.
    NonZero,
    /// The value is this variant of its type, so its fields can be read.
    Variant(String),
}

impl fmt::Display for ObligationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ObligationKind::NonNull => write!(f, "not null"),
            ObligationKind::Fits(t) => write!(f, "fits {t:?}"),
            ObligationKind::NonZero => write!(f, "not zero"),
            ObligationKind::Variant(v) => write!(f, "is {v}"),
        }
    }
}

impl Expr {
    /// Call `f` on this expression and every one inside it.
    pub fn visit(&self, f: &mut impl FnMut(&Expr)) {
        f(self);
        match &self.kind {
            ExprKind::Call { args, .. } | ExprKind::Construct { args, .. } => {
                for a in args {
                    a.visit(f);
                }
            }
            ExprKind::Duration { count, .. } => count.visit(f),
            ExprKind::Unary { expr, .. }
            | ExprKind::Is { expr, .. }
            | ExprKind::Field { expr, .. } => expr.visit(f),
            ExprKind::Binary { lhs, rhs, .. } => {
                lhs.visit(f);
                rhs.visit(f);
            }
            ExprKind::If { cond, then, els } => {
                cond.visit(f);
                then.visit(f);
                els.visit(f);
            }
            ExprKind::When { error, cond } => {
                error.visit(f);
                cond.visit(f);
            }
            ExprKind::Index { expr, key } => {
                expr.visit(f);
                key.visit(f);
            }
            ExprKind::Builtin { receiver, args, .. } => {
                if let Some(r) = receiver {
                    r.visit(f);
                }
                for a in args {
                    a.visit(f);
                }
            }
            ExprKind::Lambda { body, .. } => body.visit(f),
            ExprKind::Eventually { cond, within } => {
                cond.visit(f);
                within.visit(f);
            }
            ExprKind::Int(_)
            | ExprKind::Decimal(_)
            | ExprKind::String(_)
            | ExprKind::Bool(_)
            | ExprKind::Null
            | ExprKind::Var(_)
            | ExprKind::It
            | ExprKind::State { .. }
            | ExprKind::Variant { .. }
            | ExprKind::Error => {}
        }
    }
}

impl Def {
    /// The expressions a declaration is written with, outermost only.
    pub fn exprs(&self) -> Vec<&Expr> {
        match &self.kind {
            DefKind::Fn(f) => f.body.iter().collect(),
            DefKind::Rule(r) => vec![&r.expr],
            DefKind::Lemma(l) => vec![&l.body],
            DefKind::Action(a) => {
                let mut out: Vec<&Expr> = a.locals.iter().map(|l| &l.expr).collect();
                for part in [&a.needs, &a.fails, &a.changes, &a.then] {
                    out.extend(part.iter().flatten());
                }
                if let Some(auto) = &a.auto {
                    out.extend(&auto.on);
                    out.push(&auto.within);
                }
                out
            }
            DefKind::Migration(m) => m.changes.iter().chain(&m.then).collect(),
            DefKind::Store(s) => vec![&s.place, &s.value],
            _ => Vec::new(),
        }
    }
}
