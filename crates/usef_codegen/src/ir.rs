//! The target-neutral description of what to generate.
//!
//! Every backend (TypeScript now, others later) renders this and nothing
//! else, so it holds only what any target needs: declarations with their
//! names resolved, types with their representation chosen, and the
//! checks and pure functions as small expression trees. A backend never
//! looks at the checked program itself.

/// Everything generated for one project.
#[derive(Clone, Debug, Default)]
pub struct Package {
    pub modules: Vec<Module>,
    pub systems: Vec<System>,
}

/// A module, by its path: `Todos`, `Std/Number`.
#[derive(Clone, Debug)]
pub struct Module {
    pub path: String,
    /// The name its declarations are qualified with: `Todos`, `Number`.
    pub name: String,
    pub kind: ModuleKind,
    /// Paths of the modules its declarations refer to.
    pub imports: Vec<String>,
    pub types: Vec<TypeDecl>,
    /// Refinements written in place, by index.
    pub refinements: Vec<Vec<Check>>,
    pub errors: Vec<ErrorDecl>,
    pub functions: Vec<Function>,
    /// The module's state, which an implementation reads and writes
    /// through a store. Empty for an external module.
    pub states: Vec<StateDecl>,
    /// What an implementation provides: actions, and public functions
    /// that read state.
    pub operations: Vec<Operation>,
    /// The module's trusted lemmas, which a build can run (see [`Fact`]).
    pub facts: Vec<Fact>,
}

/// A trusted lemma, as something a build can run: its parameters mean
/// "for every", so it is checked on every possible input when they can be
/// listed and are few enough, and on samples otherwise.
#[derive(Clone, Debug)]
pub struct Fact {
    /// `foldTwice`.
    pub name: String,
    /// The reason on its `trust` line.
    pub reason: String,
    pub params: Vec<(Field, Domain)>,
    /// The lemma's body, a Bool. `None` when it can't run, with why.
    pub body: Result<Expr, String>,
    /// It calls its own external module's functions, so it runs against
    /// a provider: the package's own before publishing, or a project's
    /// own setup.
    pub provider: bool,
}

/// The inputs a fact's parameter can take, as far as a build can list
/// them. Every value is also checked against the parameter's type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Domain {
    Bool,
    /// The variants of a union without fields.
    Tags(Vec<String>),
    /// Whole numbers from `lo` to `hi`.
    IntRange(i128, i128),
    /// One code point: every one of them.
    Char,
    /// Any whole number: samples.
    Int,
    /// Any text: every single code point, known troublemakers, and a
    /// fixed set of mixed strings.
    Text,
    /// Any decimal: samples.
    Decimal,
    /// Lists of the inner values: samples.
    List(Box<Domain>),
}

impl Domain {
    /// How many values it has, when it can be listed.
    pub fn size(&self) -> Option<u128> {
        match self {
            Domain::Bool => Some(2),
            Domain::Tags(t) => Some(t.len() as u128),
            Domain::IntRange(lo, hi) => Some((hi - lo + 1).max(0) as u128),
            // U+0001 to U+10FFFF without the surrogates
            Domain::Char => Some(0x10FFFF - 2048),
            Domain::Int | Domain::Text | Domain::Decimal | Domain::List(_) => None,
        }
    }
}

/// The most input combinations a fact runs on before it uses samples.
pub const EVERY_CASE_LIMIT: u128 = 2_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleKind {
    /// Implemented by the AI, proven by the verifier.
    Module,
    /// Provided from outside; its contract is assumed.
    External,
    /// Ships with the compiler.
    Std,
}

/// A reference to a declaration of some module.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Path {
    pub module: String,
    pub name: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    /// A whole number. `Small` fits a 64-bit float exactly (|n| < 2^53),
    /// as the type's own facts prove; `Big` may not.
    Int(IntRepr),
    Decimal,
    String,
    Bool,
    Id,
    /// Milliseconds since 1970 (UTC).
    Time,
    /// Milliseconds.
    Duration,
    List(Box<Type>),
    Set(Box<Type>),
    Map(Box<Type>, Box<Type>),
    Optional(Box<Type>),
    /// A declared type or error, with its type arguments.
    Named {
        path: Path,
        args: Vec<Type>,
    },
    /// `{ a: T, b: U }` written in place.
    Record(Vec<Field>),
    /// A refinement written in place, such as on a parameter: the base
    /// type, and the module's in-place refinement by index (see
    /// [`Module::refinements`]).
    InPlace {
        base: Box<Type>,
        module: String,
        index: usize,
    },
    /// A generic parameter of the declaration.
    Param(String),
    /// Anything: what the checker left unknown, such as the elements of
    /// an empty list.
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntRepr {
    Small,
    Big,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: String,
    pub params: Vec<String>,
    pub body: TypeBody,
}

#[derive(Clone, Debug)]
pub enum TypeBody {
    /// Another name for a type, with nothing more to check.
    Alias(Type),
    /// A type with facts every value meets: a validated, distinct type.
    Refined { base: Type, checks: Vec<Check> },
    /// Fields, and rules every value meets.
    Record {
        fields: Vec<Field>,
        checks: Vec<Check>,
    },
    /// One of several variants, each maybe with fields.
    Union(Vec<Variant>),
    /// A value only its provider can look inside.
    Opaque,
}

#[derive(Clone, Debug)]
pub struct Variant {
    pub name: String,
    pub fields: Option<Vec<Field>>,
}

/// A fact a value must meet, about `it` (a refinement) or about the
/// record's fields (a record rule).
#[derive(Clone, Debug)]
pub struct Check {
    /// The rule's name, or `refinement`.
    pub name: String,
    /// The fact as written, for messages.
    pub text: String,
    pub expr: Expr,
}

#[derive(Clone, Debug)]
pub struct ErrorDecl {
    pub name: String,
    pub fields: Vec<Field>,
}

/// A pure function: generated in full, since its body is the contract.
#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub is_pub: bool,
    pub type_params: Vec<String>,
    pub params: Vec<Field>,
    pub ret: Type,
    /// `None` for a function without a body, which the target's runtime
    /// provides (Std) or the module's provider does.
    pub body: Option<Expr>,
    /// The reason on its `trust` line, if it has one.
    pub trust: Option<String>,
}

#[derive(Clone, Debug)]
pub struct StateDecl {
    pub name: String,
    pub ty: Type,
    /// Where it lives: its store block.
    pub store: Option<StoreDecl>,
}

/// A store block: which storage module keeps a state, and how each part
/// of it becomes the module's cells. The generated code converts values;
/// it never reads or saves (the implementation calls the storage module).
#[derive(Clone, Debug)]
pub struct StoreDecl {
    /// The storage module's path: `Postgres`.
    pub provider: String,
    /// The place, such as `Postgres.table("todos")`.
    pub place: Expr,
    pub shape: StoreShape,
    /// Each line but a field equal to the key: `key`, `value` or a
    /// record field, its type, and its column.
    pub columns: Vec<(String, Type, Expr)>,
    /// Record fields written `= key`.
    pub key_fields: Vec<String>,
    /// The storage module keeps rows in tables: its `Ref` is
    /// `{ table, key: Cell }`, its `Row` maps a column's `name` to a cell,
    /// and its place and columns have a `name`. Then rows and refs are
    /// generated too.
    pub tables: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreShape {
    /// A map of records: key and fields.
    Records { key: Type, record: Type },
    /// A map of plain values.
    Values { key: Type, value: Type },
    /// A set: keys only.
    Keys { key: Type },
    /// One value.
    Single { value: Type },
}

/// A method an implementation provides.
#[derive(Clone, Debug)]
pub struct Operation {
    pub name: String,
    pub kind: OperationKind,
    pub params: Vec<Field>,
    /// The result, if any.
    pub result: Option<Type>,
    /// The errors it can return, in the order written.
    pub errors: Vec<Path>,
    /// The modules it reaches (its own included, when it touches its
    /// state), by path. Std modules never appear: they are pure.
    pub needs: Vec<String>,
    /// In an external module, the trust line its answers rest on: its own,
    /// or that of the state it reads.
    pub trust: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperationKind {
    Action,
    /// An action the system runs on its own when its `on` facts hold.
    Auto,
    /// A public function that reads state.
    Query,
}

/// A system: which operations it offers at its door, and which it runs.
#[derive(Clone, Debug)]
pub struct System {
    pub name: String,
    /// Operations callers can invoke with raw input.
    pub exposes: Vec<Path>,
    /// Automatic actions it runs.
    pub performs: Vec<Path>,
}

/// An expression, typed. Only what checks and pure functions use.
#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    /// A whole number as written, without `_`.
    Int(String),
    /// A decimal as written, without `_`.
    Decimal(String),
    String(String),
    Bool(bool),
    Null,
    /// A parameter, lambda parameter or record field in scope.
    Var(String),
    /// The value a refinement is about.
    It,
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// `x ?: y`
    Else {
        value: Box<Expr>,
        fallback: Box<Expr>,
    },
    /// `x is T.V`
    Is {
        expr: Box<Expr>,
        variant: String,
    },
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Box<Expr>,
    },
    /// `x.f`, or `x?.f` when `safe`.
    Field {
        expr: Box<Expr>,
        name: String,
        safe: bool,
    },
    /// `m[k]`: null when absent.
    Lookup {
        map: Box<Expr>,
        key: Box<Expr>,
    },
    /// A pure function.
    Call {
        path: Path,
        args: Vec<Expr>,
    },
    /// A record or error from its fields in order, or a variant.
    Construct {
        path: Path,
        variant: Option<String>,
        args: Vec<Expr>,
    },
    /// A built-in operation; `receiver` is the value before the dot.
    Builtin {
        op: Builtin,
        receiver: Option<Box<Expr>>,
        args: Vec<Expr>,
    },
    Lambda {
        params: Vec<String>,
        body: Box<Expr>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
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
    Add,
    Sub,
    Mul,
    Div,
}

/// The same operations the language has, by name.
pub use usef_hir::Builtin;
