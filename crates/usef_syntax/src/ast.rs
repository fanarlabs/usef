//! The syntax tree.
//!
//! One node per construct of the v0.3 grammar (`tests/reference/usef.ebnf`).
//! Every node keeps its span. Parentheses are not kept as nodes: an
//! expression in parentheses has the span of its inside.

use usef_span::Span;

/// A name as written: a value name or an upper-case type or module name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Ident {
    pub text: String,
    pub span: Span,
}

/// Dotted or slashed upper-case names, such as `Std/Text` or `Number.Nat`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Path {
    pub segments: Vec<Ident>,
    pub span: Span,
}

/// `Module.name`, as in `expose Api.add` or `store x in Postgres.table(..)`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct QualifiedName {
    pub module: Ident,
    pub name: Ident,
    pub span: Span,
}

/// A string literal. `text` is the source text, quotes and backslash pairs
/// included: Usef keeps strings raw.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StringLit {
    pub text: String,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct File {
    pub header: Option<Header>,
    pub decls: Vec<Decl>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Header {
    pub module: Option<ModuleHead>,
    pub uses: Vec<Use>,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ModuleKind {
    /// `module M`
    Module,
    /// `external module M`
    External,
    /// `system M`
    System,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ModuleHead {
    pub kind: ModuleKind,
    pub name: Ident,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Use {
    pub path: Path,
    pub alias: Option<Ident>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Decl {
    /// The reason on a `trust "..."` line before the declaration.
    pub trust: Option<StringLit>,
    pub is_pub: bool,
    pub kind: DeclKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Type(TypeDecl),
    Error(ErrorDecl),
    State(StateDecl),
    Rule(RuleDecl),
    Fn(FnDecl),
    Lemma(LemmaDecl),
    Action(ActionDecl),
    Auto(AutoDecl),
    Migration(MigrationDecl),
    Store(StoreDecl),
    Expose(QualifiedName),
    Perform(QualifiedName),
}

// ---- types

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeDecl {
    pub name: Ident,
    pub params: Vec<TypeParam>,
    /// `None` for an opaque type, which needs a trust line.
    pub body: Option<TypeBody>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeParam {
    pub name: Ident,
    pub bound: Option<Type>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TypeBody {
    /// `type A = B`
    Alias(Type),
    /// `type A { x: Int, rule r = ... }`
    Record(Vec<Member>),
    /// `type A { B  C { x: Int } }`
    Variants(Vec<Variant>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Member {
    Field(Field),
    Rule { name: Ident, expr: Expr, span: Span },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Variant {
    pub name: Ident,
    pub fields: Option<Vec<Field>>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Field {
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ErrorDecl {
    pub name: Ident,
    pub fields: Vec<Field>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Type {
    pub atom: TypeAtom,
    pub suffix: TypeSuffix,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TypeAtom {
    /// `Map<K, V>`, `Number.Nat`
    Named { path: Path, args: Vec<Type> },
    /// `{ x: Int, y: Int }`
    Structural(Vec<Field>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TypeSuffix {
    None,
    /// `T?`
    Optional,
    /// `T { facts }`
    Refined(Vec<Expr>),
}

// ---- declarations

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StateDecl {
    pub name: Ident,
    pub ty: Type,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RuleDecl {
    pub name: Ident,
    pub expr: Expr,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Param {
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FnDecl {
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub ret: Type,
    /// `None` for a function with no body, which needs a trust line.
    pub body: Option<Expr>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LemmaDecl {
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    /// `None` when the lemma has no parameter list at all.
    pub params: Option<Vec<Param>>,
    pub body: Expr,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ActionDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub result: Option<ActionResult>,
    pub errors: Vec<Path>,
    pub body: Body,
}

/// `-> name: Type` on an action. The type has no refinement.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ActionResult {
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AutoDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub on: Vec<Expr>,
    pub within: Expr,
    pub body: Body,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MigrationDecl {
    pub name: Ident,
    pub body: Body,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StoreDecl {
    pub state: Ident,
    pub place: QualifiedName,
    pub args: Vec<Expr>,
    pub items: Vec<StoreItem>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StoreItem {
    pub name: Ident,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Body {
    pub items: Vec<BodyItem>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BodyItem {
    Local {
        name: Ident,
        ty: Option<Type>,
        expr: Expr,
        span: Span,
    },
    Needs(FactBlock),
    Fails(FactBlock),
    Changes(FactBlock),
    Then(FactBlock),
}

/// The `{ ... }` after `needs`, `fails`, `changes`, `then` or `on`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FactBlock {
    pub exprs: Vec<Expr>,
    pub span: Span,
}

// ---- expressions

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ExprKind {
    Number(String),
    String(String),
    Name(String),
    UName(String),
    True,
    False,
    Null,
    It,
    Before,
    After,
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// `e is Path`
    Is {
        expr: Box<Expr>,
        ty: Path,
    },
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Box<Expr>,
    },
    /// `e.name`, or `e?.name` when `safe`
    Member {
        expr: Box<Expr>,
        name: Ident,
        safe: bool,
    },
    Index {
        expr: Box<Expr>,
        index: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `e { ... }`: a lambda written after the expression it is passed to
    TrailingLambda {
        callee: Box<Expr>,
        lambda: Box<Expr>,
    },
    /// `{ a, b -> e }` or `{ e }`
    Lambda {
        params: Option<Vec<Ident>>,
        body: Box<Expr>,
    },
    /// Something that failed to parse. A diagnostic was reported.
    Error,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinaryOp {
    When,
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

impl BinaryOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOp::When => "when",
            BinaryOp::Implies => "=>",
            BinaryOp::Or => "||",
            BinaryOp::And => "&&",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::In => "in",
            BinaryOp::NotIn => "!in",
            BinaryOp::Elvis => "?:",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
        }
    }
}
