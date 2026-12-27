//! The verifier's view of an implementation: action bodies as a small
//! language of statements and expressions, the same for every source
//! language. A front end (such as `usef_verify_ts`) parses the code and
//! lowers it to this; names are kept as written, and their meaning comes
//! from the contract when the body is verified.

use usef_span::{FileId, Span};

/// One implementation file: the module it implements and its methods.
#[derive(Clone, Debug)]
pub struct Impl {
    pub file: FileId,
    /// The contract module, as the code names it (`Todos`).
    pub module: String,
    /// Import aliases: the name used in code and the module file it names
    /// (`Todos` → `todos`, `$` → `runtime`).
    pub imports: Vec<(String, String)>,
    pub methods: Vec<Method>,
    /// Plain functions of the file, which the methods call.
    pub helpers: Vec<Helper>,
    /// Where the implementation object is declared.
    pub span: Span,
}

/// One operation of the module: `add(ctx, title) { ... }`.
#[derive(Clone, Debug)]
pub struct Method {
    pub name: String,
    /// The parameters as written, `ctx` first.
    pub params: Vec<String>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

/// A plain function of the implementation file:
/// `function row(ctx: Ctx, t: Todos.Todo): Postgres.Row { ... }`. A call
/// to it runs its body in place.
#[derive(Clone, Debug)]
pub struct Helper {
    pub name: String,
    /// The parameters, with their types where the verifier needs them.
    pub params: Vec<(String, Option<TypeRef>)>,
    pub ret: Option<TypeRef>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    /// `const x: T = e`, or `let`.
    Let {
        name: String,
        ty: Option<TypeRef>,
        value: Expr,
        mutable: bool,
    },
    /// `x = e` for a `let`.
    Assign {
        name: String,
        value: Expr,
    },
    If {
        cond: Expr,
        then: Vec<Stmt>,
        els: Vec<Stmt>,
    },
    Return(Expr),
    /// `while (true) { ... }`: the body runs again until it returns or
    /// throws.
    Loop(Vec<Stmt>),
    /// `for (const x of e) { ... }`.
    ForOf {
        name: String,
        iter: Expr,
        body: Vec<Stmt>,
    },
    /// `throw e`: the request stops with a defect.
    Throw(Expr),
    /// An expression run for what it does: `await store.put(k, v)`.
    Expr(Expr),
}

/// A type as written: a dotted name and its arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeRef {
    pub path: Vec<String>,
    pub args: Vec<TypeRef>,
    /// `T | null`.
    pub nullable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Null,
    /// `undefined`, and `void 0`.
    Undefined,
    Bool(bool),
    /// A number literal, as written (`1_000` without the underscores).
    Number(String),
    BigInt(String),
    String(String),
    Var(String),
    /// `e.name`, or `e?.name`.
    Field {
        expr: Box<Expr>,
        name: String,
        optional: bool,
    },
    /// `e[i]`.
    Index {
        expr: Box<Expr>,
        index: Box<Expr>,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// `c ? a : b`.
    Cond {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Box<Expr>,
    },
    /// `f(args)`, where `f` is any expression (`ctx.Clock.now`, `$.ok`).
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
        /// The type arguments written at the call (`f<T>(..)`).
        type_args: Vec<TypeRef>,
        optional: bool,
    },
    Await(Box<Expr>),
    /// `new C(args)`, where `C` is any expression (`Map`, `$.Defect`).
    New {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `{ a: e, ...r }`, in order.
    Object(Vec<Prop>),
    Array(Vec<Expr>),
    /// `(a, [k, v]) => e`.
    Arrow {
        params: Vec<Pattern>,
        body: Box<Expr>,
    },
    /// `e as T`.
    As {
        expr: Box<Expr>,
        ty: TypeRef,
    },
    /// `e!`.
    NonNull(Box<Expr>),
}

#[derive(Clone, Debug)]
pub enum Prop {
    Field { name: String, value: Expr },
    Spread(Expr),
}

/// A parameter of an arrow function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Name(String),
    /// `[k, v]`, with holes as `None`.
    Tuple(Vec<Option<String>>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    /// `===` (and `==`, which the front end rejects except with `null`).
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// `??`.
    Coalesce,
    Add,
    Sub,
    Mul,
    Div,
}
