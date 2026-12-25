//! Built-in operations on strings, numbers and collections, and the
//! collection values `List.of(...)` and friends.

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, Builtin, ExprKind, ObligationKind, Ty};
use usef_span::Span;
use usef_syntax::ast;

use crate::Checker;
use crate::codes::*;
use crate::expr::{Cx, Place, err, mk};
use crate::types::Num;

const METHODS: &[&str] = &[
    "startsWith",
    "endsWith",
    "contains",
    "matches",
    "all",
    "any",
    "none",
    "filter",
    "find",
    "map",
    "flatMap",
    "sum",
    "count",
    "isDistinct",
    "sortedBy",
    "take",
    "takeLast",
    "each",
];

const BANNED: &[&str] = &[
    "indexOf",
    "charAt",
    "substring",
    "replace",
    "toUpperCase",
    "toLowerCase",
    "split",
    "toInt",
    "toString",
    "parse",
];

pub(crate) fn is_method(n: &str) -> bool {
    METHODS.contains(&n)
}

/// What a collection holds: the element type of a list or set, or the
/// key and value types of a map.
enum Coll {
    List(Ty),
    Set(Ty),
    Map(Ty, Ty),
}

impl<'p> Checker<'p> {
    /// `x.length`, `x.size`, `x.scale`, `m.keys`, `m.values`. `None` if
    /// `name` is not a property of the value.
    pub(crate) fn property(
        &mut self,
        _cx: &Cx,
        x: hir::Expr,
        name: &str,
        span: Span,
        optional: bool,
    ) -> Option<hir::Expr> {
        let base = self.base(x.ty.non_null());
        let (op, ty) = match (name, &base) {
            ("length", Ty::String) => (Builtin::Length, Ty::Int),
            ("scale", Ty::Decimal | Ty::Int) => (Builtin::Scale, Ty::Int),
            ("size", Ty::List(_) | Ty::Set(_) | Ty::Map(..)) => (Builtin::Size, Ty::Int),
            ("keys", Ty::Map(k, _)) => (Builtin::Keys, Ty::Set(k.clone())),
            ("values", Ty::Map(_, v)) => (Builtin::Values, Ty::List(v.clone())),
            ("toList", Ty::Set(v)) => (Builtin::ToList, Ty::List(v.clone())),
            ("toSet", Ty::List(v)) => (Builtin::ToSet, Ty::Set(v.clone())),
            ("indexed", Ty::List(v)) => (Builtin::Indexed, Ty::Map(Box::new(Ty::Int), v.clone())),
            _ => return None,
        };
        let ty = if optional { ty.optional() } else { ty };
        Some(mk(
            ExprKind::Builtin {
                op,
                receiver: Some(Box::new(x)),
                args: Vec::new(),
            },
            ty,
            span,
        ))
    }

    /// `x.name(args)`, with a trailing lambda as the last argument.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn method(
        &mut self,
        cx: &mut Cx,
        recv: hir::Expr,
        name: &'p ast::Ident,
        safe: bool,
        args: Vec<&'p ast::Expr>,
        span: Span,
        _expected: Option<&Ty>,
    ) -> hir::Expr {
        if recv.ty.is_unknown() {
            for a in args {
                if let ast::ExprKind::Lambda { .. } = a.kind {
                    continue;
                }
                self.expr(cx, a, None);
            }
            return err(span);
        }
        let n = name.text.as_str();
        let optional = match &recv.ty {
            Ty::Optional(_) if safe => true,
            Ty::Optional(_) => {
                self.obligation(cx, ObligationKind::NonNull, recv.span);
                false
            }
            _ => false,
        };
        let base = self.base(recv.ty.non_null());
        let wrap = |t: Ty| if optional { t.optional() } else { t };
        if matches!(
            n,
            "length" | "size" | "scale" | "keys" | "values" | "toList" | "toSet" | "indexed"
        ) {
            let h = self.show(&recv.ty);
            let has = self.property(cx, recv.clone(), n, span, optional).is_some();
            let msg = if has {
                format!("`.{n}` is a property; write it without parentheses")
            } else {
                format!("`{h}` has no `.{n}`")
            };
            self.report(Diagnostic::error(NOT_CALLABLE, msg).primary(name.span, "not called"));
            return err(span);
        }
        if base == Ty::String {
            return match n {
                "startsWith" | "endsWith" | "contains" | "matches" => {
                    let op = match n {
                        "startsWith" => Builtin::StartsWith,
                        "endsWith" => Builtin::EndsWith,
                        "contains" => Builtin::Contains,
                        _ => Builtin::Matches,
                    };
                    if !self.arg_count(n, &args, 1, span) {
                        return err(span);
                    }
                    if op == Builtin::Matches && !matches!(args[0].kind, ast::ExprKind::String(_)) {
                        self.report(
                            Diagnostic::error(
                                PATTERN,
                                "the pattern of `.matches` is a string literal",
                            )
                            .primary(args[0].span, "computed patterns are not allowed")
                            .note("write the pattern in place, as in `.matches(\"[A-Z]{3}\")`"),
                        );
                    }
                    let a = self.expect(cx, args[0], &Ty::String, "the argument");
                    if op == Builtin::Matches
                        && let ExprKind::String(p) = &a.kind
                        && let Some(problem) = pattern_problem(p)
                    {
                        self.report(
                            Diagnostic::error(PATTERN, format!("this pattern uses {problem}"))
                                .primary(a.span, "not allowed in a Usef pattern")
                                .note("patterns match the whole string and use only classes, `.`, `*` `+` `?`, `{n}`, `{m,n}`, `|` and groups"),
                        );
                    }
                    mk(
                        ExprKind::Builtin {
                            op,
                            receiver: Some(Box::new(recv)),
                            args: vec![a],
                        },
                        wrap(Ty::Bool),
                        span,
                    )
                }
                _ => self.no_method(&recv.ty, name),
            };
        }
        let coll = match base {
            Ty::List(t) => Coll::List(*t),
            Ty::Set(t) => Coll::Set(*t),
            Ty::Map(k, v) => Coll::Map(*k, *v),
            _ => return self.no_method(&recv.ty, name),
        };
        let params = match &coll {
            Coll::List(t) | Coll::Set(t) => vec![t.clone()],
            Coll::Map(k, v) => vec![k.clone(), v.clone()],
        };
        let elem = match &coll {
            Coll::List(t) | Coll::Set(t) => Some(t.clone()),
            Coll::Map(..) => None,
        };
        let same = self.base(recv.ty.non_null());
        let (op, out_args, ty) = match n {
            "all" | "any" | "none" | "filter" | "count" | "find" => {
                if !self.arg_count(n, &args, 1, span) {
                    return err(span);
                }
                let l = self.lambda(cx, args[0], &params, n, true);
                let (op, ty) = match n {
                    "all" => (Builtin::All, Ty::Bool),
                    "any" => (Builtin::Any, Ty::Bool),
                    "none" => (Builtin::None, Ty::Bool),
                    "filter" => (Builtin::Filter, same),
                    "count" => (Builtin::Count, Ty::Int),
                    _ => match &elem {
                        Some(t) => (Builtin::Find, t.clone().optional()),
                        None => {
                            self.report(
                                Diagnostic::error(NO_FIELD, "a map has no `.find`").primary(
                                    name.span,
                                    "use `.filter` or look up a key with `m[k]`",
                                ),
                            );
                            return err(span);
                        }
                    },
                };
                (op, vec![l], ty)
            }
            "map" => {
                if !self.arg_count(n, &args, 1, span) {
                    return err(span);
                }
                let l = self.lambda(cx, args[0], &params, n, false);
                let out = l.ty.clone();
                let ty = match coll {
                    Coll::Set(_) => Ty::Set(Box::new(out)),
                    _ => Ty::List(Box::new(out)),
                };
                (Builtin::Map, vec![l], ty)
            }
            "flatMap" => {
                if !self.arg_count(n, &args, 1, span) {
                    return err(span);
                }
                let l = self.lambda(cx, args[0], &params, n, false);
                let out = match self.base(&l.ty) {
                    Ty::List(t) | Ty::Set(t) => *t,
                    t if t.is_unknown() => Ty::Error,
                    _ => {
                        let h = self.show(&l.ty);
                        self.report(
                            Diagnostic::error(
                                MISMATCH,
                                format!("the lambda of `.flatMap` gives `{h}`"),
                            )
                            .primary(l.span, "expected a list or a set")
                            .note("`.flatMap` joins the collections its lambda gives; use `.map` for one value each"),
                        );
                        Ty::Error
                    }
                };
                let ty = match coll {
                    Coll::Set(_) => Ty::Set(Box::new(out)),
                    _ => Ty::List(Box::new(out)),
                };
                (Builtin::FlatMap, vec![l], ty)
            }
            "sum" => {
                let (args_out, num_ty) = match args.len() {
                    0 => match &elem {
                        Some(t) => (Vec::new(), t.clone()),
                        None => {
                            self.report(
                                Diagnostic::error(LAMBDA, "summing a map needs a lambda")
                                    .primary(span, "as in `m.sum { (k, v) -> v }`"),
                            );
                            return err(span);
                        }
                    },
                    1 => {
                        let l = self.lambda(cx, args[0], &params, n, false);
                        let t = l.ty.clone();
                        (vec![l], t)
                    }
                    _ => {
                        self.arg_count(n, &args, 1, span);
                        return err(span);
                    }
                };
                let num_ty = match &num_ty {
                    Ty::Optional(t) => {
                        self.obligation(cx, ObligationKind::NonNull, span);
                        (**t).clone()
                    }
                    t => t.clone(),
                };
                let ty = match self.num(&num_ty) {
                    Some(Num::Int) => Ty::Int,
                    Some(Num::Decimal) => Ty::Decimal,
                    None if num_ty.is_unknown() => Ty::Error,
                    None => {
                        let h = self.show(&num_ty);
                        self.report(
                            Diagnostic::error(OPERATOR, format!("`.sum` adds numbers, not `{h}`"))
                                .primary(span, "not numbers"),
                        );
                        Ty::Error
                    }
                };
                (Builtin::Sum, args_out, ty)
            }
            "isDistinct" => {
                if !self.arg_count(n, &args, 0, span) {
                    return err(span);
                }
                (Builtin::IsDistinct, Vec::new(), Ty::Bool)
            }
            "sortedBy" => {
                if !self.arg_count(n, &args, 1, span) {
                    return err(span);
                }
                let l = self.lambda(cx, args[0], &params, n, false);
                let key = self.base(l.ty.non_null());
                if !(key.is_unknown()
                    || self.num(&key).is_some()
                    || matches!(key, Ty::String | Ty::Time | Ty::Duration))
                {
                    let h = self.show(&l.ty);
                    self.report(
                        Diagnostic::error(
                            OPERATOR,
                            format!("`.sortedBy` needs an ordered key, not `{h}`"),
                        )
                        .primary(l.span, "sort by a number, string, time or duration"),
                    );
                }
                let ty = match &elem {
                    Some(t) => Ty::List(Box::new(t.clone())),
                    None => {
                        self.report(
                            Diagnostic::error(NO_FIELD, "a map has no order")
                                .primary(name.span, "sort its `.keys` or `.values`"),
                        );
                        return err(span);
                    }
                };
                (Builtin::SortedBy, vec![l], ty)
            }
            "take" | "takeLast" => {
                if !self.arg_count(n, &args, 1, span) {
                    return err(span);
                }
                let a = self.expect(cx, args[0], &Ty::Int, "the count");
                let ty = match (&coll, &elem) {
                    (Coll::List(_), Some(t)) => Ty::List(Box::new(t.clone())),
                    _ => {
                        self.report(
                            Diagnostic::error(
                                NO_FIELD,
                                format!("only a list has `.{n}`, because only a list has an order"),
                            )
                            .primary(name.span, "sort it first with `.sortedBy { ... }`"),
                        );
                        return err(span);
                    }
                };
                let op = if n == "take" {
                    Builtin::Take
                } else {
                    Builtin::TakeLast
                };
                (op, vec![a], ty)
            }
            "each" => {
                if cx.place != Place::Changes {
                    self.report(
                        Diagnostic::error(NOT_HERE, "`.each` is only written in `changes`")
                            .primary(name.span, "it lists many locations at once"),
                    );
                }
                return err(span);
            }
            _ => return self.no_method(&recv.ty, name),
        };
        let ty = wrap(ty);
        mk(
            ExprKind::Builtin {
                op,
                receiver: Some(Box::new(recv)),
                args: out_args,
            },
            ty,
            span,
        )
    }

    fn no_method(&mut self, ty: &Ty, name: &ast::Ident) -> hir::Expr {
        let n = name.text.as_str();
        let h = self.show(ty);
        let mut d = Diagnostic::error(NO_FIELD, format!("`{h}` has no operation `.{n}`"))
            .primary(name.span, "unknown");
        if BANNED.contains(&n) {
            d = d.note("Usef leaves this out on purpose so every contract stays provable; see Strings in the spec, and Std/Text");
        }
        self.report(d);
        err(name.span)
    }

    fn arg_count(&mut self, n: &str, args: &[&ast::Expr], want: usize, span: Span) -> bool {
        if args.len() == want {
            return true;
        }
        let msg = match want {
            0 => format!("`.{n}()` takes no arguments"),
            1 => format!("`.{n}` takes one argument"),
            k => format!("`.{n}` takes {k} arguments"),
        };
        self.report(
            Diagnostic::error(ARG_COUNT, msg).primary(span, format!("{} given", args.len())),
        );
        false
    }

    /// A lambda passed to a collection operation. `params` are the types
    /// of its parameters: one for a list or set, key and value for a map.
    pub(crate) fn lambda(
        &mut self,
        cx: &mut Cx,
        a: &'p ast::Expr,
        params: &[Ty],
        op: &str,
        is_fact: bool,
    ) -> hir::Expr {
        let ast::ExprKind::Lambda {
            params: names,
            body,
        } = &a.kind
        else {
            self.report(
                Diagnostic::error(LAMBDA, format!("`.{op}` takes a lambda"))
                    .primary(a.span, "not a lambda")
                    .note(format!("as in `.{op} {{ it ... }}`")),
            );
            self.expr(cx, a, None);
            return err(a.span);
        };
        let (bound, it): (Vec<(String, Ty)>, Option<Ty>) = match names {
            Some(names) => {
                if names.len() != params.len() {
                    let want = if params.len() == 2 {
                        "a lambda over a map has two parameters, the key and the value: `{ (k, v) -> ... }`"
                    } else {
                        "this lambda has one parameter"
                    };
                    self.report(
                        Diagnostic::error(
                            LAMBDA,
                            format!("this lambda names {} parameters", names.len()),
                        )
                        .primary(a.span, "wrong number of parameters")
                        .note(want),
                    );
                    return err(a.span);
                }
                (
                    names
                        .iter()
                        .map(|n| n.text.clone())
                        .zip(params.iter().cloned())
                        .collect(),
                    None,
                )
            }
            None if params.len() == 1 => (Vec::new(), Some(params[0].clone())),
            None => {
                self.report(
                    Diagnostic::error(LAMBDA, "a lambda over a map names its key and value")
                        .primary(a.span, "`it` would be ambiguous")
                        .note("write `{ (k, v) -> ... }`"),
                );
                return err(a.span);
            }
        };
        let names: Vec<String> = if bound.is_empty() {
            vec!["it".into()]
        } else {
            bound.iter().map(|(n, _)| n.clone()).collect()
        };
        let nvars = cx.vars.len();
        cx.vars.extend(bound);
        if let Some(t) = &it {
            cx.it.push(t.clone());
        }
        let b = if is_fact {
            self.fact(cx, body)
        } else {
            self.expr(cx, body, None)
        };
        if it.is_some() {
            cx.it.pop();
        }
        cx.vars.truncate(nvars);
        let ty = b.ty.clone();
        mk(
            ExprKind::Lambda {
                params: names,
                body: Box::new(b),
            },
            ty,
            a.span,
        )
    }

    /// `List.empty()`, `List.of(a, b)`, `Set.empty()`, `Set.of(a, b)`,
    /// `Map.empty()`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn static_builtin(
        &mut self,
        cx: &mut Cx,
        coll: &str,
        m: &str,
        name_span: Span,
        args: Vec<&'p ast::Expr>,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        let want = expected.map(|t| self.base(t.non_null()));
        let (op, ty) = match (coll, m) {
            ("List", "empty") | ("Set", "empty") | ("Map", "empty") => {
                if !args.is_empty() {
                    self.report(
                        Diagnostic::error(
                            ARG_COUNT,
                            format!("`{coll}.empty()` takes no arguments"),
                        )
                        .primary(span, "nothing goes here"),
                    );
                }
                let ty = match (coll, want) {
                    ("List", Some(Ty::List(t))) => Ty::List(t),
                    ("Set", Some(Ty::Set(t))) => Ty::Set(t),
                    ("Map", Some(Ty::Map(k, v))) => Ty::Map(k, v),
                    ("List", _) => Ty::List(Box::new(Ty::Any)),
                    ("Set", _) => Ty::Set(Box::new(Ty::Any)),
                    _ => Ty::Map(Box::new(Ty::Any), Box::new(Ty::Any)),
                };
                let op = match coll {
                    "List" => Builtin::ListEmpty,
                    "Set" => Builtin::SetEmpty,
                    _ => Builtin::MapEmpty,
                };
                return mk(
                    ExprKind::Builtin {
                        op,
                        receiver: None,
                        args: Vec::new(),
                    },
                    ty,
                    span,
                );
            }
            ("List", "of") | ("Set", "of") => {
                let hint = match &want {
                    Some(Ty::List(t)) | Some(Ty::Set(t)) => Some((**t).clone()),
                    _ => None,
                };
                if args.is_empty() {
                    self.report(
                        Diagnostic::error(
                            ARG_COUNT,
                            format!("`{coll}.of` needs at least one value"),
                        )
                        .primary(span, format!("for none, write `{coll}.empty()`")),
                    );
                    return err(span);
                }
                let mut xs: Vec<hir::Expr> = Vec::new();
                let mut elem = Ty::Any;
                for a in args {
                    let x = self.expr(cx, a, hint.as_ref());
                    match self.join(&elem, &x.ty) {
                        Some(t) => elem = t,
                        None => {
                            let (e, h) = (self.show(&elem), self.show(&x.ty));
                            self.report(
                                Diagnostic::error(
                                    MISMATCH,
                                    format!("this is `{h}`, but the values before it are `{e}`"),
                                )
                                .primary(x.span, "a different type"),
                            );
                        }
                    }
                    xs.push(x);
                }
                if let Some(h) = hint {
                    for x in &xs {
                        self.require_fit(cx, x, &h, "this value");
                    }
                    elem = h;
                }
                let (op, ty) = if coll == "List" {
                    (Builtin::ListOf, Ty::List(Box::new(elem)))
                } else {
                    (Builtin::SetOf, Ty::Set(Box::new(elem)))
                };
                return mk(
                    ExprKind::Builtin {
                        op,
                        receiver: None,
                        args: xs,
                    },
                    ty,
                    span,
                );
            }
            _ => (None::<Builtin>, Ty::Error),
        };
        let _ = (op, ty);
        self.report(
            Diagnostic::error(UNKNOWN_NAME, format!("`{coll}` has no `{m}`"))
                .primary(name_span, "unknown")
                .note("collection values are `List.empty()`, `List.of(a, b)`, `Set.empty()`, `Set.of(a, b)` and `Map.empty()`"),
        );
        err(span)
    }
}

/// The first feature a pattern uses that Usef patterns leave out, if any.
fn pattern_problem(p: &str) -> Option<&'static str> {
    let chars: Vec<char> = p.chars().collect();
    let mut i = 0;
    let mut in_class = false;
    while i < chars.len() {
        let c = chars[i];
        match c {
            '\\' => {
                let Some(&n) = chars.get(i + 1) else {
                    return Some("a backslash at the end");
                };
                match n {
                    'n' | 'r' | 't' | 's' | 'x' | 'u' => {}
                    'd' | 'w' | 'b' | 'D' | 'W' | 'S' | 'B' => {
                        return Some("a shorthand class other than `\\s`");
                    }
                    '1'..='9' => return Some("a backreference"),
                    n if n.is_ascii_punctuation() => {}
                    _ => return Some("an unknown escape"),
                }
                i += 2;
                continue;
            }
            '[' if !in_class => in_class = true,
            ']' if in_class => in_class = false,
            '^' if !in_class => return Some("`^`; patterns always match the whole string"),
            '$' if !in_class => return Some("`$`; patterns always match the whole string"),
            '(' if !in_class && chars.get(i + 1) == Some(&'?') => {
                return Some("lookaround or a special group");
            }
            _ => {}
        }
        i += 1;
    }
    None
}
