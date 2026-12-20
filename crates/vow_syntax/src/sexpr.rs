//! Print a syntax tree as an S-expression, one declaration per line.
//!
//! The format is shared with `tests/reference/dump_tree.py`, which prints
//! the reference parser's tree the same way, so the two can be compared
//! line for line.

use crate::ast::*;

pub fn file(f: &File) -> String {
    let mut out = String::new();
    if let Some(h) = &f.header {
        out.push_str(&header(h));
        out.push('\n');
    }
    for d in &f.decls {
        out.push_str(&decl(d));
        out.push('\n');
    }
    out
}

fn list(head: &str, items: impl IntoIterator<Item = String>) -> String {
    let mut s = format!("({head}");
    for i in items {
        s.push(' ');
        s.push_str(&i);
    }
    s.push(')');
    s
}

fn path(p: &Path, sep: &str) -> String {
    p.segments
        .iter()
        .map(|s| s.text.as_str())
        .collect::<Vec<_>>()
        .join(sep)
}

fn qname(q: &QualifiedName) -> String {
    format!("{}.{}", q.module.text, q.name.text)
}

fn header(h: &Header) -> String {
    let mut items = Vec::new();
    if let Some(m) = &h.module {
        let kind = match m.kind {
            ModuleKind::Module => "module",
            ModuleKind::External => "external-module",
            ModuleKind::System => "system",
        };
        items.push(format!("({kind} {})", m.name.text));
    }
    for u in &h.uses {
        items.push(match &u.alias {
            Some(a) => format!("(use {} as {})", path(&u.path, "/"), a.text),
            None => format!("(use {})", path(&u.path, "/")),
        });
    }
    list("header", items)
}

pub fn decl(d: &Decl) -> String {
    let item = match &d.kind {
        DeclKind::Expose(q) => return format!("(expose {})", qname(q)),
        DeclKind::Perform(q) => return format!("(perform {})", qname(q)),
        DeclKind::Type(t) => {
            let mut items = vec![t.name.text.clone()];
            if !t.params.is_empty() {
                items.push(tparams(&t.params));
            }
            match &t.body {
                None => {}
                Some(TypeBody::Alias(ty)) => items.push(format!("(= {})", ty_(ty))),
                Some(TypeBody::Record(ms)) => items.push(list("record", ms.iter().map(member))),
                Some(TypeBody::Variants(vs)) => {
                    items.push(list("variants", vs.iter().map(variant)))
                }
            }
            list("type", items)
        }
        DeclKind::Error(e) => format!("(error {} {})", e.name.text, fields(&e.fields)),
        DeclKind::State(s) => format!("(state {} {})", s.name.text, ty_(&s.ty)),
        DeclKind::Rule(r) => format!("(rule {} {})", r.name.text, expr(&r.expr)),
        DeclKind::Fn(f) => {
            let mut items = vec![f.name.text.clone()];
            if !f.type_params.is_empty() {
                items.push(tparams(&f.type_params));
            }
            items.push(params(&f.params));
            items.push(ty_(&f.ret));
            if let Some(b) = &f.body {
                items.push(expr(b));
            }
            list("fn", items)
        }
        DeclKind::Lemma(l) => {
            let mut items = vec![l.name.text.clone()];
            if !l.type_params.is_empty() {
                items.push(tparams(&l.type_params));
            }
            if let Some(ps) = &l.params {
                items.push(params(ps));
            }
            items.push(expr(&l.body));
            list("lemma", items)
        }
        DeclKind::Action(a) => {
            let mut items = vec![a.name.text.clone(), params(&a.params)];
            if let Some(r) = &a.result {
                items.push(format!("(result {} {})", r.name.text, ty_(&r.ty)));
            }
            if !a.errors.is_empty() {
                items.push(list("errors", a.errors.iter().map(|p| path(p, "."))));
            }
            items.push(body(&a.body));
            list("action", items)
        }
        DeclKind::Auto(a) => list(
            "auto",
            [
                a.name.text.clone(),
                params(&a.params),
                list("facts", a.on.iter().map(expr)),
                expr(&a.within),
                body(&a.body),
            ],
        ),
        DeclKind::Migration(m) => format!("(migration {} {})", m.name.text, body(&m.body)),
        DeclKind::Store(s) => list(
            "store",
            [
                s.state.text.clone(),
                qname(&s.place),
                list("args", s.args.iter().map(expr)),
                list(
                    "items",
                    s.items
                        .iter()
                        .map(|i| format!("({} {})", i.name.text, expr(&i.expr))),
                ),
            ],
        ),
    };
    let mut items = Vec::new();
    if let Some(t) = &d.trust {
        items.push(format!("(trust {})", t.text));
    }
    if d.is_pub {
        items.push("pub".to_string());
    }
    items.push(item);
    list("decl", items)
}

fn tparams(ps: &[TypeParam]) -> String {
    list(
        "tparams",
        ps.iter().map(|p| match &p.bound {
            Some(b) => format!("({} {})", p.name.text, ty_(b)),
            None => format!("({})", p.name.text),
        }),
    )
}

fn params(ps: &[Param]) -> String {
    list(
        "params",
        ps.iter()
            .map(|p| format!("(param {} {})", p.name.text, ty_(&p.ty))),
    )
}

fn field(f: &Field) -> String {
    format!("(field {} {})", f.name.text, ty_(&f.ty))
}

fn fields(fs: &[Field]) -> String {
    list("fields", fs.iter().map(field))
}

fn member(m: &Member) -> String {
    match m {
        Member::Field(f) => field(f),
        Member::Rule { name, expr: e, .. } => format!("(rule {} {})", name.text, expr(e)),
    }
}

fn variant(v: &Variant) -> String {
    match &v.fields {
        Some(fs) => format!("(variant {} {})", v.name.text, fields(fs)),
        None => format!("(variant {})", v.name.text),
    }
}

pub fn ty_(t: &Type) -> String {
    let atom = match &t.atom {
        TypeAtom::Named { path: p, args } if args.is_empty() => path(p, "."),
        TypeAtom::Named { path: p, args } => list(&path(p, "."), args.iter().map(ty_)),
        TypeAtom::Structural(fs) => list("struct", fs.iter().map(field)),
    };
    match &t.suffix {
        TypeSuffix::None => format!("(ty {atom})"),
        TypeSuffix::Optional => format!("(ty {atom} ?)"),
        TypeSuffix::Refined(es) => format!("(ty {atom} {})", list("refine", es.iter().map(expr))),
    }
}

fn body(b: &Body) -> String {
    list(
        "body",
        b.items.iter().map(|i| match i {
            BodyItem::Local {
                name, ty, expr: e, ..
            } => match ty {
                Some(t) => format!("(local {} {} {})", name.text, ty_(t), expr(e)),
                None => format!("(local {} {})", name.text, expr(e)),
            },
            BodyItem::Needs(f) => list("needs", f.exprs.iter().map(expr)),
            BodyItem::Fails(f) => list("fails", f.exprs.iter().map(expr)),
            BodyItem::Changes(f) => list("changes", f.exprs.iter().map(expr)),
            BodyItem::Then(f) => list("then", f.exprs.iter().map(expr)),
        }),
    )
}

pub fn expr(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Number(s) | ExprKind::String(s) | ExprKind::Name(s) | ExprKind::UName(s) => {
            s.clone()
        }
        ExprKind::True => "true".into(),
        ExprKind::False => "false".into(),
        ExprKind::Null => "null".into(),
        ExprKind::It => "it".into(),
        ExprKind::Before => "before".into(),
        ExprKind::After => "after".into(),
        ExprKind::Unary {
            op: UnaryOp::Not,
            expr: x,
        } => format!("(! {})", expr(x)),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: x,
        } => format!("(neg {})", expr(x)),
        ExprKind::Binary { op, lhs, rhs } => {
            format!("({} {} {})", op.symbol(), expr(lhs), expr(rhs))
        }
        ExprKind::Is { expr: x, ty } => format!("(is {} {})", expr(x), path(ty, ".")),
        ExprKind::If { cond, then, els } => {
            format!("(if {} {} {})", expr(cond), expr(then), expr(els))
        }
        ExprKind::Member {
            expr: x,
            name,
            safe,
        } => {
            format!(
                "({} {} {})",
                if *safe { "?." } else { "." },
                expr(x),
                name.text
            )
        }
        ExprKind::Index { expr: x, index } => format!("([] {} {})", expr(x), expr(index)),
        ExprKind::Call { callee, args } => list(
            "call",
            std::iter::once(expr(callee)).chain(args.iter().map(expr)),
        ),
        ExprKind::TrailingLambda { callee, lambda } => {
            format!("(trailing {} {})", expr(callee), expr(lambda))
        }
        ExprKind::Lambda {
            params: None,
            body: b,
        } => format!("(lambda {})", expr(b)),
        ExprKind::Lambda {
            params: Some(ps),
            body: b,
        } => format!(
            "(lambda ({}) {})",
            ps.iter()
                .map(|p| p.text.as_str())
                .collect::<Vec<_>>()
                .join(" "),
            expr(b)
        ),
        ExprKind::Error => "<error>".into(),
    }
}
