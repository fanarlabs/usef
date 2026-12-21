use crate::DefId;

/// A type, after names are resolved.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    Int,
    Decimal,
    String,
    Bool,
    Id,
    Time,
    Duration,
    List(Box<Ty>),
    Set(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    /// `T?`
    Optional(Box<Ty>),
    /// A structural record type: `{ id: Id, owner: UserId }`. Fields are in
    /// the order written.
    Record(Vec<(String, Ty)>),
    /// A declared type or error, with its type arguments.
    Named {
        def: DefId,
        args: Vec<Ty>,
    },
    /// A refinement written in place, such as `String { it.length <= 200 }`
    /// on a parameter: its base type and the module's refinement by index.
    Refined {
        base: Box<Ty>,
        module: crate::ModuleId,
        index: u32,
    },
    /// A generic parameter of the declaration being checked, by position.
    Param {
        index: u32,
        name: String,
    },
    /// The type of `null` on its own.
    Null,
    /// A type the checker could not know yet, such as the elements of
    /// `List.empty()`. Fits everything.
    Any,
    /// The type of something that failed to check. Fits everything, so
    /// one mistake is reported once.
    Error,
}

impl Ty {
    pub fn optional(self) -> Ty {
        match self {
            Ty::Optional(_) | Ty::Null | Ty::Error | Ty::Any => self,
            t => Ty::Optional(Box::new(t)),
        }
    }

    /// The type without its `?`.
    pub fn non_null(&self) -> &Ty {
        match self {
            Ty::Optional(t) => t,
            t => t,
        }
    }

    pub fn is_optional(&self) -> bool {
        matches!(self, Ty::Optional(_) | Ty::Null)
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, Ty::Any | Ty::Error)
    }

    /// Replace generic parameters by `args`, by position.
    pub fn subst(&self, args: &[Ty]) -> Ty {
        match self {
            Ty::Param { index, .. } => args.get(*index as usize).cloned().unwrap_or(Ty::Any),
            Ty::List(t) => Ty::List(Box::new(t.subst(args))),
            Ty::Set(t) => Ty::Set(Box::new(t.subst(args))),
            Ty::Map(k, v) => Ty::Map(Box::new(k.subst(args)), Box::new(v.subst(args))),
            Ty::Optional(t) => t.subst(args).optional(),
            Ty::Record(fs) => {
                Ty::Record(fs.iter().map(|(n, t)| (n.clone(), t.subst(args))).collect())
            }
            Ty::Named { def, args: a } => Ty::Named {
                def: *def,
                args: a.iter().map(|t| t.subst(args)).collect(),
            },
            Ty::Refined {
                base,
                module,
                index,
            } => Ty::Refined {
                base: Box::new(base.subst(args)),
                module: *module,
                index: *index,
            },
            t => t.clone(),
        }
    }
}

/// How a value of one type fits where another is expected.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Fit {
    /// Always fits.
    Yes,
    /// Fits when the verifier proves it: the value is not null, or meets
    /// the target's refinement.
    IfProven { non_null: bool, refined: bool },
    /// Never fits: a type error.
    No,
}

impl Fit {
    pub fn is_no(&self) -> bool {
        *self == Fit::No
    }

    /// Both must hold.
    pub fn and(self, other: Fit) -> Fit {
        match (self, other) {
            (Fit::No, _) | (_, Fit::No) => Fit::No,
            (Fit::Yes, f) | (f, Fit::Yes) => f,
            (
                Fit::IfProven {
                    non_null: a,
                    refined: b,
                },
                Fit::IfProven {
                    non_null: c,
                    refined: d,
                },
            ) => Fit::IfProven {
                non_null: a || c,
                refined: b || d,
            },
        }
    }
}
