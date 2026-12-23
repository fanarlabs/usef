//! The two facts the encoding states about counts and finds without a
//! bound (`subset_lemmas` and `find_lemmas` in `enc/unbounded.rs`), each
//! with its proof as solver queries. Neither is taken on trust: the tests
//! below ask Z3 every query, and each must come back "no example".
//! `BUILTIN.md` explains them in words.
//!
//! The proofs are about any predicates at all (`inA`, `hitA`, ... are
//! free), so they cover every use the encoder makes.

/// One step of a proof: a query that must have no example. A control is
/// the same step with a needed assumption dropped: it must have one, which
/// shows the step isn't empty.
#[derive(Clone, Debug)]
pub struct Step {
    pub name: &'static str,
    pub script: String,
    pub control: bool,
}

/// SUBSET. Take any finite list of keys, numbered from 0. `countA(i)` is
/// how many of the first `i` are in A, by its definition as a loop. If
/// every key in A is in B, then `countA(n) <= countB(n)` for every `n`.
/// By induction on `n`: the base case and the step.
pub fn subset() -> Vec<Step> {
    let defs = "\
(declare-fun inA (Int) Bool)
(declare-fun inB (Int) Bool)
(define-fun-rec countA ((i Int)) Int
  (ite (<= i 0) 0 (+ (countA (- i 1)) (ite (inA (- i 1)) 1 0))))
(define-fun-rec countB ((i Int)) Int
  (ite (<= i 0) 0 (+ (countB (- i 1)) (ite (inB (- i 1)) 1 0))))
";
    // "it holds for the first k keys", with the key that would break it
    // named `w`: one of them is in A only, or countA <= countB
    let holds_for_k = "\
(declare-const k Int)
(declare-const w Int)
(assert (>= k 0))
(assert (or (and (<= 0 w) (< w k) (inA w) (not (inB w)))
            (<= (countA k) (countB k))))
";
    let inside = "\
(assert (forall ((j Int)) (=> (and (<= 0 j) (< j (+ k 1)) (inA j)) (inB j))))
";
    let breaks = "\
(assert (not (<= (countA (+ k 1)) (countB (+ k 1)))))
(check-sat)
";
    vec![
        Step {
            name: "subset: no keys",
            script: format!("{defs}(assert (not (<= (countA 0) (countB 0))))\n(check-sat)\n"),
            control: false,
        },
        Step {
            name: "subset: one more key",
            script: format!("{defs}{holds_for_k}{inside}{breaks}"),
            control: false,
        },
        Step {
            name: "subset: one more key, without A inside B",
            script: format!("{defs}{holds_for_k}{breaks}"),
            control: true,
        },
    ]
}

/// How a find is stated, in the two forms the encoder and the verifier
/// write (see `find_list` and the verifier's `find_unbounded`).
fn find_axioms(x: &str, by_index: bool) -> String {
    let head = format!(
        "\
(declare-fun hit{x} (Int) Bool)
(declare-fun elem{x} (Int) E)
(declare-const out{x} Opt)
(assert (forall ((i Int)) (=> (hit{x} i) (<= 0 i))))
"
    );
    if by_index {
        format!(
            "{head}\
(declare-const n{x} Int)
(assert (ite (exists ((i Int)) (hit{x} i))
  (and (hit{x} n{x})
       (forall ((i Int)) (=> (and (<= 0 i) (< i n{x})) (not (hit{x} i))))
       (= out{x} (some (elem{x} n{x}))))
  (= out{x} none)))
"
        )
    } else {
        format!(
            "{head}\
(assert (= ((_ is some) out{x}) (exists ((i Int)) (hit{x} i))))
(assert (=> ((_ is some) out{x})
  (exists ((i Int)) (and (hit{x} i) (= (elem{x} i) (val out{x}))
    (forall ((j Int)) (=> (and (<= 0 j) (< j i)) (not (hit{x} j))))))))
"
        )
    }
}

/// FIRST. Two finds, each stated as "the element at the first index that
/// matches, or none". If the same indices match in both, and the element
/// at a match is the same in both, the two results are equal. Proven
/// straight from the statements, for each pair of the two forms.
pub fn first() -> Vec<Step> {
    let sorts = "\
(declare-sort E 0)
(declare-datatype Opt ((none) (some (val E))))
";
    let same_hits = "(assert (forall ((d Int)) (= (hitA d) (hitB d))))\n";
    let same_elems = "(assert (forall ((d Int)) (=> (hitA d) (= (elemA d) (elemB d)))))\n";
    let differ = "(assert (not (= outA outB)))\n(check-sat)\n";
    let mut steps = Vec::new();
    for (name, a, b) in [
        ("first: two finds by index", true, true),
        ("first: two finds by element", false, false),
        ("first: one of each", false, true),
    ] {
        let finds = format!("{sorts}{}{}", find_axioms("A", a), find_axioms("B", b));
        steps.push(Step {
            name,
            script: format!("{finds}{same_hits}{same_elems}{differ}"),
            control: false,
        });
    }
    let finds = format!(
        "{sorts}{}{}",
        find_axioms("A", false),
        find_axioms("B", true)
    );
    steps.push(Step {
        name: "first: without the same matches",
        script: format!("{finds}{same_elems}{differ}"),
        control: true,
    });
    steps.push(Step {
        name: "first: without the same elements",
        script: format!("{finds}{same_hits}{differ}"),
        control: true,
    });
    steps
}

#[cfg(test)]
mod tests {
    use super::*;
    use usef_solver::{Answer, Solver};

    #[test]
    fn the_built_in_facts_are_proven() {
        let solver = Solver::z3(std::time::Duration::from_secs(20));
        if let Err(e) = solver.version() {
            assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
            eprintln!("z3 not installed; skipping");
            return;
        }
        for step in subset().into_iter().chain(first()) {
            let answer = solver.check(&step.script).unwrap();
            if step.control {
                assert_eq!(answer, Answer::Sat, "{}", step.name);
            } else {
                assert!(
                    matches!(answer, Answer::Unsat { .. }),
                    "{}: {answer:?}",
                    step.name
                );
            }
        }
    }
}
