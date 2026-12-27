//! The three facts the encoding states about counts and finds without a
//! bound (`subset_lemmas`, `find_lemmas` and `inj_lemmas` in
//! `enc/unbounded.rs`), each
//! with its proof as solver queries. None is taken on trust: the tests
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

/// INJ. Two counts over keys of different sorts. If each key A counts is
/// sent to a key B counts, and no two to the same one, A counts at most
/// as many as B.
///
/// In two parts. REMOVE: taking one counted key out of B lowers its count
/// by exactly one (induction along B's keys). Then INJ itself, by
/// induction along A's keys, for every B at once: for one more key of A,
/// take the key it is sent to out of B; the keys before it are all sent
/// into what is left (no two are sent to the same key), so by the claim
/// for them they are at most one fewer than B.
pub fn inj() -> Vec<Step> {
    // REMOVE, along B's keys numbered from 0: `c` is in B, and B' is B
    // without it. After the first `t` keys B' has one fewer if `c` is
    // among them, and as many if not.
    let remove = "\
(declare-fun inB (Int) Bool)
(declare-const c Int)
(define-fun inB2 ((x Int)) Bool (and (inB x) (not (= x c))))
(define-fun-rec countB ((i Int)) Int
  (ite (<= i 0) 0 (+ (countB (- i 1)) (ite (inB (- i 1)) 1 0))))
(define-fun-rec countB2 ((i Int)) Int
  (ite (<= i 0) 0 (+ (countB2 (- i 1)) (ite (inB2 (- i 1)) 1 0))))
(define-fun claim ((t Int)) Bool
  (= (countB2 t) (- (countB t) (ite (and (<= 0 c) (< c t)) 1 0))))
(declare-const k Int)
(assert (>= k 0))
";
    let c_in_b = "(assert (inB c))\n";
    // INJ, along A's keys numbered from 0. `sizeB` is how many B counts
    // and `sizeB2` how many it counts without the key `k` is sent to.
    // What is assumed for the first `k` keys is the claim itself for B
    // without that key.
    let inj = "\
(declare-fun inA (Int) Bool)
(declare-fun inB (Int) Bool)
(declare-fun to (Int) Int)
(define-fun-rec countA ((i Int)) Int
  (ite (<= i 0) 0 (+ (countA (- i 1)) (ite (inA (- i 1)) 1 0))))
(declare-const k Int)
(declare-const sizeB Int)
(declare-const sizeB2 Int)
(assert (>= k 0))
(define-fun inB2 ((x Int)) Bool (and (inB x) (not (= x (to k)))))
; the claim for the first k keys: for B itself, and for B without (to k)
(assert (=> (forall ((j Int)) (=> (and (<= 0 j) (< j k) (inA j)) (inB (to j))))
            (<= (countA k) sizeB)))
(assert (=> (forall ((j Int)) (=> (and (<= 0 j) (< j k) (inA j)) (inB2 (to j))))
            (<= (countA k) sizeB2)))
; REMOVE: without a key it counts, B counts one fewer
(assert (=> (inB (to k)) (= sizeB2 (- sizeB 1))))
";
    let into = "\
(assert (forall ((j Int)) (=> (and (<= 0 j) (< j (+ k 1)) (inA j)) (inB (to j)))))
";
    let apart = "\
(assert (forall ((i Int) (j Int))
  (=> (and (<= 0 i) (< i j) (< j (+ k 1)) (inA i) (inA j)) (not (= (to i) (to j))))))
";
    let breaks = "\
(assert (not (<= (countA (+ k 1)) sizeB)))
(check-sat)
";
    vec![
        Step {
            name: "remove: no keys",
            script: format!("{remove}{c_in_b}(assert (not (claim 0)))\n(check-sat)\n"),
            control: false,
        },
        Step {
            name: "remove: one more key",
            script: format!(
                "{remove}{c_in_b}(assert (claim k))\n(assert (not (claim (+ k 1))))\n(check-sat)\n"
            ),
            control: false,
        },
        Step {
            name: "remove: the count does change",
            script: format!(
                "{remove}{c_in_b}(assert (< c k))\n(assert (>= c 0))\n(assert (claim k))\n(assert (= (countB2 k) (countB k)))\n(check-sat)\n"
            ),
            control: false,
        },
        Step {
            name: "inj: no keys",
            script: "\
(declare-fun inA (Int) Bool)
(define-fun-rec countA ((i Int)) Int
  (ite (<= i 0) 0 (+ (countA (- i 1)) (ite (inA (- i 1)) 1 0))))
(declare-const sizeB Int)
(assert (>= sizeB 0))
(assert (not (<= (countA 0) sizeB)))
(check-sat)
"
            .to_string(),
            control: false,
        },
        Step {
            name: "inj: one more key",
            script: format!("{inj}{into}{apart}{breaks}"),
            control: false,
        },
        Step {
            name: "inj: one more key, when two may be sent to the same key",
            script: format!("{inj}{into}{breaks}"),
            control: true,
        },
        Step {
            name: "inj: one more key, when one may be sent outside B",
            script: format!("{inj}{apart}{breaks}"),
            control: true,
        },
    ]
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
        for step in subset().into_iter().chain(first()).chain(inj()) {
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
