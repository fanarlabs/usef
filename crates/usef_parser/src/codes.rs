//! Parser diagnostic codes. Each common mistake has its own code, so it
//! can be looked up and tested.

use usef_diagnostics::Code;

/// A token that does not fit here.
pub const UNEXPECTED: Code = Code("P0001");
/// `a == b == c` or `a < b < c`: comparisons do not chain.
pub const CHAINED_COMPARISON: Code = Code("P0002");
/// `T? { .. }` or `T { .. }?`: a type is optional or refined, not both.
pub const OPTIONAL_AND_REFINED: Code = Code("P0003");
/// `-> r: Int { it > 0 }`: an action result type cannot be refined.
pub const REFINED_RESULT: Code = Code("P0004");
/// `Max<limit`: `<` touching an upper-case name opens type arguments.
pub const TYPE_ARGS_IN_EXPR: Code = Code("P0005");
/// `{ A, B }`: variants are not separated by commas.
pub const VARIANT_COMMA: Code = Code("P0006");
/// `rule from < to` inside a record: record rules need a name.
pub const UNNAMED_RECORD_RULE: Code = Code("P0007");
/// `[]`: there are no list literals.
pub const LIST_LITERAL: Code = Code("P0008");
/// `f(x: 1)`: arguments are positional.
pub const NAMED_ARGUMENT: Code = Code("P0009");
/// `store s in table(..)`: the place must name its provider module.
pub const UNQUALIFIED_PLACE: Code = Code("P0010");
/// A lambda on the line after the expression it belongs to.
pub const LAMBDA_ON_NEXT_LINE: Code = Code("P0011");
/// A line that starts with a binary operator such as `&&` or `+`.
pub const LEADING_OPERATOR: Code = Code("P0012");
