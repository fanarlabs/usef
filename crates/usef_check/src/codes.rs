//! Diagnostic codes of the checker. The letter C is the type checker.
//!
//! Codes are grouped by what they are about, ten to a group, so a new
//! code can join its group without renumbering.

use usef_diagnostics::Code;

// ---- files, modules and `use` (C00xx)
pub const MISSING_HEADER: Code = Code("C0001");
pub const DUPLICATE_MODULE: Code = Code("C0002");
pub const UNKNOWN_MODULE: Code = Code("C0003");
pub const DUPLICATE_USE: Code = Code("C0004");
pub const UNUSED_USE: Code = Code("C0005");
pub const NOT_IN_USE_LIST: Code = Code("C0006");
pub const USE_OF_SYSTEM: Code = Code("C0007");
pub const ALIAS_CLASH: Code = Code("C0008");
pub const WRONG_FILE_KIND: Code = Code("C0009");

// ---- declarations (C01xx)
pub const DUPLICATE_NAME: Code = Code("C0101");
pub const BUILTIN_NAME: Code = Code("C0102");
pub const PUB_NOT_ALLOWED: Code = Code("C0103");
pub const PRIVATE_IN_PUB: Code = Code("C0104");
pub const PRIVATE: Code = Code("C0105");
pub const ALIAS_CYCLE: Code = Code("C0106");
pub const RECURSION: Code = Code("C0107");
pub const STORE_PLACEMENT: Code = Code("C0108");
pub const SLOT_ORDER: Code = Code("C0109");

// ---- names and types (C02xx)
pub const UNKNOWN_NAME: Code = Code("C0201");
pub const UNKNOWN_TYPE: Code = Code("C0202");
pub const TYPE_ARGS: Code = Code("C0203");
pub const NOT_A_TYPE: Code = Code("C0204");
pub const MISMATCH: Code = Code("C0205");
pub const NOT_BOOL: Code = Code("C0206");
pub const OPERATOR: Code = Code("C0207");
pub const NEVER_NULL: Code = Code("C0208");
pub const NO_FIELD: Code = Code("C0209");
pub const ARG_COUNT: Code = Code("C0210");
pub const NOT_CALLABLE: Code = Code("C0211");
pub const NESTED_IT: Code = Code("C0212");
pub const NO_IT: Code = Code("C0213");
pub const LAMBDA: Code = Code("C0214");
pub const PATTERN: Code = Code("C0215");
pub const BOUND: Code = Code("C0216");
pub const NOT_HERE: Code = Code("C0217");

// ---- state, before and after (C03xx)
pub const BARE_STATE: Code = Code("C0301");
pub const AFTER_OUTSIDE_THEN: Code = Code("C0302");
pub const STATE_NOT_ALLOWED: Code = Code("C0303");
pub const NOT_STATE: Code = Code("C0304");
pub const READS_STATE: Code = Code("C0305");

// ---- actions (C04xx)
pub const ERRORS_VS_FAILS: Code = Code("C0401");
pub const NOT_AN_ERROR: Code = Code("C0402");
pub const CHANGES_VS_THEN: Code = Code("C0403");
pub const NOT_A_LOCATION: Code = Code("C0404");
pub const ACTION_CALL: Code = Code("C0405");
pub const CALL_LOCAL_ORDER: Code = Code("C0406");
pub const NEEDS_NOT_ALLOWED: Code = Code("C0407");
pub const SLOT_NOT_ALLOWED: Code = Code("C0408");

// ---- storage (C05xx)
pub const STORE_STATE: Code = Code("C0501");
pub const STORE_PROVIDER: Code = Code("C0502");
pub const STORE_SHAPE: Code = Code("C0503");
pub const STORE_COLUMN: Code = Code("C0504");
pub const STORE_NAME_CLASH: Code = Code("C0505");
pub const PLACE_TAKEN: Code = Code("C0506");
pub const ONE_STORE: Code = Code("C0507");
pub const NO_STORE: Code = Code("C0508");

// ---- systems (C06xx)
pub const NOT_EXPOSABLE: Code = Code("C0601");
pub const EXPOSED_NEEDS: Code = Code("C0602");
pub const NOT_AUTO: Code = Code("C0603");
pub const PERFORM_COUNT: Code = Code("C0604");
pub const DUPLICATE_ENTRY: Code = Code("C0605");
pub const UNBOUNDED_TEXT: Code = Code("C0606");
pub const UNBOUNDED_COLLECTION: Code = Code("C0607");

// ---- trust (C07xx)
pub const TRUST_NOT_ALLOWED: Code = Code("C0701");
pub const TRUST_MISSING: Code = Code("C0702");
pub const NOT_TRUSTED: Code = Code("C0703");
pub const UNKNOWN_TRUSTED: Code = Code("C0704");
