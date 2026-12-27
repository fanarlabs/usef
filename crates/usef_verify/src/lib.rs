//! The verifier: proves an implementation's action bodies keep their
//! contract.
//!
//! [`ir`] is the verifier's view of an implementation, the same for every
//! source language; a front end per language (`usef_verify_ts`) lowers code
//! to it.

pub mod ir;
pub mod meaning;
pub mod prove;

pub use prove::{CANT_VERIFY, Options, Report, Verdict, verify};
