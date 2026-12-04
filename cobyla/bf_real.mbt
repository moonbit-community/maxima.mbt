// The arithmetic of the bigfloat-package COBYLA (bf_cobyla.mbt,
// bf_cobylb.mbt, bf_trstlp.mbt, translated from share/cobyla/lisp/bf-*.lisp
// by tools/f2cl2mbt.py --lib=bf-cobyla).  Those files are the f2cl output
// edited to run in Maxima's BIGFLOAT package, whose + - * / < ... ABS SQRT
// MAX MIN EXPT COERCE are generic over CL reals and BIGFLOAT objects.  The
// routines are generic over a type T implementing this trait; Maxima's
// instance (core) wraps a Lisp value and calls numeric.lisp's generic
// functions, so a value keeps its dynamic type (a double stays a double
// until combined with a bigfloat) exactly as in the Lisp.

///|
pub(open) trait BfReal {
  /// A CL double-float / integer as a value.
  fn from_double(Double) -> Self
  fn from_int(Int32) -> Self
  /// The two-argument generic arithmetic.
  fn add(Self, Self) -> Self raise
  fn sub(Self, Self) -> Self raise
  fn mul(Self, Self) -> Self raise
  fn div(Self, Self) -> Self raise
  fn neg(Self) -> Self raise
  fn expt(Self, Self) -> Self raise
  /// The two-argument comparisons.
  fn lt(Self, Self) -> Bool raise
  fn gt(Self, Self) -> Bool raise
  fn le(Self, Self) -> Bool raise
  fn ge(Self, Self) -> Bool raise
  fn eq(Self, Self) -> Bool raise
  /// `(max a b)`, `(min a b)`
  fn max(Self, Self) -> Self raise
  fn min(Self, Self) -> Self raise
  fn abs(Self) -> Self raise
  fn sqrt(Self) -> Self raise
  /// `(coerce x 'bigfloat)`
  fn coerce_bigfloat(Self) -> Self raise
  /// The text of the value under a FORMAT directive of the Fortran output
  /// (`~w,d,e,k,'o,,'E/bigfloat:format-e/`).
  fn format_directive(Self, String) -> String
  /// The user routine CALCFC(N, M, X, F, CON), which the Lisp calls by name:
  /// returns F; CON is a section (with its offset) of COBYLA's work array.
  fn calcfc(Int32, Int32, Array[Self], Self, Array[Self], Int32) -> Self raise
}
