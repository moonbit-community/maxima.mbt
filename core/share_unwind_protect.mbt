// Port of share/contrib/unwind_protect.lisp.

///|
fn d_unwind_protect(e : Value) -> Value raise {
  let e = margs(e)
  defer mapcar(x => meval(x), rest(e)) |> ignore
  meval(first(e))
}
