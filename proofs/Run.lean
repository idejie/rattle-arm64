import Closure

/- One mesh per line, expressed as a vertex count followed by corner IDs. -/
private def vertex (x : Nat) : IO (Fin (2^32)) :=
  if h : x < 2^32 then pure ⟨x,h⟩ else throw (IO.userError "Expected u32")

private def triangles : List Nat → IO (List Closure.Triangle)
  | [] => pure []
  | a::b::c::rest => do
    let t := (← vertex a, ← vertex b, ← vertex c)
    return t :: (← triangles rest)
  | _ => throw (IO.userError "Incomplete triangle")

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let values ← (line.trim.splitOn " ").mapM fun word =>
      match word.toNat? with
      | some n => pure n
      | none => throw (IO.userError "Expected natural numbers")
    match values with
    | [] => throw (IO.userError "Missing vertex count")
    | n::rest =>
      let tris ← triangles rest
      let result := Closure.isClosed (fun pass slot => pass + slot + 1) n tris
      IO.println result
