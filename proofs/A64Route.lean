import A64Dispatch
namespace A64.ISA.Pass
open A64.Data Radix Count

structure Route where
  count : Count.Route
  rest : Count.Route
  split : Split
  link : Link
  dispatch : Dispatch
  store : Count.Route
  tail : Count.Route
  exit : Split
  short : Piece

def cmpOps (n : Nat) : List Op := [.sub 31 (if n = 3 then 10 else 9) n true true]

def Route.Valid (p : Program) (r : Route) :=
  r.count.Valid p ∧ r.rest.Valid p ∧ r.split.Valid p r.count r.rest ∧
  r.rest.exitPC = r.link.start.pc ∧ r.link.Valid p ∧
  r.link.scan.exitPC = r.dispatch.branch.pc ∧ r.dispatch.Valid p r.store ∧
  Scatter.Valid p r.store ∧ Scatter.Valid p r.tail ∧ r.exit.Valid p r.store r.tail ∧
  r.store.pc+(r.store.ops.length+1)*4 < M ∧ r.tail.pc+(r.tail.ops.length+1)*4 < M ∧
  r.dispatch.skip = r.short.pc ∧ r.short.Valid p (cmpOps r.store.n) [.test r.exit.skip 0] ∧
  r.short.next = r.exit.addr.pc ∧
  r.split.skip = r.rest.exitPC ∧ r.count.n ≠ 3 ∧ r.count.stage = r.store.stage

theorem transport {p q : Program} (eq : p.fetch = q.fetch) (r : Route) (v : r.Valid p) :
    r.Valid q := by
  unfold Route.Valid Count.Route.Valid Split.Valid Link.Valid ScanRoute.Valid
    Dispatch.Valid Scatter.Valid Piece.Valid at v ⊢
  simp only [block_ext p q eq] at v
  exact v
end A64.ISA.Pass
