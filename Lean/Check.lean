import Erdos617

#print axioms Erdos617.erdos_617
#print axioms Erdos617.erdos_617.variants.r_eq_3
#print axioms Erdos617.erdos_617.variants.r_eq_4
#print axioms Erdos617.erdos_617.variants.r2
#print axioms Erdos617Boundary.threshold
#print axioms Erdos617Boundary.two_colors

example : ∀ r : ℕ, r ≥ 3 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r), S.card = r + 1 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := Erdos617.erdos_617

open Lean Meta

namespace Check617

/-- Print with the same settings as the pinned task inspector. -/
def render (t : Expr) : MetaM String := do
  withOptions (fun o => o.setBool `pp.all true |>.setBool `pp.universes true
      |>.setBool `pp.explicit true |>.setBool `pp.proofs true) do
    return toString (← ppExpr t)

/-- Visit constants in the proof and type including the bodies of referenced theorems. -/
partial def traceProof (env : Environment) (root forbidden : Name) : Except String (Nat × Nat) := do
  let kernel := env.checked.get
  let mut pending := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut localCount := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == forbidden || n == ``sorryAx then throw s!"forbidden dependency {n}"
    let some c := kernel.find? n | throw s!"unknown dependency {n}"
    if c.isUnsafe then throw s!"unsafe dependency {n}"
    if let .axiomInfo _ := c then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw s!"unexpected axiom {n}"
    if env.getModuleIdxFor? n == env.getModuleIdxFor? root then localCount := localCount + 1
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  return (seen.size, localCount)

set_option maxHeartbeats 0 in
run_meta do
  let target := `Erdos617.erdos_617
  let info ← getConstInfo target
  unless info.isTheorem && (info.value? true).isSome do throwError "missing theorem"
  let env ← getEnv
  unless (env.find? `Bounty.target).isNone do throwError "unexpected reference to challenge"
  let axs ← collectAxioms target
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless axs.size == allowed.size && axs.all (allowed.contains ·) do
    throwError "unexpected axioms {axs}"
  match traceProof env target `Bounty.target with
  | .error msg => throwError "{msg}"
  | .ok (total, _) =>
    let row := Json.mkObj [
      ("target", toJson target.toString),
      ("type_canonical", toJson (← render info.type)),
      ("dependencies_including_target", toJson total),
      ("axioms", toJson <| axs.toList.map (·.toString))]
    IO.println ("DIRECT617 " ++ row.compress)
end Check617
