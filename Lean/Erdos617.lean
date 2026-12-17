/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Erdos617.Certificates

/-!
# Erdős problem 617

This file gives explicit proofs of the four declarations in the original
problem file. It uses Mathlib and the modules in the accompanying directory.
-/

namespace Erdos617
open Bounty

/- The exact upper bound. -/
theorem erdos_617 (r : ℕ) (hr : r ≥ 3) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = r^2 + 1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
  by_cases small : r < 17
  · exact Local617.through_sixteen r hr (by omega) hV coloring
  by_cases big : 1000 ≤ r
  · exact Packet617.Upper.thousand r big hV coloring
  by_cases large : 160 ≤ r
  · exact Packet617.Launch.Initiate.oneSixty r large (by omega) hV coloring
  by_cases medium : 70 ≤ r
  · exact Packet617.Wall.seventy r medium (by omega) hV coloring
  by_cases middle : 56 ≤ r
  · exact Packet617.Yard.fiftySix r middle (by omega) hV coloring
  by_cases p : 46 ≤ r
  · exact Packet617.Orchid.fortySix r p (by omega) hV coloring
  by_cases q : 35 ≤ r
  · exact Packet617.Elm.thirtyFive r q (by omega) hV coloring
  by_cases s : 24 ≤ r
  · exact Packet617.Tundra.allTwentyFour r s (by omega) hV coloring
  exact Packet617.Cherry.seventeen r
    ((Packet617.Kite.ledger.panel r (by omega) (by omega)).ready) (by omega) (by omega) hV coloring

theorem erdos_617.variants.r_eq_3 (r : ℕ) (hr : r ≥ 3) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3^2 + 1) (coloring : Sym2 V → Fin 3) :
    ∃ (S : Finset V) (k : Fin 3),
      S.card = 3 + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
  exact erdos_617 3 (by decide) hV coloring

theorem erdos_617.variants.r_eq_4 (r : ℕ) (hr : r ≥ 3) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 4^2 + 1) (coloring : Sym2 V → Fin 4) :
    ∃ (S : Finset V) (k : Fin 4),
      S.card = 4 + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
  exact erdos_617 4 (by decide) hV coloring

end Erdos617

namespace Erdos617Boundary

/-- Every set of the specified size sees each color on a pair of distinct points. -/
def Balanced {V : Type*} {r : ℕ} (c : Sym2 V → Fin r) : Prop :=
  ∀ S : Finset V, S.card = r+1 →
    ∀ k : Fin r, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c s(u,v) = k

/-- Color by slope, with vertical lines assigned the field element zero
by the convention for division by zero. For fixed slope the intercept
has only r possible values. -/
theorem affine {F : Type*} {V : Type*} [Field F] [Fintype F] {r : ℕ}
    (size : Fintype.card F = r) (i : V ↪ F × F) :
    ∃ c : Sym2 V → Fin r, Balanced c := by
  let e := Fintype.equivFinOfCardEq size
  let slope (x y : V) := ((i x).2 - (i y).2) / ((i x).1 - (i y).1)
  have swap (x y : V) : e (slope x y) = e (slope y x) := by
    apply congrArg e
    unfold slope
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  refine ⟨Sym2.lift ⟨fun x y => e (slope x y),swap⟩,?_⟩
  intro S card k
  let m := e.symm k
  let b (x : V) := (i x).2 - m * (i x).1
  have h : (Finset.univ : Finset F).card < S.card := by
    rw [Finset.card_univ,size,card]
    exact Nat.lt_succ_self _
  obtain ⟨x,hx,y,hy,ne,same⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to h (f:=b) (fun z _ => Finset.mem_univ _)
  have parallel : (i x).2 - (i y).2 = m * ((i x).1 - (i y).1) := by
    apply sub_eq_zero.mp
    calc
      _ = b x - b y := by unfold b; ring
      _ = 0 := sub_eq_zero.mpr same
  have nz : (i x).1 - (i y).1 ≠ 0 := by
    intro z
    rw [z,mul_zero] at parallel
    exact ne (i.injective (Prod.ext (sub_eq_zero.mp z) (sub_eq_zero.mp parallel)))
  refine ⟨x,hx,y,hy,ne,?_⟩
  change e (slope x y) = k
  exact (congrArg e ((div_eq_iff nz).mpr parallel)).trans (e.apply_symm_apply k)

/-- The construction restricts to any number of vertices up to the square. -/
theorem below {V : Type*} [Fintype V] {r : ℕ} (q : IsPrimePow r)
    (h : Fintype.card V ≤ r^2) : ∃ c : Sym2 V → Fin r, Balanced c := by
  obtain ⟨p,n,prime,pos,rfl⟩ := (isPrimePow_nat_iff r).mp q
  let : Fact p.Prime := ⟨prime⟩
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite F
  have size : Fintype.card F = p^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n pos.ne'
  have cmp : Fintype.card V ≤ Fintype.card (F × F) := by
    rw [Fintype.card_prod,size,← pow_two]
    exact h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le cmp
  exact affine size i

/-- This is the lower-bound variant in the original problem file. -/
theorem infinitely_many :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      Fintype.card V = r^2 ∧ ∃ c : Sym2 V → Fin r, Balanced c}.Infinite := by
  refine Nat.infinite_setOfPred_prime.mono ?_
  intro r prime
  have hp : r.Prime := prime
  exact ⟨Fin (r^2),inferInstance,inferInstance,Fintype.card_fin _,
    below hp.isPrimePow (Fintype.card_fin _).le⟩

/-- Restricting a balanced coloring along an embedding preserves balance. -/
lemma Balanced.restrict {V : Type*} {W : Type*} {r : ℕ} {c : Sym2 V → Fin r}
    (h : Balanced c) (e : W ↪ V) : Balanced (c ∘ Sym2.map e) := by
  intro S n k
  obtain ⟨u,hu,v,hv,ne,col⟩ := h (S.map e) (by rw [Finset.card_map,n]) k
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
  exact ⟨x,hx,y,hy,fun t => ne (congrArg e t),col⟩

/-- The upper bound applies in any ambient type with enough vertices. -/
theorem above {V : Type*} {r : ℕ} (hr : 3 ≤ r)
    (e : Fin (r^2+1) ↪ V) (c : Sym2 V → Fin r) : ¬ Balanced c := by
  intro h
  obtain ⟨S,k,sz,missing⟩ := Erdos617.erdos_617 r hr (V:=Fin (r^2+1))
    (Fintype.card_fin _) (c ∘ Sym2.map e)
  obtain ⟨x,hx,y,hy,ne,eq⟩ := (h.restrict e) S sz k
  exact missing x hx y hy ne eq

/-- For a prime-power number of colors the exact threshold is r²+1. -/
theorem threshold {V : Type*} [Fintype V] {r : ℕ} (hr : 3 ≤ r) (q : IsPrimePow r) :
    (∃ c : Sym2 V → Fin r, Balanced c) ↔ Fintype.card V ≤ r^2 := by
  refine ⟨?_,below q⟩
  rintro ⟨c,h⟩
  by_contra! lt
  have sz : Fintype.card (Fin (r^2+1)) ≤ Fintype.card V := by
    rw [Fintype.card_fin]
    exact Nat.succ_le_of_lt lt
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le sz
  exact above hr e c h

/- The restriction r ≥ 3 is sharp. A pentagon and its diagonals work on
   five vertices. At six, three edges incident to one point have the same
   color. The triangle of their other ends contains an edge of that color. -/

lemma Balanced.triangle {V : Type*} {c : Sym2 V → Fin 2} (h : Balanced c)
    {x y z : V} (a : x ≠ y) (b : x ≠ z) (d : y ≠ z) (k : Fin 2) :
    c s(x,y) = k ∨ c s(x,z) = k ∨ c s(y,z) = k := by
  classical
  obtain ⟨u,hu,v,hv,ne,col⟩ := h {x,y,z} (Finset.card_eq_three.mpr ⟨x,y,z,a,b,d,rfl⟩) k
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with h₁|h₁|h₁ <;> rcases hv with h₂|h₂|h₂ <;> subst u v
  · exact (ne rfl).elim
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inl ((congrArg c Sym2.eq_swap).trans col)
  · exact (ne rfl).elim
  · exact .inr (.inr col)
  · exact .inr (.inl ((congrArg c Sym2.eq_swap).trans col))
  · exact .inr (.inr ((congrArg c Sym2.eq_swap).trans col))
  · exact (ne rfl).elim

def rim (x y : Fin 5) : Fin 2 :=
  if (x.val+1)%5=y.val ∨ (y.val+1)%5=x.val then 0 else 1

def pentagon : Sym2 (Fin 5) → Fin 2 :=
  Sym2.lift ⟨rim, by
    intro x y
    simp only [rim,or_comm]⟩

theorem five : Balanced pentagon := by
  have both : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → ∀ k : Fin 2,
      rim x y = k ∨ rim x z = k ∨ rim y z = k := by decide +kernel
  intro S n k
  obtain ⟨x,y,z,a,b,d,rfl⟩ := Finset.card_eq_three.mp n
  rcases both x y z a b d k with e|e|e
  · exact ⟨x,by simp,y,by simp,a,e⟩
  · exact ⟨x,by simp,z,by simp,b,e⟩
  · exact ⟨y,by simp,z,by simp,d,e⟩

theorem two_colors {V : Type*} [Fintype V] :
    (∃ c : Sym2 V → Fin 2, Balanced c) ↔ Fintype.card V ≤ 5 := by
  classical
  constructor
  · rintro ⟨c,h⟩
    by_contra! n
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    let S := Finset.univ.erase x
    have sz : (Finset.univ : Finset (Fin 2)).card * 2 < S.card := by
      unfold S
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨k,_,many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f:=fun y => c s(x,y)) (fun _ _ => Finset.mem_univ _) sz
    obtain ⟨T,sub,nt⟩ := Finset.exists_subset_card_eq many
    obtain ⟨y,hy,z,hz,yz,e⟩ := h T nt k
    obtain ⟨yS,c₁⟩ := Finset.mem_filter.mp (sub hy)
    obtain ⟨zS,c₂⟩ := Finset.mem_filter.mp (sub hz)
    have diff : ∀ i : Fin 2, ∃ j : Fin 2, i ≠ j := by decide
    obtain ⟨j,ne⟩ := diff k
    have seen := h.triangle (Finset.mem_erase.mp yS).1.symm (Finset.mem_erase.mp zS).1.symm yz j
    rw [c₁,c₂,e] at seen
    exact ne (seen.elim id (Or.elim · id id))
  · intro size
    have sz : Fintype.card V ≤ Fintype.card (Fin 5) := by simpa using size
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le sz
    exact ⟨_,five.restrict i⟩

end Erdos617Boundary

namespace Erdos617

theorem erdos_617.variants.r2 :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite := by
  exact Erdos617Boundary.infinitely_many

end Erdos617
