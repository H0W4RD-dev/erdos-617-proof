import Erdos617.Large

/-! Arithmetic proofs for polynomials on boxes. -/

namespace Bounty

/- VI. Polynomial inequalities by integer arithmetic -/

/- Arithmetic certificates for multivariate polynomials on boxes. -/

namespace Bits
open Finset
open scoped Classical

def word (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, B^i * f i

lemma word_succ (B n : ℕ) (f : ℕ → ℕ) :
    word B (n+1) f = f 0 + B * word B n (fun i => f (i+1)) := by
  unfold word
  rw [sum_range_succ', Nat.pow_zero, one_mul, add_comm, mul_sum]
  simp_rw [pow_succ', mul_assoc]

lemma digit {B n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < B) (hi : i < n) :
    word B n f / B^i % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_zero, Nat.div_one, word_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := hf 0 (by omega)
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, word_succ,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)

def base (b : ℕ) : ℕ := 1 <<< (b+1)
def mid (b : ℕ) : ℕ := 1 <<< b

lemma mid_pos (b : ℕ) : 0 < mid b := by
  unfold mid
  rw [Nat.shiftLeft_eq]
  positivity

lemma base_eq (b : ℕ) : base b = 2 * mid b := by
  simp [base, mid, Nat.shiftLeft_eq, pow_succ']

lemma limb {b n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < base b) (hi : i < n) :
    (word (base b) n f).testBit ((b+1)*i+b) = true ↔ mid b ≤ f i := by
  have h := digit hf hi
  have he : 2 ^ ((b+1)*i+b) = base b ^ i * mid b := by
    simp [base, mid, Nat.shiftLeft_eq, Nat.pow_add, pow_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, he,
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_left_div_self, ← base_eq, h]
  have hh := hf i hi
  rw [base_eq] at hh
  constructor
  · intro hx
    by_contra! hn
    rw [Nat.div_eq_of_lt hn] at hx
    omega
  · intro hx
    apply Nat.div_eq_of_lt_le <;> omega

def mask (b n : ℕ) : ℕ :=
  mid b * (((1 <<< ((b+1)*n)) - 1) / (base b - 1))

lemma mask_eq (b n : ℕ) : mask b n = word (base b) n (fun _ => mid b) := by
  have h : 2 ≤ base b := by rw [base_eq]; have := mid_pos b; omega
  have he : 1 <<< ((b+1)*n) = base b ^ n := by
    simp [base, Nat.shiftLeft_eq, pow_mul]
  unfold mask word
  rw [he, ← Nat.geomSum_eq h, ← sum_mul, mul_comm]

def compareWords (b n p q : ℕ) : Bool :=
  let m := mask b n
  (m &&& (p + m - q)) == m

theorem compareWords_sound {b n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < n, f j < mid b) (hg : ∀ j < n, g j < mid b)
    (hc : compareWords b n (word (base b) n f) (word (base b) n g) = true) :
    ∀ j < n, g j ≤ f j := by
  let M := fun _ : ℕ => mid b
  let t := fun j => f j + mid b - g j
  have hm : ∀ j < n, M j < base b := by
    intro j _
    have := mid_pos b
    rw [base_eq]
    unfold M
    omega
  have ht : ∀ j < n, t j < base b := by
    intro j hj
    have := hf j hj
    rw [base_eq]
    unfold t
    omega
  have he : word (base b) n f + word (base b) n M - word (base b) n g =
      word (base b) n t := by
    apply Nat.sub_eq_of_eq_add
    unfold word
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← mul_add, ← mul_add]
    have := hg j (mem_range.mp hj)
    unfold M t
    congr 1
    omega
  simp only [compareWords, beq_iff_eq, mask_eq] at hc
  rw [he] at hc
  intro j hj
  have h := congrArg (fun x : ℕ => x.testBit ((b+1)*j+b)) hc
  have hh := (limb hm hj).2 le_rfl
  rw [Nat.testBit_and, hh, Bool.true_and] at h
  have hx := (limb ht hj).1 h
  have := mid_pos b
  unfold t at hx
  omega

variable {ι : Type} [Fintype ι]

def code (s e : ι → ℕ) := ∑ j, s j * e j

def mono (x : ι → ℝ) (d e : ι → ℕ) :=
  ∏ j, x j ^ e j * (1 - x j) ^ (d j - e j)

lemma code_add (s a b : ι → ℕ) : code s (a+b) = code s a + code s b := by
  simp [code, mul_add, sum_add_distrib]

lemma mono_add (x : ι → ℝ) {d e f g : ι → ℕ} (h : e ≤ d) (h' : g ≤ f) :
    mono x (d+f) (e+g) = mono x d e * mono x f g := by
  unfold mono
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj : (d+f) j - (e+g) j = (d j-e j)+(f j-g j) := by
    have h₁ : e j ≤ d j := h j
    have h₂ : g j ≤ f j := h' j
    simp only [Pi.add_apply]
    omega
  rw [hj, Pi.add_apply, pow_add, pow_add]
  ring

abbrev Pair := ℕ × ℕ

def Rep (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pair) (y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (e : I → ι → ℕ), (∀ i, e i ≤ d) ∧
    (∑ i, m i) = p.1 ∧ (∑ i, base b ^ code s (e i) * m i) = p.2 ∧
    (∑ i, (m i : ℝ) * mono x d (e i)) = y

namespace Rep

variable {x : ι → ℝ} {s d f : ι → ℕ} {b : ℕ} {p q : Pair} {y z : ℝ}

theorem term {e : ι → ℕ} (he : e ≤ d) (t : ℕ) :
    Rep x s b d (t, base b ^ code s e * t) ((t : ℝ) * mono x d e) := by
  refine ⟨Unit, inferInstance, fun _ => t, fun _ => e, fun _ => he, ?_, ?_, ?_⟩ <;> simp

theorem zero (d : ι → ℕ) : Rep x s b d 0 0 := by
  change Rep x s b d (0,0) 0
  simpa using term (x:=x) (s:=s) (b:=b) (le_refl d) 0

theorem add (h : Rep x s b d p y) (h' : Rep x s b d q z) :
    Rep x s b d (p+q) (y+z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim a c, Sum.elim e g, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact he i
    · exact hg j
  · simp [Fintype.sum_sum_type, ha, hc]
  · simp [Fintype.sum_sum_type, hp, hq]
  · simp [Fintype.sum_sum_type, hy, hz]

theorem mul (h : Rep x s b d p y) (h' : Rep x s b f q z) :
    Rep x s b (d+f) (p*q) (y*z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I × J, inferInstance, fun ij => a ij.1 * c ij.2,
    fun ij => e ij.1 + g ij.2, fun ij => add_le_add (he _) (hg _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Prod.fst_mul, ← ha, ← hc, sum_mul_sum]
  · rw [Fintype.sum_prod_type, Prod.snd_mul, ← hp, ← hq, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [code_add, pow_add]
    ring
  · rw [Fintype.sum_prod_type, ← hy, ← hz, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mono_add x (he i) (hg j), Nat.cast_mul]
    ring

end Rep

structure Grid (s d : ι → ℕ) (n : ℕ) : Prop where
  fits : ∀ {e}, e ≤ d → code s e < n
  inj : ∀ {e f}, e ≤ d → f ≤ d → code s e = code s f → e = f

lemma Grid.empty (s d : Fin 0 → ℕ) : Grid s d 1 := by
  constructor
  · intros
    simp [code]
  · intros
    ext i
    exact Fin.elim0 i

lemma Grid.next {m n : ℕ} {s d : Fin (m+1) → ℕ}
    (h0 : s 0 = n) (h : Grid (fun j : Fin m => s j.succ) (fun j => d j.succ) n) :
    Grid s d (n * (d 0 + 1)) := by
  let t := fun j : Fin m => s j.succ
  let cut := fun (e : Fin (m+1) → ℕ) (j : Fin m) => e j.succ
  have he : ∀ e, code s e = n * e 0 + code t (cut e) := by
    intro e
    unfold code
    rw [Fin.sum_univ_succ, h0]
  have ht : ∀ e, e ≤ d → code t (cut e) < n :=
    fun e h' => h.fits (e := cut e) (fun i => h' i.succ)
  constructor
  · intro e h'
    rw [he]
    calc
      _ < n * e 0 + n := Nat.add_lt_add_left (ht e h') _
      _ = n * (e 0 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n (Nat.add_le_add_right (h' 0) _)
  · intro e f he' hf' hcode
    rw [he, he] at hcode
    have hn : n > 0 := Nat.zero_lt_of_lt (ht e he')
    have heq : code t (cut e) = code t (cut f) := by
      have hp := congrArg (fun z => z % n) hcode
      rw [add_comm, add_comm (n * f 0), Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht e he'), Nat.mod_eq_of_lt (ht f hf')] at hp
      exact hp
    have hcut : cut e = cut f :=
      h.inj (fun j => he' j.succ) (fun j => hf' j.succ) heq
    rw [heq] at hcode
    funext i
    cases i using Fin.cases with
    | zero => exact Nat.mul_left_cancel hn (Nat.add_right_cancel hcode)
    | succ j => exact congrFun hcut j

def UnitBox (x : ι → ℝ) := ∀ j, 0 ≤ x j ∧ x j ≤ 1

lemma Grid.lookup {s d : ι → ℕ} {n : ℕ} {x : ι → ℝ} (h : Grid s d n)
    (hx : UnitBox x) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i) ∧ ∀ e, e ≤ d → f (code s e) = mono x d e := by
  classical
  let hits := fun i => ∃ e, e ≤ d ∧ code s e = i
  refine ⟨fun i => if ha : hits i then mono x d ha.choose else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · apply prod_nonneg
      intro j _
      exact mul_nonneg (pow_nonneg (hx j).1 _) (pow_nonneg (sub_nonneg.mpr (hx j).2) _)
    · exact le_rfl
  · intro e he
    have ha : hits (code s e) := ⟨e, he, rfl⟩
    dsimp only
    rw [dite_eq_left ha, h.inj ha.choose_spec.1 he ha.choose_spec.2]

lemma Rep.read {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p : Pair} {y : ℝ}
    {f : ℕ → ℝ} (h : Rep x s b d p y) (hg : Grid s d n)
    (hf : ∀ e, e ≤ d → f (code s e) = mono x d e) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ p.1) ∧ word (base b) n a = p.2 ∧
      (∑ j ∈ range n, (a j : ℝ) * f j) = y := by
  obtain ⟨I, hi, m, e, he, hm, hp, hy⟩ := h
  let g := fun i => code s (e i)
  have map : ∀ i ∈ (univ : Finset I), g i ∈ range n :=
    fun i _ => mem_range.mpr (hg.fits (he i))
  refine ⟨fun j => ∑ i with g i = j, m i, ?_, ?_, ?_⟩
  · intro i
    rw [← hm]
    exact sum_le_sum_of_subset (filter_subset _ _)
  · rw [← hp, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
  · rw [← hy, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
    exact congrArg (fun t => (m i : ℝ) * t) (hf _ (he i))

def check (b n : ℕ) (p q : Pair) : Bool :=
  decide (p.1 < mid b) && decide (q.1 < mid b) && compareWords b n p.2 q.2

theorem Rep.sound {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p q : Pair} {y z : ℝ}
    (h : Rep x s b d p y) (h' : Rep x s b d q z) (hg : Grid s d n)
    (hx : UnitBox x) (hc : check b n p q = true) : z ≤ y := by
  obtain ⟨f, hf, he⟩ := hg.lookup hx
  obtain ⟨a, ha, hp, hy⟩ := h.read hg he
  obtain ⟨c, hc', hq, hz⟩ := h'.read hg he
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← hp, ← hq] at hc
  have hj := compareWords_sound (fun i _ => (ha i).trans_lt hc.1.1)
    (fun i _ => (hc' i).trans_lt hc.1.2) hc.2
  rw [← hz, ← hy]
  exact sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hj j (mem_range.mp hj'))) (hf j))

structure Pack where
  pos : Pair
  neg : Pair

def Pack.plus (p q : Pack) : Pack := ⟨p.pos + q.pos, p.neg + q.neg⟩
def Pack.minus (p q : Pack) : Pack := ⟨p.pos + q.neg, p.neg + q.pos⟩
def Pack.times (p q : Pack) : Pack :=
  ⟨p.pos * q.pos + p.neg * q.neg, p.pos * q.neg + p.neg * q.pos⟩
def Pack.pass (b n : ℕ) (p : Pack) : Bool := check b n p.pos p.neg
def Pack.const (m : ℕ) : Pack := ⟨(m,m),0⟩
def Pack.aff (b u L H : ℕ) : Pack :=
  ⟨(L+H, L + (H <<< ((b+1)*u))),0⟩

def Valid (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pack) (w : ℝ) : Prop :=
  ∃ y z, Rep x s b d p.pos y ∧ Rep x s b d p.neg z ∧ y-z=w

namespace Valid
variable {x : ι → ℝ} {s d e : ι → ℕ} {b n : ℕ} {p q : Pack} {y z : ℝ}

theorem plus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.plus q) (y+z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add hw, hv.add ht, by ring⟩

theorem minus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.minus q) (y-z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add ht, hv.add hw, by ring⟩

theorem times (h : Valid x s b d p y) (h' : Valid x s b e q z) :
    Valid x s b (d+e) (p.times q) (y*z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, (hu.mul hw).add (hv.mul ht), (hu.mul ht).add (hv.mul hw), by ring⟩

theorem sound (h : Valid x s b d p y) (hg : Grid s d n)
    (hx : UnitBox x) (hc : Pack.pass b n p = true) : 0 ≤ y := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact sub_nonneg.mpr (hu.sound hv hg hx hc)

theorem const (m : ℕ) : Valid x s b 0 (Pack.const m) m := by
  refine ⟨m, 0, ?_, Rep.zero _, by simp⟩
  change Rep x s b 0 (m,m) _
  simpa [code, mono] using
    Rep.term (x:=x) (s:=s) (b:=b) (le_refl (0 : ι → ℕ)) m

end Valid

def unit [DecidableEq ι] (i : ι) : ι → ℕ := fun j => if i = j then 1 else 0

lemma Valid.aff [DecidableEq ι] {x : ι → ℝ} {s : ι → ℕ} {b : ℕ} (i : ι) (L H : ℕ) :
    Valid x s b (unit i) (Pack.aff b (s i) L H)
      ((L : ℝ)*(1-x i)+(H : ℝ)*x i) := by
  have ha := Rep.term (x:=x) (s:=s) (b:=b) (e:=0) (d:=unit i)
    (fun _ => Nat.zero_le _) L
  have hb := Rep.term (x:=x) (s:=s) (b:=b) (le_refl (unit i)) H
  have hl : mono x (unit i) 0 = 1-x i := by
    simp [mono, unit]
  have hh : mono x (unit i) (unit i) = x i := by
    simp [mono, unit]
  have hs : code s (unit i) = s i := by
    simp [code, unit, mul_ite]
  have hz : code s 0 = 0 := by simp [code]
  rw [hl, hz, pow_zero, one_mul] at ha
  rw [hh, hs, show base b ^ s i * H = H <<< ((b+1) * s i) by
    rw [mul_comm, Nat.shiftLeft_eq, pow_mul]; simp [base, Nat.shiftLeft_eq]] at hb
  exact ⟨_,_, ha.add hb, Rep.zero _, by ring⟩

lemma Valid.pad [DecidableEq ι] {x : ι → ℝ} {s d : ι → ℕ} {b : ℕ} {p : Pack} {y : ℝ}
    (h : Valid x s b d p y) (i : ι) :
    Valid x s b (d+unit i) (p.times (Pack.aff b (s i) 1 1)) y := by
  simpa using h.times (Valid.aff i 1 1)

end Bits

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

abbrev Block (n : ℕ) := Fin n → Pair

variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ}
    {p q : Pack} {y z : ℝ} {a b m r D : ℕ}

def Cert (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : Pack) (a : ℕ) (y : ℝ) : Prop := Valid x s b d p (a*y)

theorem Cert.add (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.plus q) a (y+z) := by
  subst e
  unfold Cert at *
  rw [mul_add]
  exact h.plus h'

theorem Cert.sub (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.minus q) a (y-z) := by
  subst e
  unfold Cert at *
  rw [mul_sub]
  exact h.minus h'

theorem Cert.mul (h : Cert x s b d p a y) (h' : Cert x s b e q m z) :
    Cert x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold Cert at *
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact h.times h'

theorem Cert.scale (h : Cert x s b d p a y) (m : ℕ) :
    Cert x s b d (p.times (Pack.const m)) (a*m) y := by
  unfold Cert at *
  simpa [mul_right_comm] using h.times (Valid.const m)

theorem Cert.lift (h : Cert x s b d p a y) (i : Fin n) :
    Cert x s b (d + unit i) (p.times (Pack.aff b (s i) 1 1)) a y :=
  Valid.pad h i

theorem Cert.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    Cert x s b 0 (Pack.const m) a y := by
  unfold Cert
  rw [h]
  exact Valid.const _

theorem Cert.yes (h : Cert x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : Pack.pass b m p = true) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (Valid.sound h hg hx ok) (by exact_mod_cast pa)

def Inside (D : ℕ) (B : Block n) (x : Fin n → ℝ) :=
  ∀ i, ((B i).1 : ℝ) ≤ D*x i ∧ D*x i ≤ (B i).2

lemma affine_unit {u v y : ℝ} (h : u ≤ y ∧ y ≤ v) :
    ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ u*(1-a)+v*a=y := by
  rcases (h.1.trans h.2).eq_or_lt with e|l
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  have p := sub_pos.mpr l
  refine ⟨(y-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr h.1) p.le,
    (div_le_one p).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

lemma Inside.build {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      Cert t s b (unit i) (Pack.aff b (s i) (B i).1 (B i).2) D (x i) := by
  choose t ht hw using fun i => affine_unit (h i)
  refine ⟨t,ht, fun i => ?_⟩
  unfold Cert
  rw [← hw i]
  exact Valid.aff _ _ _

/-- An internal node covers two intervals which meet at the given natural number.
Each leaf supplies a choice of inequality or a table index. -/
inductive Tree (n : ℕ) where
  | leaf : ℕ → Tree n
  | fork : Fin n → ℕ → Tree n → Tree n → Tree n

namespace Tree
def lower (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then ((B j).1,m) else B j
def upper (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then (m,(B j).2) else B j

def run (f : Block n → ℕ → Bool) : Tree n → Block n → Bool
  | .leaf r, B => f B r
  | .fork i m lo hi, B => run f lo (lower B i m) && run f hi (upper B i m)

theorem good {f : Block n → ℕ → Bool} {P : (Fin n → ℝ) → Prop}
    (sound : ∀ u B r, Inside D B u → f B r = true → P u)
    (t : Tree n) {B : Block n} (hx : Inside D B x) (v : t.run f B = true) : P x := by
  induction t generalizing B with
  | leaf r => exact sound x B r hx v
  | fork i m t q ht hq =>
    have h := Bool.and_eq_true_iff.mp v
    rcases le_total ((D:ℝ)*x i) m with e|e
    · refine ht ?_ h.1
      intro j
      by_cases r : j = i
      · subst j
        simpa [lower] using And.intro (hx i).1 e
      · simpa [lower,r] using hx j
    · refine hq ?_ h.2
      intro j
      by_cases r : j = i
      · subst j
        simpa [upper] using And.intro e (hx i).2
      · simpa [upper,r] using hx j

end Tree

def Proves (n D : ℕ) (test : Block n → Bool) (P : (Fin n → ℝ) → Prop) :=
  ∀ u B, Inside D B u → test B = true → P u

end Bits

/- A compressed representation of the positive and negative polynomial expansions.
The sum bounds all coefficients and the signed difference suffices to test them. -/

namespace Bits
open Finset
open scoped Classical

structure IntWord where
  size : ℕ
  val : ℤ

def IntWord.plus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val+q.val⟩
def IntWord.minus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val-q.val⟩
def IntWord.times (p q : IntWord) : IntWord := ⟨p.size*q.size,p.val*q.val⟩
def IntWord.const (m : ℕ) : IntWord := ⟨m,m⟩
def IntWord.aff (b u L H : ℕ) : IntWord :=
  ⟨L+H,↑(L+(H <<< ((b+1)*u)))⟩
def IntWord.bump (p : IntWord) (b u : ℕ) : IntWord :=
  ⟨p.size+p.size,p.val+(p.val <<< ((b+1)*u : ℕ))⟩
def IntWord.pass (b n : ℕ) (p : IntWord) : Bool :=
  let m := mask b n
  decide (p.size < mid b) && ((m &&& (p.val + (m:ℤ)).toNat) == m)

def Pack.compress (p : Pack) : IntWord :=
  ⟨p.pos.1+p.neg.1,(p.pos.2:ℤ)-p.neg.2⟩

lemma Pack.plus_eq (p q : Pack) :
    (p.plus q).compress=p.compress.plus q.compress := by
  simp [Pack.compress,Pack.plus,IntWord.plus]
  constructor <;> ring

lemma Pack.minus_eq (p q : Pack) :
    (p.minus q).compress=p.compress.minus q.compress := by
  simp [Pack.compress,Pack.minus,IntWord.minus]
  constructor <;> ring

lemma Pack.times_eq (p q : Pack) :
    (p.times q).compress=p.compress.times q.compress := by
  simp [Pack.compress,Pack.times,IntWord.times]
  constructor <;> ring

lemma Pack.const_eq (m : ℕ) : (Pack.const m).compress=IntWord.const m := by
  simp [Pack.compress,Pack.const,IntWord.const]

lemma Pack.aff_eq (b u L H : ℕ) :
    (Pack.aff b u L H).compress=IntWord.aff b u L H := by
  simp [Pack.compress,Pack.aff,IntWord.aff]

lemma Pack.bump_eq (p : Pack) (b u : ℕ) :
    (p.times (Pack.aff b u 1 1)).compress=p.compress.bump b u := by
  rw [Pack.times_eq,Pack.aff_eq]
  simp [IntWord.times,IntWord.aff,IntWord.bump,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  constructor <;> ring

lemma Pack.passed {b n : ℕ} {p : Pack} (h : IntWord.pass b n p.compress) :
    Pack.pass b n p := by
  have w : ((p.pos.2:ℤ)-p.neg.2+mask b n).toNat=p.pos.2+mask b n-p.neg.2 := by omega
  simp only [Pack.compress,IntWord.pass,Bool.and_eq_true,w] at h
  have hh : p.pos.1+p.neg.1 < mid b := of_decide_eq_true h.1
  simp only [Pack.pass,check,compareWords,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,h.2⟩

variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ}
    {p q : IntWord} {y z : ℝ} {a b m r D : ℕ}

def QR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : IntWord) (a : ℕ) (y : ℝ) : Prop := ∃ u : Pack, Cert x s b d u a y ∧ u.compress=p

theorem QR.add (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.plus q) a (y+z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.add h' eq,u.plus_eq v⟩

theorem QR.sub (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.minus q) a (y-z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.sub h' eq,u.minus_eq v⟩

theorem QR.mul (h : QR x s b d p a y) (h' : QR x s b e q m z) :
    QR x s b (d+e) (p.times q) (a*m) (y*z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.mul h',u.times_eq v⟩

theorem QR.scale (h : QR x s b d p a y) (m : ℕ) :
    QR x s b d (p.times (IntWord.const m)) (a*m) y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.scale m,by rw [Pack.times_eq,Pack.const_eq]⟩

theorem QR.lift (h : QR x s b d p a y) (i : Fin n) :
    QR x s b (d + unit i) (p.bump b (s i)) a y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.lift i,u.bump_eq b (s i)⟩

theorem QR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    QR x s b 0 (IntWord.const m) a y := ⟨_,Cert.atom m a y h,Pack.const_eq m⟩

theorem QR.yes (h : QR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : IntWord.pass b m p = true) : 0 ≤ y := by
  obtain ⟨u,h,rfl⟩ := h
  exact h.yes hg hx pa (Pack.passed ok)

lemma Inside.compressed {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      QR t s b (unit i) (IntWord.aff b (s i) (B i).1 (B i).2) D (x i) := by
  obtain ⟨t,ht,v⟩ := h.build s b
  exact ⟨t,ht,fun i => ⟨_,v i,Pack.aff_eq ..⟩⟩

end Bits

end Bounty
