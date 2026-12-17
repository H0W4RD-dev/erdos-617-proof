import Erdos617.From160

/-! The range from 70 through 159. -/

namespace Bounty

/- VIII. The estimates for r from 70 to 159 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Multiply
open Strong
variable {n : ℕ}

def extend (G : Web V) (n : ℕ) : Web (V × Fin n) where
  link i j := G.link i.1 j.1
  diag _ := G.diag _
  sym := G.sym

def copies (X : Finset V) (n : ℕ) := X ×ˢ (univ : Finset (Fin n))
def divide (w : V → ℝ) (n : ℕ) (j : V × Fin n) := w j.1/n
def combine (f : V × Fin n → ℝ) (i : V) := ∑ j, f (i,j)
def same (l : V → ℝ) (n : ℕ) (i : V × Fin n) := l i.1

lemma member {j : V × Fin n} : j ∈ copies X n ↔ j.1 ∈ X := by simp [copies]

lemma fold_sum (X : Finset V) (f : V × Fin n → ℝ) :
    ∑ i ∈ copies X n, f i = ∑ i ∈ X, combine f i := sum_product .. 

lemma fold_load (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) (i : V × Fin n) :
    load (extend G n) (copies X n) v i = load G X (combine v) i.1 := by
  rw [load,fold_sum,load]
  exact sum_congr rfl fun j _ => by rw [combine,combine,sum_mul]; rfl

lemma fold_sq (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) :
    sq (extend G n) (copies X n) v = sq G X (combine v) := by
  rw [sq,rect_load,fold_sum,sq,rect_load]
  refine sum_congr rfl fun j _ => ?_
  simp only [combine,fold_load,sum_mul]

lemma fold_len (X : Finset V) (l : V → ℝ) (v : V × Fin n → ℝ) :
    ∑ i ∈ copies X n,same l n i * v i = ∑ i ∈ X,l i * combine v i := by
  rw [fold_sum]
  exact sum_congr rfl fun j _ => by rw [combine,combine,mul_sum]; rfl

lemma lower {v : V × Fin n → ℝ} (nn : Nonneg (copies X n) v) : Nonneg X (combine v) :=
  fun _ hi => sum_nonneg fun _ _ => nn _ (member.mpr hi)

lemma cap (h : Cap G X a) (n : ℕ) : Cap (extend G n) (copies X n) a := by
  intro I s f
  have inj : Set.InjOn Prod.fst (↑I : Set (V × Fin n)) := by
    intro i hi j hj a
    exact by_contra fun ne => f _ hi _ hj ne (show G.link i.1 j.1 by rw [a]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply h
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact member.mp (s hj)
  intro i hi j hj ne
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact f k hk m hm fun e => ne (congrArg Prod.fst e)

variable [NeZero n]

lemma fold_divide (w : V → ℝ) (n : ℕ) [NeZero n] : combine (divide w n) = w := by
  ext i
  simp only [combine,divide,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)

omit [NeZero n] in
lemma norm_le (nw : Positive X w) (v : V × Fin n → ℝ) :
    normCost X w (combine v) ≤ normCost (copies X n) (divide w n) v := by
  rw [normCost,normCost,fold_sum]
  refine sum_le_sum fun i hi => ?_
  have p := nw i hi
  have q := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => v (i,j))
  rw [card_univ,Fintype.card_fin] at q
  simp only [combine,divide,← sum_div]
  field_simp
  linarith only [q]


lemma system (h : System G X w l δ a) (ud : δ ≤ 1) (n : ℕ) [NeZero n] :
    System (extend G n) (copies X n) (divide w n) (same l n) δ a := by
  refine ⟨fun _ hi => div_pos (h.pos _ (member.mp hi)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),
    fun _ hi => h.len _ (member.mp hi),cap h.cap n,?_⟩
  intro u nn
  rw [fold_sq,fold_len]
  exact (h.pal _ (lower nn)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (norm_le h.pos u) (sub_nonneg.mpr ud)) _)

lemma box (h : Box G X w l δ) (n : ℕ) [NeZero n] :
    Box (extend G n) (copies X n) (divide w n) (same l n) δ := by
  intro u nn p
  rw [fold_sq,fold_len]
  apply h _ (lower nn)
  conv_rhs => rw [← fold_divide w n]
  exact fun _ hi => sum_le_sum fun _ _ => p _ (member.mpr hi)

omit [NeZero n] in
lemma gap (h : Sharp.Gap X l) (n : ℕ) : Sharp.Gap (copies X n) (same l n) :=
  fun _ hi => h _ (member.mp hi)

lemma total (X : Finset V) (w : V → ℝ) (n : ℕ) [NeZero n] :
    (∑ i ∈ copies X n, divide w n i) = ∑ i ∈ X, w i := by rw [fold_sum,fold_divide]

lemma energy_eq (G : Web V) (X : Finset V) (w : V → ℝ) (a n : ℕ) [NeZero n] :
    energy (extend G n) (copies X n) (divide w n) a = energy G X w a := by
  rw [energy,energy,total,fold_sq,fold_divide]

lemma length_eq (X : Finset V) (w l : V → ℝ) (n : ℕ) [NeZero n] :
    lengthCost (copies X n) (divide w n) (same l n) = lengthCost X w l := by
  rw [lengthCost,lengthCost,fold_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n,divide w n (i,j)*(l i-1)) = _
  rw [← sum_mul]
  exact congrArg (·*(l i-1)) (congrFun (fold_divide w n) i)

omit [NeZero n] in
lemma row_eq (G : Web V) (X : Finset V) (x : V × Fin n) :
    row (extend G n) (copies X n) x = copies (row G X x.1) n := by
  ext j
  simp only [row,mem_filter,member]
  rfl


def ramp (n : ℕ) (t : V → ℝ) (i : V × Fin n) :=
  min 1 (max 0 ((n:ℝ)*t i.1-i.2.val))

omit [NeZero n] in
lemma ramp_cont (V : Type) (n : ℕ) : Continuous (ramp (V:=V) n) := by
  unfold ramp
  fun_prop

omit [NeZero n] in
lemma ramp_low (n : ℕ) (t : V → ℝ) : 0 ≤ ramp n t := fun _ => le_min zero_le_one (le_max_left ..)

omit [NeZero n] in
lemma ramp_top (n : ℕ) (t : V → ℝ) : ramp n t ≤ fun _ => 1 := fun _ => min_le_left ..

omit [NeZero n] in
lemma on {i : V × Fin n} (h : 0 < ramp n t i) : 0 < (n:ℝ)*t i.1-i.2.val :=
  lt_of_not_ge fun g => by simp [ramp,max_eq_left g] at h

omit [NeZero n] in
lemma below {i : V × Fin n} (h : ramp n t i < 1) : (n:ℝ)*t i.1-i.2.val < 1 := by
  by_contra! g
  exact (not_lt.mpr (le_min le_rfl (le_max_of_le_right g))) h

omit [NeZero n] in
lemma thin_row (n : ℕ) (t : V → ℝ) (i : V) :
    ∑ j : Fin n,ramp n t (i,j)*(1-ramp n t (i,j)) ≤ 1 := by
  let p := fun j => 0 < ramp n t (i,j) ∧ ramp n t (i,j) < 1
  have eq (j) (e : ¬p j) : ramp n t (i,j)*(1-ramp n t (i,j)) = 0 := by
    rcases eq_or_lt_of_le (ramp_low n t (i,j)) with a|a
    · simp [← a]
    have u := le_of_not_gt fun h => e ⟨a,h⟩
    rw [le_antisymm (ramp_top n t (i,j)) u]
    norm_num
  by_cases u : ∃ j, p j
  · obtain ⟨j,hj⟩ := u
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact (mul_le_of_le_one_right hj.1.le (sub_le_self _ hj.1.le)).trans hj.2.le
    intro k _ ne
    apply eq
    intro e
    have v := on hj.1
    have u := on e.1
    have x := below hj.2
    have y := below e.2
    simp only at u v x y
    rcases lt_or_gt_of_ne ne with b|b
    · have a : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt b
      linarith only [a,v,y]
    have a : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt b
    linarith only [a,u,x]
  rw [sum_eq_zero (fun j _ => eq j (fun g => u ⟨j,g⟩))]
  exact zero_le_one


open Game617 Soft

lemma low_variance (pw : Nonneg Y w) (n : ℕ) [NeZero n] (t : V → ℝ) :
    variance (copies Y n) (divide w n) (ramp n t) ≤ (∑ i ∈ Y,w i)/n := by
  unfold variance Projected.spread
  refine le_trans (sum_le_sum_of_subset_of_nonneg (part_sub ..) ?_) ?_
  · intro i hi _
    exact mul_nonneg (mul_nonneg (div_nonneg (pw _ (member.mp hi)) (Nat.cast_nonneg n))
      (ramp_low n t i)) (sub_nonneg.mpr (ramp_top n t i))
  rw [copies,sum_product,sum_div]
  refine sum_le_sum fun i hi => ?_
  simp only [divide,mul_assoc,← mul_sum]
  exact mul_le_of_le_one_right (div_nonneg (pw _ ‹_›) (Nat.cast_nonneg n)) (thin_row n t _)

variable [Fintype V]
abbrev Copies (V : Type) (n : ℕ) := V × Fin n
abbrev Dual (V : Type) (n : ℕ) := (Copies V n → ℝ) × Moment (Copies V n)

def direct (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t : V → ℝ) (i : V) :=
  univ.sup' univ_nonempty fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)

def choice (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t z : V → ℝ) :=
  ∑ i, direct S r θ p t i * z i

def Uniform (E : Finset (Copies V n × Copies V n)) (r : Copies V n → ℝ) :=
  ∀ (i : V) (j k : Fin n), r (i,j) = r (i,k) ∧
    (∀ a, ((i,j),a) ∈ E → ((i,k),a) ∈ E) ∧
    (∀ a, (a,(i,j)) ∈ E → (a,(i,k)) ∈ E)

lemma choose (S : Tester (Copies V n)) (E : Finset (Copies V n × Copies V n))
    (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t : V → ℝ)
    (un : Uniform E r) (ht : t ∈ Set.Icc 0 (fun _ => 1))
    (best : ∀ z ∈ Set.Icc 0 (fun _ => 1), choice S r θ p t z ≤ choice S r θ p t t) :
    S.Chooses E r θ p.1 (ramp n t) p.2 := by
  rintro ⟨i,j⟩
  have a := box_best univ (direct S r θ p t) t ht best (mem_univ i)
  constructor
  · intro b
    have q := on b
    change 0 < (n:ℝ)*t i-j.val at q
    have f : 0 < t i := pos_of_mul_pos_right (by linarith only [q,Nat.cast_nonneg (α:=ℝ) j.val]
      : 0 < (n:ℝ)*t i) (Nat.cast_nonneg _)
    have k := nonneg_of_mul_nonneg_left a.2 f
    unfold direct at k
    obtain ⟨u,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j))
    rw [eq] at k
    exact ⟨(i,u),(un i j u).1,(un i j u).2.1,(un i j u).2.2,sub_nonneg.mp k⟩
  intro b
  have q := below b
  change (n:ℝ)*t i-j.val < 1 at q
  have u : t i < 1 := by
    by_contra! e
    have m : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    linarith only [m,q,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have f : direct S r θ p t i ≤ 0 := by
    by_contra! y
    linarith only [a.1,mul_pos y (sub_pos.mpr u)]
  have m := (le_sup' (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)) (mem_univ j)).trans f
  exact sub_nonpos.mp m


variable (S : Tester (Copies V n)) {R : (Copies V n → ℝ) → Copies V n → ℝ}
open Game617.Tester

lemma choice_cont (hr : Continuous R) (θ : ℝ) :
    Continuous (fun p : Dual V n × (V → ℝ) × (V → ℝ) =>
      choice S (R (ramp n p.2.1)) θ p.1 p.2.1 p.2.2) := by
  let D := Dual V n × (V → ℝ) × (V → ℝ)
  let f : D → Copies V n → ℝ := fun p => ramp n p.2.1
  have ct : Continuous f := (ramp_cont _ _).comp (continuous_fst.comp continuous_snd)
  have h (i : V) (j : Fin n) :
      Continuous (fun p : D => S.coeff (R (f p)) θ p.1 (f p) (i,j)) := by
    have e : Continuous (fun p : D => S.diag (f p) (i,j) p.1.2) :=
      (S.cdiag (i,j)).comp (ct.prodMk (continuous_snd.comp continuous_fst))
    have a : Continuous (fun p : D => R (f p) (i,j)) :=
      (continuous_apply (i,j)).comp (hr.comp ct)
    have b : Continuous (fun p : D => p.1.1 (i,j)) :=
      (continuous_apply (i,j)).comp (continuous_fst.comp continuous_fst)
    exact continuous_const.sub (((continuous_const.mul e).add a).add b)
  have k (i : V) :
      Continuous (fun p : D => direct S (R (f p)) θ p.1 p.2.1 i) :=
    Continuous.finset_sup'_apply (f:=fun (j : Fin n) (p : D) =>
      S.coeff (R (f p)) θ p.1 (f p) (i,j)) univ_nonempty (fun j _ => h i j)
  exact continuous_finsetSum _ fun i _ =>
    (k i).mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

lemma choice_combo (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t x y : V → ℝ)
    (a b : ℝ) :
    choice S r θ p t (a • x+b • y) = a*choice S r θ p t x+b*choice S r θ p t y := by
  unfold choice
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem equilibrium (E : Finset (Copies V n × Copies V n)) {w : Copies V n → ℝ}
    (pw : ∀ i, 0 < w i) (hr : Continuous R) (nr : ∀ t i, 0 ≤ R t i)
    (un : ∀ t, Uniform E (R t)) (θ : ℝ) :
    ∃ u c t Q, S.Equil E w (R (ramp n t)) θ u c (ramp n t) Q := by
  have pc := (ceiling_pos pw).le
  have ct := ramp_cont V n
  obtain ⟨u,h,⟨c,Q⟩,⟨a,b⟩,t,l,u1,d1,t1⟩ := saddle_point
    (Set.Icc 0 (fun _ : Copies V n × Copies V n => ceiling w))
    (fees w (ceiling w) ×ˢ domain w (ceiling w))
    (Set.Icc 0 (fun _ : V => (1:ℝ))) (convex_Icc ..)
    ((fees_convex ..).prod (domain_convex ..)) (convex_Icc ..)
    isCompact_Icc ((fees_compact pw _).prod (domain_compact pw _)) isCompact_Icc
    ⟨0,le_rfl,fun _ => pc⟩ ⟨(0,0),fees_zero w pc,domain_zero w pc⟩
    ⟨0,le_rfl,fun _ => zero_le_one⟩
    (fun u p t => S.payoff E w (R (ramp n t)) u p (ramp n t))
    (fun p t => choice S (R (ramp n t)) θ p t)
    ((S.payoff_adaptive E w hr).comp (by fun_prop : Continuous
      (fun p : ((Copies V n × Copies V n) → ℝ) × Dual V n × (V → ℝ) =>
        (p.1,p.2.1,ramp n p.2.2)))) (choice_cont S hr θ)
    (fun u v p t => S.payoff_left E w (R (ramp n t)) u v p (ramp n t))
    (fun u p q t => S.payoff_right E w (R (ramp n t)) u p q (ramp n t))
    (fun p t x y a b _ => choice_combo S (R (ramp n t)) θ p t x y a b)
  exact ⟨u,c,t,Q,pw,nr _,h,a,b,⟨ramp_low n t,ramp_top n t⟩,u1,
    fun d hd R hR => d1 (d,R) ⟨hd,hR⟩,choose S _ _ _ _ _ (un _) l t1⟩


open Desk Savings Track

omit [NeZero n] [Fintype V] in
lemma uniform {L : Copies V n → ℝ} (f : ∀ i j k, L (i,j) = L (i,k)) :
    Uniform (market (extend G n) (copies Y n)) (stocked (copies Y n) L) := by
  intro i j k
  refine ⟨?_,?_,?_⟩
  · simp only [stocked,member,f i j k]
  · intro a h
    rw [Desk.mem] at h ⊢
    exact ⟨member.mpr ((member (j:=(i,j))).mp h.1),h.2⟩
  intro a h
  rw [Desk.mem] at h ⊢
  exact ⟨h.1,member.mpr ((member (j:=(i,j))).mp h.2.1),h.2.2⟩

omit [NeZero n] [Fintype V] in
lemma uniform_price (w l : V → ℝ) (z γ ν β : ℝ) (t : Copies V n → ℝ) (i : V) (j k : Fin n) :
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,j) =
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,k) := by
  unfold Track.price same Arcs.surplus deep Track.front
  rw [fold_load,fold_load]
  rfl

theorem acquire (G : Web V) (pw : Positive Y w) (n : ℕ) [NeZero n]
    (L : (Copies V n → ℝ) → Copies V n → ℝ) (ct : Continuous L)
    (nl : ∀ t, Nonneg (copies Y n) (L t))
    (cl : ∀ t i j k, L t (i,j) = L t (i,k))
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : Copies V n → ℝ) (a : ℝ) (D : Arcs (Copies V n) (Copies V n × Copies V n)),
      Chart (extend G n) (copies Y n) (divide w n) (L t) t g δ θ a D ∧
      SpreadBound D (copies Y n) (part (copies Y n) t) (divide w n) δ ∧
      variance (copies Y n) (divide w n) t ≤ (∑ i ∈ Y,w i)/n := by
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let U := copies Y n
  let W := divide w n
  let R := extend G n
  have pos : Positive U W := fun i hi => div_pos (pw _ (member.mp hi)) pn
  have a (i : Copies V n) : 0 < stocked U W i := by unfold stocked; split; exact pos _ ‹_›; norm_num
  have b (t : Copies V n → ℝ) (i : Copies V n) : 0 ≤ stocked U (L t) i := by
    unfold stocked; split; exact nl t _ ‹_›; norm_num
  have c : Continuous fun t => stocked U (L t) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ U
    · simp only [stocked,hi,ite_true]
      fun_prop
    simp only [stocked,hi,ite_false]
    fun_prop
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := Multiply.equilibrium (Projected.testing s (stocked U W)) (market R U)
    a c b (fun t => uniform (cl t)) θ
  let e := ramp n t
  have y : Play R U (part U e) (U.filter (fun i => e i=1)) W (L e) s θ u c e Q := ⟨h,ht,rfl,rfl⟩
  have B := record y pos
  refine ⟨_,_,_,_,B,spread_of B.pat pos ud e (fun i _ => h.cube.1 i) (fun i _ => h.cube.2 i)
    y.focus ?_,low_variance pw.nn n t⟩
  intro v
  apply le_trans _ (y.primal _ v)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) s (le_max_left ..))

end Multiply

end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone


def single (rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU : ℕ) (B : Block 6) : Bool :=
  let b := 342
  let a0 := Pack.const 1
  let a1 := Pack.aff b 32 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 32 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const 2
  let a6 := Pack.const rateY
  let a7 := Pack.const 1
  let a8 := a6.times a7
  let a9 := a5.times a8
  let a10 := a2.plus a9
  let a11 := Pack.const bandB
  let a12 := a11.times a7
  let a13 := a10.times a12
  let a14 := Pack.aff b 8 (B 2).1 (B 2).2
  let a15 := a13.times a14
  let a16 := Pack.const ratioQ
  let a17 := a16.times a7
  let a18 := Pack.aff b 192 (B 0).1 (B 0).2
  let a19 := a18.times a1
  let a20 := a17.times a19
  let a21 := a12.times (Pack.aff b 8 1 1)
  let a22 := a21.minus a14
  let a23 := a20.times a22
  let a24 := a15.times (Pack.const 100000)
  let a25 := a24.times (Pack.aff b 192 1 1)
  let a26 := a25.times (Pack.aff b 32 1 1)
  let a27 := a26.plus a23
  let a28 := Pack.const flagL
  let a29 := a28.times a7
  let a30 := Pack.const 8
  let a31 := a30.times a1
  let a32 := Pack.const 29
  let a33 := Pack.aff b 1 (B 5).1 (B 5).2
  let a34 := a32.times a33
  let a35 := a31.times (Pack.aff b 1 1 1)
  let a36 := a34.times (Pack.aff b 32 1 1)
  let a37 := a35.plus a36
  let a38 := a37.times a1
  let a39 := Pack.const 17
  let a40 := a39.times a33
  let a41 := a40.times (Pack.const 2500)
  let a42 := a41.times (Pack.aff b 32 1 1)
  let a43 := a42.times (Pack.aff b 32 1 1)
  let a44 := a38.plus a43
  let a45 := a29.times a44
  let a46 := a2.times (Pack.aff b 192 1 1)
  let a47 := a18.minus a46
  let a48 := Pack.const rateS
  let a49 := a48.times a7
  let a50 := a4.times (Pack.const 100000)
  let a51 := a50.times (Pack.aff b 192 1 1)
  let a52 := a51.minus a19
  let a53 := a49.times a52
  let a54 := a0.times (Pack.const 1000000000000000)
  let a55 := a54.times (Pack.aff b 192 1 1)
  let a56 := a55.times (Pack.aff b 32 1 1)
  let a57 := a56.minus a53
  let a58 := a47.times a57
  let a59 := a45.times (Pack.const 4000)
  let a60 := a59.times (Pack.aff b 192 1 1)
  let a61 := a60.times (Pack.aff b 192 1 1)
  let a62 := a58.times (Pack.aff b 32 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a61.plus a63
  let a65 := Pack.const 24999
  let a66 := a65.times a18
  let a67 := a0.times (Pack.const 10000000000)
  let a68 := a67.times (Pack.aff b 192 1 1)
  let a69 := a68.minus a66
  let a70 := a9.times a69
  let a71 := a70.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 192 1 1)
  let a73 := a72.times (Pack.aff b 32 1 1)
  let a74 := a73.times (Pack.aff b 32 1 1)
  let a75 := a74.times (Pack.aff b 1 1 1)
  let a76 := a64.minus a75
  let a77 := Pack.const flagI
  let a78 := a77.times a7
  let a79 := Pack.const 49
  let a80 := a79.times a33
  let a81 := Pack.aff b 4 (B 3).1 (B 3).2
  let a82 := a1.times a81
  let a83 := a80.times (Pack.const 4000)
  let a84 := a83.times (Pack.aff b 32 1 1)
  let a85 := a84.times (Pack.aff b 4 1 1)
  let a86 := a82.times (Pack.aff b 1 1 1)
  let a87 := a85.minus a86
  let a88 := Pack.const 19
  let a89 := a88.times a1
  let a90 := a89.times a1
  let a91 := a87.times (Pack.const 10)
  let a92 := a91.times (Pack.aff b 32 1 1)
  let a93 := a90.times (Pack.aff b 4 1 1)
  let a94 := a93.times (Pack.aff b 1 1 1)
  let a95 := a92.minus a94
  let a96 := a78.times a95
  let a97 := a76.times (Pack.aff b 4 1 1)
  let a98 := a96.times (Pack.const 10000)
  let a99 := a98.times (Pack.aff b 192 1 1)
  let a100 := a99.times (Pack.aff b 192 1 1)
  let a101 := a97.minus a100
  let a102 := Pack.const rateX
  let a103 := a102.times a7
  let a104 := Pack.const shiftX
  let a105 := a104.times a7
  let a106 := a52.times (Pack.aff b 8 1 1)
  let a107 := a14.times (Pack.const 100000)
  let a108 := a107.times (Pack.aff b 192 1 1)
  let a109 := a108.times (Pack.aff b 32 1 1)
  let a110 := a106.minus a109
  let a111 := a105.times a110
  let a112 := a103.times (Pack.const 10000000000)
  let a113 := a112.times (Pack.aff b 192 1 1)
  let a114 := a113.times (Pack.aff b 32 1 1)
  let a115 := a114.times (Pack.aff b 8 1 1)
  let a116 := a115.plus a111
  let a117 := a49.times a116
  let a118 := Pack.const 107
  let a119 := a118.times a1
  let a120 := a118.times (Pack.const 100000)
  let a121 := a120.times (Pack.aff b 32 1 1)
  let a122 := a121.plus a119
  let a123 := a122.times a33
  let a124 := a0.times (Pack.const 1000000000000)
  let a125 := a124.times (Pack.aff b 32 1 1)
  let a126 := a125.times (Pack.aff b 1 1 1)
  let a127 := a126.plus a123
  let a128 := a127.times a14
  let a129 := a0.times (Pack.const 100000000000000000)
  let a130 := a129.times (Pack.aff b 32 1 1)
  let a131 := a130.times (Pack.aff b 8 1 1)
  let a132 := a131.times (Pack.aff b 1 1 1)
  let a133 := a132.minus a128
  let a134 := Pack.const flagH
  let a135 := a134.times a7
  let a136 := a135.times a47
  let a137 := a136.times a1
  let a138 := a133.times (Pack.aff b 192 1 1)
  let a139 := a137.times (Pack.const 100)
  let a140 := a139.times (Pack.aff b 8 1 1)
  let a141 := a140.times (Pack.aff b 1 1 1)
  let a142 := a138.minus a141
  let a143 := a5.times a142
  let a144 := Pack.const rateR
  let a145 := a144.times a7
  let a146 := a145.times a33
  let a147 := a146.times a19
  let a148 := a0.times (Pack.const 100000000000000000000)
  let a149 := a148.times (Pack.aff b 192 1 1)
  let a150 := a149.times (Pack.aff b 32 1 1)
  let a151 := a150.times (Pack.aff b 1 1 1)
  let a152 := a151.plus a147
  let a153 := a152.times a116
  let a154 := a143.times (Pack.const 1000000000000000000)
  let a155 := a154.times (Pack.aff b 192 1 1)
  let a156 := a155.times (Pack.aff b 32 1 1)
  let a157 := a156.minus a153
  let a158 := a117.times a157
  let a159 := Pack.const 2
  let a160 := a159.times a1
  let a161 := a0.times (Pack.const 500000)
  let a162 := a161.times (Pack.aff b 32 1 1)
  let a163 := a162.minus a160
  let a164 := a117.times a163
  let a165 := a8.times (Pack.const 500000000000000000000)
  let a166 := a165.times (Pack.aff b 192 1 1)
  let a167 := a166.times (Pack.aff b 32 1 1)
  let a168 := a167.times (Pack.aff b 32 1 1)
  let a169 := a168.times (Pack.aff b 8 1 1)
  let a170 := a164.minus a169
  let a171 := Pack.const rateM
  let a172 := a171.times a7
  let a173 := a172.times a1
  let a174 := a173.times (Pack.const 5000000000000000)
  let a175 := a174.times (Pack.aff b 192 1 1)
  let a176 := a175.times (Pack.aff b 32 1 1)
  let a177 := a176.times (Pack.aff b 8 1 1)
  let a178 := a170.minus a177
  let a179 := Pack.aff b 2 (B 4).1 (B 4).2
  let a180 := a178.times a179
  let a181 := a158.times (Pack.aff b 2 1 1)
  let a182 := a180.times (Pack.const 2000000000000000000000000)
  let a183 := a182.times (Pack.aff b 192 1 1)
  let a184 := a183.times (Pack.aff b 192 1 1)
  let a185 := a184.times (Pack.aff b 32 1 1)
  let a186 := a185.times (Pack.aff b 8 1 1)
  let a187 := a186.times (Pack.aff b 1 1 1)
  let a188 := a181.minus a187
  let a189 := Pack.const ratioP
  let a190 := a189.times a7
  let a191 := a2.minus a190
  let a192 := Pack.const 75001
  let a193 := Pack.const 1
  let a194 := a193.times a179
  let a195 := a192.times (Pack.const 2)
  let a196 := a195.times (Pack.aff b 2 1 1)
  let a197 := a196.minus a194
  let a198 := Pack.const flagB
  let a199 := a198.times a7
  let a200 := a65.times (Pack.const 2)
  let a201 := a200.times (Pack.aff b 2 1 1)
  let a202 := a201.minus a194
  let a203 := a199.times a202
  let a204 := a197.times (Pack.const 100000)
  let a205 := a204.plus a203
  let a206 := a191.times a205
  let a207 := a206.times (Pack.const 5000000000000000000000000000000000000000)
  let a208 := a207.times (Pack.aff b 192 1 1)
  let a209 := a208.times (Pack.aff b 192 1 1)
  let a210 := a209.times (Pack.aff b 192 1 1)
  let a211 := a210.times (Pack.aff b 32 1 1)
  let a212 := a211.times (Pack.aff b 32 1 1)
  let a213 := a212.times (Pack.aff b 32 1 1)
  let a214 := a213.times (Pack.aff b 8 1 1)
  let a215 := a214.times (Pack.aff b 8 1 1)
  let a216 := a215.times (Pack.aff b 1 1 1)
  let a217 := a188.minus a216
  let a218 := a18.times a217
  let a219 := a101.times (Pack.const 10000000000000000000000000000000000000000)
  let a220 := a219.times (Pack.aff b 192 1 1)
  let a221 := a220.times (Pack.aff b 192 1 1)
  let a222 := a221.times (Pack.aff b 32 1 1)
  let a223 := a222.times (Pack.aff b 8 1 1)
  let a224 := a223.times (Pack.aff b 8 1 1)
  let a225 := a224.times (Pack.aff b 2 1 1)
  let a226 := a218.times (Pack.aff b 4 1 1)
  let a227 := a225.plus a226
  let a228 := a10.times (Pack.const 100000)
  let a229 := a228.times (Pack.aff b 32 1 1)
  let a230 := a229.plus a173
  let a231 := a81.times a230
  let a232 := a231.times (Pack.const 1000000000000000000000000000000000000000000000)
  let a233 := a232.times (Pack.aff b 192 1 1)
  let a234 := a233.times (Pack.aff b 192 1 1)
  let a235 := a234.times (Pack.aff b 192 1 1)
  let a236 := a235.times (Pack.aff b 192 1 1)
  let a237 := a236.times (Pack.aff b 32 1 1)
  let a238 := a237.times (Pack.aff b 32 1 1)
  let a239 := a238.times (Pack.aff b 8 1 1)
  let a240 := a239.times (Pack.aff b 8 1 1)
  let a241 := a240.times (Pack.aff b 2 1 1)
  let a242 := a241.times (Pack.aff b 1 1 1)
  let a243 := a227.plus a242
  let a244 := a27.times a243
  let a245 := a18.times a190
  let a246 := a245.times a17
  let a247 := a246.times a19
  let a248 := a247.times a22
  let a249 := a2.times (Pack.aff b 2 1 1)
  let a250 := a249.minus a179
  let a251 := a248.times a250
  let a252 := a81.times a190
  let a253 := a252.times a10
  let a254 := a253.times a19
  let a255 := a254.times a12
  let a256 := a251.times (Pack.aff b 4 1 1)
  let a257 := a255.times (Pack.const 100000)
  let a258 := a257.times (Pack.aff b 192 1 1)
  let a259 := a258.times (Pack.aff b 8 1 1)
  let a260 := a259.times (Pack.aff b 2 1 1)
  let a261 := a256.plus a260
  let a262 := a261.times (Pack.const 1000000000000000000000000000000000000000000000)
  let a263 := a262.times (Pack.aff b 192 1 1)
  let a264 := a263.times (Pack.aff b 192 1 1)
  let a265 := a264.times (Pack.aff b 192 1 1)
  let a266 := a265.times (Pack.aff b 32 1 1)
  let a267 := a266.times (Pack.aff b 32 1 1)
  let a268 := a267.times (Pack.aff b 32 1 1)
  let a269 := a268.times (Pack.aff b 8 1 1)
  let a270 := a269.times (Pack.aff b 8 1 1)
  let a271 := a270.times (Pack.aff b 1 1 1)
  let a272 := a244.minus a271
  let a273 := a4.times a272
  let a274 := a27.times a81
  let a275 := a274.times a49
  let a276 := a275.times a163
  let a277 := Pack.const rateU
  let a278 := a277.times a7
  let a279 := a46.minus a18
  let a280 := a278.times a279
  let a281 := a280.times a1
  let a282 := a56.plus a281
  let a283 := a19.times a116
  let a284 := a282.times (Pack.const 10000000000)
  let a285 := a284.times (Pack.aff b 192 1 1)
  let a286 := a285.times (Pack.aff b 32 1 1)
  let a287 := a286.times (Pack.aff b 8 1 1)
  let a288 := a287.plus a283
  let a289 := a276.times a288
  let a290 := a289.times (Pack.const 2000000000000000000000000)
  let a291 := a290.times (Pack.aff b 192 1 1)
  let a292 := a291.times (Pack.aff b 192 1 1)
  let a293 := a292.times (Pack.aff b 32 1 1)
  let a294 := a293.times (Pack.aff b 8 1 1)
  let a295 := a294.times (Pack.aff b 2 1 1)
  let a296 := a295.times (Pack.aff b 1 1 1)
  let a297 := a273.minus a296
  Pack.pass b 1152 a297

lemma single_ok (rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU : ℕ) : Proves 6 100000 (single rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU) (fun u => 0 ≤ (1+u 1)*(((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*(↑(flagL)*0.00001*((0.32*u 1+1.16*u 5)*u 1+0.017*u 5)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)-↑(flagI)*0.00001*(1.96*u 5-u 1*u 3-1.9*u 1*u 1)+u 0*(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(2*(1-(1+(1.07+1.07*u 1)*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)-(1+↑(rateR)*0.00001*u 5*(u 0*u 1))*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))-(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(1-0.4*u 1)-↑(rateY)*0.00001-↑(rateM)*0.00001*u 1)*u 4-(1-↑(ratioP)*0.00001)*(0.75001-0.5*u 4+↑(flagB)*0.00001*(0.24999-0.5*u 4)))+u 3*(1+2*(↑(rateY)*0.00001)+↑(rateM)*0.00001*u 1))-(u 0*(↑(ratioP)*0.00001)*(↑(ratioQ)*0.00001)*(u 0*u 1)*(↑(bandB)*0.00001-u 2)*(1-u 4)+u 3*(↑(ratioP)*0.00001)*(1+2*(↑(rateY)*0.00001))*(u 0*u 1)*(↑(bandB)*0.00001)))-((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*u 3*(↑(rateS)*0.00001)*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1+u 0*u 1*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![192,32,8,4,2,1]
  let b := 342
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p7 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p8 := p6.mul p7
  have p9 := p5.mul p8
  have p10 := p2.add p9 (by decide +kernel)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) bandB 1 (↑bandB) (by simp)
  have p12 := p11.mul p7
  have p13 := p10.mul p12
  have p14 := hr 2
  have p15 := p13.mul p14
  have p16 := Cert.atom (x:=t) (s:=s) (b:=b) ratioQ 1 (↑ratioQ) (by simp)
  have p17 := p16.mul p7
  have p18 := hr 0
  have p19 := p18.mul p1
  have p20 := p17.mul p19
  have p21 := p12.lift 2
  have p22 := p21.sub p14 (by decide +kernel)
  have p23 := p20.mul p22
  have p24 := p15.scale 100000
  have p25 := p24.lift 0
  have p26 := p25.lift 1
  have p27 := p26.add p23 (by decide +kernel)
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p29 := p28.mul p7
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p31 := p30.mul p1
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p33 := hr 5
  have p34 := p32.mul p33
  have p35 := p31.lift 5
  have p36 := p34.lift 1
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p37.mul p1
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p40 := p39.mul p33
  have p41 := p40.scale 2500
  have p42 := p41.lift 1
  have p43 := p42.lift 1
  have p44 := p38.add p43 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p2.lift 0
  have p47 := p18.sub p46 (by decide +kernel)
  have p48 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p49 := p48.mul p7
  have p50 := p4.scale 100000
  have p51 := p50.lift 0
  have p52 := p51.sub p19 (by decide +kernel)
  have p53 := p49.mul p52
  have p54 := p0.scale 1000000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.sub p53 (by decide +kernel)
  have p58 := p47.mul p57
  have p59 := p45.scale 4000
  have p60 := p59.lift 0
  have p61 := p60.lift 0
  have p62 := p58.lift 1
  have p63 := p62.lift 5
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p66 := p65.mul p18
  have p67 := p0.scale 10000000000
  have p68 := p67.lift 0
  have p69 := p68.sub p66 (by decide +kernel)
  have p70 := p9.mul p69
  have p71 := p70.scale 100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p64.sub p75 (by decide +kernel)
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p78 := p77.mul p7
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) 49 25 1.96 (by norm_num)
  have p80 := p79.mul p33
  have p81 := hr 3
  have p82 := p1.mul p81
  have p83 := p80.scale 4000
  have p84 := p83.lift 1
  have p85 := p84.lift 3
  have p86 := p82.lift 5
  have p87 := p85.sub p86 (by decide +kernel)
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p89 := p88.mul p1
  have p90 := p89.mul p1
  have p91 := p87.scale 10
  have p92 := p91.lift 1
  have p93 := p90.lift 3
  have p94 := p93.lift 5
  have p95 := p92.sub p94 (by decide +kernel)
  have p96 := p78.mul p95
  have p97 := p76.lift 3
  have p98 := p96.scale 10000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p97.sub p100 (by decide +kernel)
  have p102 := Cert.atom (x:=t) (s:=s) (b:=b) rateX 1 (↑rateX) (by simp)
  have p103 := p102.mul p7
  have p104 := Cert.atom (x:=t) (s:=s) (b:=b) shiftX 1 (↑shiftX) (by simp)
  have p105 := p104.mul p7
  have p106 := p52.lift 2
  have p107 := p14.scale 100000
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p106.sub p109 (by decide +kernel)
  have p111 := p105.mul p110
  have p112 := p103.scale 10000000000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.add p111 (by decide +kernel)
  have p117 := p49.mul p116
  have p118 := Cert.atom (x:=t) (s:=s) (b:=b) 107 100 1.07 (by norm_num)
  have p119 := p118.mul p1
  have p120 := p118.scale 100000
  have p121 := p120.lift 1
  have p122 := p121.add p119 (by decide +kernel)
  have p123 := p122.mul p33
  have p124 := p0.scale 1000000000000
  have p125 := p124.lift 1
  have p126 := p125.lift 5
  have p127 := p126.add p123 (by decide +kernel)
  have p128 := p127.mul p14
  have p129 := p0.scale 100000000000000000
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.lift 5
  have p133 := p132.sub p128 (by decide +kernel)
  have p134 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p135 := p134.mul p7
  have p136 := p135.mul p47
  have p137 := p136.mul p1
  have p138 := p133.lift 0
  have p139 := p137.scale 100
  have p140 := p139.lift 2
  have p141 := p140.lift 5
  have p142 := p138.sub p141 (by decide +kernel)
  have p143 := p5.mul p142
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p145 := p144.mul p7
  have p146 := p145.mul p33
  have p147 := p146.mul p19
  have p148 := p0.scale 100000000000000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 5
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p116
  have p154 := p143.scale 1000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 1
  have p157 := p156.sub p153 (by decide +kernel)
  have p158 := p117.mul p157
  have p159 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p160 := p159.mul p1
  have p161 := p0.scale 500000
  have p162 := p161.lift 1
  have p163 := p162.sub p160 (by decide +kernel)
  have p164 := p117.mul p163
  have p165 := p8.scale 500000000000000000000
  have p166 := p165.lift 0
  have p167 := p166.lift 1
  have p168 := p167.lift 1
  have p169 := p168.lift 2
  have p170 := p164.sub p169 (by decide +kernel)
  have p171 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p172 := p171.mul p7
  have p173 := p172.mul p1
  have p174 := p173.scale 5000000000000000
  have p175 := p174.lift 0
  have p176 := p175.lift 1
  have p177 := p176.lift 2
  have p178 := p170.sub p177 (by decide +kernel)
  have p179 := hr 4
  have p180 := p178.mul p179
  have p181 := p158.lift 4
  have p182 := p180.scale 2000000000000000000000000
  have p183 := p182.lift 0
  have p184 := p183.lift 0
  have p185 := p184.lift 1
  have p186 := p185.lift 2
  have p187 := p186.lift 5
  have p188 := p181.sub p187 (by decide +kernel)
  have p189 := Cert.atom (x:=t) (s:=s) (b:=b) ratioP 1 (↑ratioP) (by simp)
  have p190 := p189.mul p7
  have p191 := p2.sub p190 (by decide +kernel)
  have p192 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p193 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p194 := p193.mul p179
  have p195 := p192.scale 2
  have p196 := p195.lift 4
  have p197 := p196.sub p194 (by decide +kernel)
  have p198 := Cert.atom (x:=t) (s:=s) (b:=b) flagB 1 (↑flagB) (by simp)
  have p199 := p198.mul p7
  have p200 := p65.scale 2
  have p201 := p200.lift 4
  have p202 := p201.sub p194 (by decide +kernel)
  have p203 := p199.mul p202
  have p204 := p197.scale 100000
  have p205 := p204.add p203 (by decide +kernel)
  have p206 := p191.mul p205
  have p207 := p206.scale 5000000000000000000000000000000000000000
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p215.lift 5
  have p217 := p188.sub p216 (by decide +kernel)
  have p218 := p18.mul p217
  have p219 := p101.scale 10000000000000000000000000000000000000000
  have p220 := p219.lift 0
  have p221 := p220.lift 0
  have p222 := p221.lift 1
  have p223 := p222.lift 2
  have p224 := p223.lift 2
  have p225 := p224.lift 4
  have p226 := p218.lift 3
  have p227 := p225.add p226 (by decide +kernel)
  have p228 := p10.scale 100000
  have p229 := p228.lift 1
  have p230 := p229.add p173 (by decide +kernel)
  have p231 := p81.mul p230
  have p232 := p231.scale 1000000000000000000000000000000000000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 4
  have p242 := p241.lift 5
  have p243 := p227.add p242 (by decide +kernel)
  have p244 := p27.mul p243
  have p245 := p18.mul p190
  have p246 := p245.mul p17
  have p247 := p246.mul p19
  have p248 := p247.mul p22
  have p249 := p2.lift 4
  have p250 := p249.sub p179 (by decide +kernel)
  have p251 := p248.mul p250
  have p252 := p81.mul p190
  have p253 := p252.mul p10
  have p254 := p253.mul p19
  have p255 := p254.mul p12
  have p256 := p251.lift 3
  have p257 := p255.scale 100000
  have p258 := p257.lift 0
  have p259 := p258.lift 2
  have p260 := p259.lift 4
  have p261 := p256.add p260 (by decide +kernel)
  have p262 := p261.scale 1000000000000000000000000000000000000000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 0
  have p265 := p264.lift 0
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.lift 2
  have p271 := p270.lift 5
  have p272 := p244.sub p271 (by decide +kernel)
  have p273 := p4.mul p272
  have p274 := p27.mul p81
  have p275 := p274.mul p49
  have p276 := p275.mul p163
  have p277 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p278 := p277.mul p7
  have p279 := p46.sub p18 (by decide +kernel)
  have p280 := p278.mul p279
  have p281 := p280.mul p1
  have p282 := p56.add p281 (by decide +kernel)
  have p283 := p19.mul p116
  have p284 := p282.scale 10000000000
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p287.add p283 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 2000000000000000000000000
  have p291 := p290.lift 0
  have p292 := p291.lift 0
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 5
  have p297 := p273.sub p296 (by decide +kernel)
  refine p297.yes (m:=1152) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=192) rfl ?_
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sweep (rateS flagL rateY rateM flagH rateR rateU : ℕ) (B : Block 6) : Bool :=
  let b := 322
  let a0 := Pack.const 1
  let a1 := Pack.aff b 16 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 16 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const rateS
  let a6 := Pack.const 1
  let a7 := a5.times a6
  let a8 := Pack.aff b 4 (B 2).1 (B 2).2
  let a9 := Pack.aff b 128 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a2.times (Pack.aff b 4 1 1)
  let a12 := a11.minus a8
  let a13 := a10.times a12
  let a14 := a8.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 128 1 1)
  let a16 := a15.times (Pack.aff b 16 1 1)
  let a17 := a16.plus a13
  let a18 := a7.times a17
  let a19 := Pack.const 2
  let a20 := a19.times a1
  let a21 := a0.times (Pack.const 500000)
  let a22 := a21.times (Pack.aff b 16 1 1)
  let a23 := a22.minus a20
  let a24 := a23.times a23
  let a25 := a18.times a24
  let a26 := Pack.const flagL
  let a27 := a26.times a6
  let a28 := Pack.const 8
  let a29 := a28.times a1
  let a30 := Pack.const 29
  let a31 := Pack.aff b 1 (B 5).1 (B 5).2
  let a32 := a30.times a31
  let a33 := a29.times (Pack.aff b 1 1 1)
  let a34 := a32.times (Pack.aff b 16 1 1)
  let a35 := a33.plus a34
  let a36 := a35.times a1
  let a37 := Pack.const 17
  let a38 := a37.times a31
  let a39 := a38.times (Pack.const 2500)
  let a40 := a39.times (Pack.aff b 16 1 1)
  let a41 := a40.times (Pack.aff b 16 1 1)
  let a42 := a36.plus a41
  let a43 := a27.times a42
  let a44 := a2.times (Pack.aff b 128 1 1)
  let a45 := a9.minus a44
  let a46 := a4.times (Pack.const 100000)
  let a47 := a46.times (Pack.aff b 128 1 1)
  let a48 := a47.minus a10
  let a49 := a7.times a48
  let a50 := a0.times (Pack.const 1000000000000000)
  let a51 := a50.times (Pack.aff b 128 1 1)
  let a52 := a51.times (Pack.aff b 16 1 1)
  let a53 := a52.minus a49
  let a54 := a45.times a53
  let a55 := a43.times (Pack.const 4000)
  let a56 := a55.times (Pack.aff b 128 1 1)
  let a57 := a56.times (Pack.aff b 128 1 1)
  let a58 := a54.times (Pack.aff b 16 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a57.plus a59
  let a61 := Pack.const 2
  let a62 := Pack.const rateY
  let a63 := a62.times a6
  let a64 := a61.times a63
  let a65 := Pack.const 24999
  let a66 := a65.times a9
  let a67 := a0.times (Pack.const 10000000000)
  let a68 := a67.times (Pack.aff b 128 1 1)
  let a69 := a68.minus a66
  let a70 := a64.times a69
  let a71 := a70.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 128 1 1)
  let a73 := a72.times (Pack.aff b 16 1 1)
  let a74 := a73.times (Pack.aff b 16 1 1)
  let a75 := a74.times (Pack.aff b 1 1 1)
  let a76 := a60.minus a75
  let a77 := Pack.aff b 2 (B 3).1 (B 3).2
  let a78 := Pack.const rateM
  let a79 := a78.times a6
  let a80 := a79.times a1
  let a81 := a67.times (Pack.aff b 16 1 1)
  let a82 := a81.plus a80
  let a83 := a77.times a82
  let a84 := a76.times (Pack.aff b 2 1 1)
  let a85 := a83.times (Pack.const 100000)
  let a86 := a85.times (Pack.aff b 128 1 1)
  let a87 := a86.times (Pack.aff b 128 1 1)
  let a88 := a87.times (Pack.aff b 16 1 1)
  let a89 := a88.times (Pack.aff b 1 1 1)
  let a90 := a84.plus a89
  let a91 := a17.times a90
  let a92 := a9.times a13
  let a93 := a92.times (Pack.const 1000000000000000)
  let a94 := a93.times (Pack.aff b 128 1 1)
  let a95 := a94.times (Pack.aff b 16 1 1)
  let a96 := a95.times (Pack.aff b 16 1 1)
  let a97 := a96.times (Pack.aff b 2 1 1)
  let a98 := a97.times (Pack.aff b 1 1 1)
  let a99 := a91.minus a98
  let a100 := a77.times a10
  let a101 := a100.times (Pack.const 100000000000000000000)
  let a102 := a101.times (Pack.aff b 128 1 1)
  let a103 := a102.times (Pack.aff b 128 1 1)
  let a104 := a103.times (Pack.aff b 16 1 1)
  let a105 := a104.times (Pack.aff b 16 1 1)
  let a106 := a105.times (Pack.aff b 4 1 1)
  let a107 := a106.times (Pack.aff b 1 1 1)
  let a108 := a99.minus a107
  let a109 := a25.times a108
  let a110 := a80.times a17
  let a111 := a13.times (Pack.const 10000000000)
  let a112 := a111.times (Pack.aff b 16 1 1)
  let a113 := a112.plus a110
  let a114 := a9.times a113
  let a115 := Pack.const 107
  let a116 := a115.times a1
  let a117 := a115.times (Pack.const 100000)
  let a118 := a117.times (Pack.aff b 16 1 1)
  let a119 := a118.plus a116
  let a120 := a119.times a31
  let a121 := a0.times (Pack.const 1000000000000)
  let a122 := a121.times (Pack.aff b 16 1 1)
  let a123 := a122.times (Pack.aff b 1 1 1)
  let a124 := a123.plus a120
  let a125 := a124.times a8
  let a126 := a0.times (Pack.const 100000000000000000)
  let a127 := a126.times (Pack.aff b 16 1 1)
  let a128 := a127.times (Pack.aff b 4 1 1)
  let a129 := a128.times (Pack.aff b 1 1 1)
  let a130 := a129.minus a125
  let a131 := Pack.const flagH
  let a132 := a131.times a6
  let a133 := a132.times a45
  let a134 := a133.times a1
  let a135 := a130.times (Pack.aff b 128 1 1)
  let a136 := a134.times (Pack.const 100)
  let a137 := a136.times (Pack.aff b 4 1 1)
  let a138 := a137.times (Pack.aff b 1 1 1)
  let a139 := a135.minus a138
  let a140 := a61.times a139
  let a141 := a18.times a23
  let a142 := a140.times a141
  let a143 := Pack.const rateR
  let a144 := a143.times a6
  let a145 := a144.times a31
  let a146 := a145.times a10
  let a147 := a0.times (Pack.const 100000000000000000000)
  let a148 := a147.times (Pack.aff b 128 1 1)
  let a149 := a148.times (Pack.aff b 16 1 1)
  let a150 := a149.times (Pack.aff b 1 1 1)
  let a151 := a150.plus a146
  let a152 := a151.times a113
  let a153 := a142.times (Pack.const 200)
  let a154 := a152.times (Pack.aff b 4 1 1)
  let a155 := a153.minus a154
  let a156 := a114.times a155
  let a157 := a109.times (Pack.const 400000000)
  let a158 := a157.times (Pack.aff b 4 1 1)
  let a159 := a156.times (Pack.aff b 16 1 1)
  let a160 := a159.times (Pack.aff b 2 1 1)
  let a161 := a158.plus a160
  let a162 := a4.times a161
  let a163 := a77.times a7
  let a164 := a163.times a17
  let a165 := a164.times a24
  let a166 := Pack.const rateU
  let a167 := a166.times a6
  let a168 := a44.minus a9
  let a169 := a167.times a168
  let a170 := a169.times a1
  let a171 := a52.plus a170
  let a172 := a141.times a171
  let a173 := a10.times a113
  let a174 := a173.times (Pack.const 500000)
  let a175 := a172.plus a174
  let a176 := a165.times a175
  let a177 := a176.times (Pack.const 800)
  let a178 := a177.times (Pack.aff b 128 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.times (Pack.aff b 4 1 1)
  let a181 := a180.times (Pack.aff b 1 1 1)
  let a182 := a162.minus a181
  Pack.pass b 640 a182

lemma sweep_ok (rateS flagL rateY rateM flagH rateR rateU : ℕ) : Proves 6 100000 (sweep rateS flagL rateY rateM flagH rateR rateU) (fun u => 0 ≤ (1+u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1)*(1-0.4*u 1))*((u 2+u 0*u 1*(1-u 2))*(↑(flagL)*0.00001*((0.32*u 1+1.16*u 5)*u 1+0.017*u 5)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)+u 3*(1+↑(rateM)*0.00001*u 1))-u 0*(u 0*u 1*(1-u 2))-u 3*(u 0*u 1))+u 0*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))*(2*(1-(1+(1.07+1.07*u 1)*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1))-(1+↑(rateR)*0.00001*u 5*(u 0*u 1))*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))))-u 3*(↑(rateS)*0.00001)*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1)*(1-0.4*u 1))*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1)+u 0*u 1*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![128,16,4,2,2,1]
  let b := 322
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p7 := p5.mul p6
  have p8 := hr 2
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p2.lift 2
  have p12 := p11.sub p8 (by decide +kernel)
  have p13 := p10.mul p12
  have p14 := p8.scale 10000000000
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p13 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p0.scale 500000
  have p22 := p21.lift 1
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p23.mul p23
  have p25 := p18.mul p24
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p27 := p26.mul p6
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p29 := p28.mul p1
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p31 := hr 5
  have p32 := p30.mul p31
  have p33 := p29.lift 5
  have p34 := p32.lift 1
  have p35 := p33.add p34 (by decide +kernel)
  have p36 := p35.mul p1
  have p37 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p38 := p37.mul p31
  have p39 := p38.scale 2500
  have p40 := p39.lift 1
  have p41 := p40.lift 1
  have p42 := p36.add p41 (by decide +kernel)
  have p43 := p27.mul p42
  have p44 := p2.lift 0
  have p45 := p9.sub p44 (by decide +kernel)
  have p46 := p4.scale 100000
  have p47 := p46.lift 0
  have p48 := p47.sub p10 (by decide +kernel)
  have p49 := p7.mul p48
  have p50 := p0.scale 1000000000000000
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p45.mul p53
  have p55 := p43.scale 4000
  have p56 := p55.lift 0
  have p57 := p56.lift 0
  have p58 := p54.lift 1
  have p59 := p58.lift 5
  have p60 := p57.add p59 (by decide +kernel)
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p62 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p63 := p62.mul p6
  have p64 := p61.mul p63
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p66 := p65.mul p9
  have p67 := p0.scale 10000000000
  have p68 := p67.lift 0
  have p69 := p68.sub p66 (by decide +kernel)
  have p70 := p64.mul p69
  have p71 := p70.scale 100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p60.sub p75 (by decide +kernel)
  have p77 := hr 3
  have p78 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p79 := p78.mul p6
  have p80 := p79.mul p1
  have p81 := p67.lift 1
  have p82 := p81.add p80 (by decide +kernel)
  have p83 := p77.mul p82
  have p84 := p76.lift 3
  have p85 := p83.scale 100000
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 5
  have p90 := p84.add p89 (by decide +kernel)
  have p91 := p17.mul p90
  have p92 := p9.mul p13
  have p93 := p92.scale 1000000000000000
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 1
  have p97 := p96.lift 3
  have p98 := p97.lift 5
  have p99 := p91.sub p98 (by decide +kernel)
  have p100 := p77.mul p10
  have p101 := p100.scale 100000000000000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 1
  have p105 := p104.lift 1
  have p106 := p105.lift 2
  have p107 := p106.lift 5
  have p108 := p99.sub p107 (by decide +kernel)
  have p109 := p25.mul p108
  have p110 := p80.mul p17
  have p111 := p13.scale 10000000000
  have p112 := p111.lift 1
  have p113 := p112.add p110 (by decide +kernel)
  have p114 := p9.mul p113
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 107 100 1.07 (by norm_num)
  have p116 := p115.mul p1
  have p117 := p115.scale 100000
  have p118 := p117.lift 1
  have p119 := p118.add p116 (by decide +kernel)
  have p120 := p119.mul p31
  have p121 := p0.scale 1000000000000
  have p122 := p121.lift 1
  have p123 := p122.lift 5
  have p124 := p123.add p120 (by decide +kernel)
  have p125 := p124.mul p8
  have p126 := p0.scale 100000000000000000
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 5
  have p130 := p129.sub p125 (by decide +kernel)
  have p131 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p132 := p131.mul p6
  have p133 := p132.mul p45
  have p134 := p133.mul p1
  have p135 := p130.lift 0
  have p136 := p134.scale 100
  have p137 := p136.lift 2
  have p138 := p137.lift 5
  have p139 := p135.sub p138 (by decide +kernel)
  have p140 := p61.mul p139
  have p141 := p18.mul p23
  have p142 := p140.mul p141
  have p143 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p144 := p143.mul p6
  have p145 := p144.mul p31
  have p146 := p145.mul p10
  have p147 := p0.scale 100000000000000000000
  have p148 := p147.lift 0
  have p149 := p148.lift 1
  have p150 := p149.lift 5
  have p151 := p150.add p146 (by decide +kernel)
  have p152 := p151.mul p113
  have p153 := p142.scale 200
  have p154 := p152.lift 2
  have p155 := p153.sub p154 (by decide +kernel)
  have p156 := p114.mul p155
  have p157 := p109.scale 400000000
  have p158 := p157.lift 2
  have p159 := p156.lift 1
  have p160 := p159.lift 3
  have p161 := p158.add p160 (by decide +kernel)
  have p162 := p4.mul p161
  have p163 := p77.mul p7
  have p164 := p163.mul p17
  have p165 := p164.mul p24
  have p166 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p167 := p166.mul p6
  have p168 := p44.sub p9 (by decide +kernel)
  have p169 := p167.mul p168
  have p170 := p169.mul p1
  have p171 := p52.add p170 (by decide +kernel)
  have p172 := p141.mul p171
  have p173 := p10.mul p113
  have p174 := p173.scale 500000
  have p175 := p172.add p174 (by decide +kernel)
  have p176 := p165.mul p175
  have p177 := p176.scale 800
  have p178 := p177.lift 0
  have p179 := p178.lift 1
  have p180 := p179.lift 2
  have p181 := p180.lift 5
  have p182 := p162.sub p181 (by decide +kernel)
  refine p182.yes (m:=640) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=128) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Rule where
  S : ℕ
  M : ℕ
  Y : ℕ
  B : ℕ
  R : ℕ
  H : ℕ
  U : ℕ
  L : ℕ

structure Move where
  P : ℕ
  Q : ℕ
  X : ℕ
  O : ℕ
  I : ℕ
  F : ℕ

def Rule.static (r : Rule) (g : Move) (B : Block 6) :=
  single r.Y r.B g.Q r.L r.S g.I g.X g.F r.H r.R r.M g.P g.O r.U B
def Rule.dynamic (r : Rule) (B : Block 6) :=
  sweep r.S r.L r.Y r.M r.H r.R r.U B

def Move.ok (g : Move) (r : Rule) (B : Block 6) : Bool :=
  decide (0 < g.Q ∧ g.P ≤ g.Q ∧ g.Q ≤ 100000 ∧ g.O ≤ 100000 ∧
    g.X + g.F ≤ 100000 ∧ (g.F = 0 ∨ 100000 ≤ (B 0).1))

def Rule.check (r : Rule) (pick : ℕ → Move) (B : Block 6) (i : ℕ) : Bool :=
  match i with
  | 0 => decide (1960000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 19 * (B 1).1 * (B 1).1)
  | 1 => decide (10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1)
  | 2 => decide (r.Y = 0 ∧ r.B = 100000 ∧ 14000 ≤ (B 2).1 ∧
          82000 ≤ r.S ∧ r.M ≤ 46000) && r.dynamic B
  | j+3 => (pick j).ok r B && r.static (pick j) B

noncomputable section

def cv (x : ℕ) : ℝ := x*0.00001
theorem cv_n (x : ℕ) : 0 ≤ cv x := by unfold cv; positivity
theorem cv_one : cv 100000 = 1 := by norm_num [cv]
theorem cv_mono {u v : ℕ} (h : u ≤ v) : cv u ≤ cv v :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

def amount (s m Y L a z d : ℝ) :=
  L*((0.32*z+1.16*d)*z+0.017*d)+
    (a-1)*(1-s*(1+z-a*z))-2*Y*(1-0.24999*a)

def value (h a z t d : ℝ) := 1-(1+(1.07+1.07*z)*d)*t-h*(a-1)*z

def bar (o u : ℝ) := 0.75001-0.5*u+o*(0.24999-0.5*u)

def den (Y b a z t q : ℝ) := (1+2*Y)*b*t+q*(a*z)*(b-t)

def ticket (s m Y b R h U L a z t e u d p q x o i : ℝ) :=
  let D := den Y b a z t q
  (1+z)*(D*(amount s m Y L a z d-i*(1.96*d-z*e-1.9*z*z)+a*(s*x*(2*value h a z t d-(1+R*d*(a*z))*x)-
    (s*x*(1-0.4*z)-Y-m*z)*u-(1-p)*bar o u)+e*(1+2*Y+m*z))-
     (a*p*q*(a*z)*(b-t)*(1-u)+e*p*(1+2*Y)*(a*z)*b))-
    D*e*s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)

def pace (s m Y R h U L a z t e d : ℝ) :=
  let w := a*z*(1-t)
  let D := t+w
  let X := w+m*z*D
  (1+z)*(s*D*((1-0.4*z)*(1-0.4*z))*(D*(amount s m Y L a z d+e*(1+m*z))-a*w-e*(a*z))+
     a*X*(2*value h a z t d*(s*D*(1-0.4*z))-(1+R*d*(a*z))*X))-e*s*D*((1-0.4*z)*(1-0.4*z))*(s*D*(1-0.4*z)*(1+U*(1-a)*z)+a*z*X)

theorem Rule.static_ok (r : Rule) (g : Move) :
    Proves 6 100000 (r.static g)
    (fun u => 0 ≤ ticket (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (cv g.P)
      (cv g.Q) (cv g.X+cv g.F*(1+u 1-u 0*u 1-u 2)) (cv g.O) (cv g.I)) :=
  single_ok r.Y r.B g.Q r.L r.S g.I g.X g.F r.H r.R r.M g.P g.O r.U

theorem Rule.dynamic_ok (r : Rule) :
    Proves 6 100000 r.dynamic
    (fun u => 0 ≤ pace (cv r.S) (cv r.M) (cv r.Y) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 5)) :=
  sweep_ok r.S r.L r.Y r.M r.H r.R r.U
end



def budRule : Rule := ⟨100000,42900,0,100000,107000,0,100000,100000⟩
def budBox : Block 6 := ![⟨0,100000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def budMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨12000,12000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨12000,12000,75000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨20000,20000,63500,0,43156,0⟩,
    ⟨12000,12000,63500,0,0,0⟩,
    ⟨30000,30000,75000,0,0,0⟩,
    ⟨40000,40000,63500,0,0,0⟩,
    ⟨30000,30000,62500,0,0,0⟩,
    ⟨40000,40000,62500,0,60544,0⟩,
    ⟨30000,30000,62500,0,26261,0⟩,
    ⟨40000,40000,62500,0,60826,0⟩,
    ⟨40000,40000,63500,0,68747,0⟩,
    ⟨30000,30000,62500,0,43509,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨30000,30000,63500,0,64663,0⟩,
    ⟨40000,40000,62500,0,67742,0⟩,
    ⟨20000,20000,70000,100000,0,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨20000,20000,63500,100000,43196,0⟩,
    ⟨12000,12000,63500,100000,0,0⟩,
    ⟨30000,30000,70000,100000,0,0⟩,
    ⟨40000,40000,63500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,0,0⟩,
    ⟨40000,40000,60000,100000,60547,0⟩,
    ⟨30000,30000,62500,100000,26258,0⟩,
    ⟨40000,40000,62500,100000,60823,0⟩,
    ⟨40000,40000,63500,100000,68732,0⟩,
    ⟨30000,30000,62500,100000,43504,0⟩,
    ⟨64000,64000,50000,100000,0,0⟩,
    ⟨30000,30000,63500,100000,64649,0⟩,
    ⟨40000,40000,62500,100000,67730,0⟩,
    ⟨64000,64000,70000,0,0,0⟩,
    ⟨50000,50000,55000,0,0,0⟩,
    ⟨50000,50000,60000,0,0,0⟩,
    ⟨40000,40000,55000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨64000,64000,60000,0,66441,0⟩,
    ⟨50000,50000,60000,0,42280,0⟩,
    ⟨64000,64000,60000,0,47596,0⟩,
    ⟨50000,50000,55000,0,59204,0⟩,
    ⟨64000,64000,60000,100000,76021,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨80000,80000,50000,0,64547,0⟩,
    ⟨80000,80000,50000,0,72058,0⟩,
    ⟨64000,64000,40000,100000,0,0⟩,
    ⟨50000,50000,55000,100000,0,0⟩,
    ⟨40000,40000,55000,100000,0,0⟩,
    ⟨50000,50000,50000,100000,46927,0⟩,
    ⟨50000,50000,50000,100000,49578,0⟩,
    ⟨50000,50000,50000,100000,50976,0⟩,
    ⟨50000,50000,50000,100000,62839,0⟩,
    ⟨64000,64000,50000,100000,56913,0⟩,
    ⟨80000,80000,40000,100000,0,0⟩,
    ⟨50000,50000,55000,100000,76416,0⟩,
    ⟨80000,80000,40000,100000,70832,0⟩,
    ⟨50000,50000,40000,100000,0,0⟩,
    ⟨64000,64000,50000,100000,78265,0⟩,
    ⟨100000,100000,40000,0,69574,0⟩,
    ⟨100000,100000,30000,0,38711,0⟩,
    ⟨100000,100000,30000,0,49762,0⟩,
    ⟨80000,80000,30000,100000,0,0⟩,
    ⟨80000,80000,30000,100000,25700,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,20000,0,42840,0⟩,
    ⟨80000,80000,20000,100000,0,0⟩,
    ⟨80000,80000,30000,100000,67202,0⟩,
    ⟨100000,100000,20000,0,69476,0⟩,
    ⟨100000,100000,10000,0,75205,0⟩,
    ⟨100000,100000,0,0,0,0⟩,
    ⟨100000,100000,10000,0,73233,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def budTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 4 50000
            (.fork 2 3125
              (.leaf 3)
              (.fork 1 7500 (.fork 1 3750 (.fork 1 1875 (.leaf 4) (.leaf 5)) (.leaf 5)) (.leaf 5)))
            (.fork 2 3125
              (.leaf 6)
              (.fork 1 7500 (.fork 1 3750 (.fork 1 1875 (.leaf 7) (.leaf 8)) (.leaf 8)) (.leaf 8))))
          (.fork 4 50000
            (.fork 2 9375
              (.fork 1 7500 (.fork 1 3750 (.leaf 9) (.fork 2 7812 (.leaf 10) (.leaf 11))) (.leaf 12))
              (.fork 0 50000
                (.leaf 13)
                (.fork 0 75000
                  (.fork 3 50000
                    (.leaf 14)
                    (.fork 3 75000 (.leaf 15) (.fork 3 87500 (.leaf 16) (.fork 1 7500 (.leaf 17) (.leaf 0)))))
                  (.fork 3 50000
                    (.leaf 15)
                    (.fork 3 75000
                      (.fork 3 62500 (.leaf 18) (.fork 1 7500 (.leaf 19) (.leaf 0)))
                      (.fork 3 87500
                        (.fork 1 7500
                          (.fork 0 87500
                            (.leaf 20)
                            (.fork 3 81250 (.fork 1 3750 (.leaf 21) (.fork 2 10937 (.leaf 22) (.leaf 23))) (.leaf 1)))
                          (.leaf 0))
                        (.leaf 1)))))))
            (.fork 2 9375
              (.fork 1 7500 (.fork 1 3750 (.leaf 24) (.fork 2 7812 (.leaf 25) (.leaf 26))) (.leaf 27))
              (.fork 0 50000
                (.leaf 28)
                (.fork 0 75000
                  (.fork 3 50000
                    (.leaf 29)
                    (.fork 3 75000 (.leaf 30) (.fork 3 87500 (.leaf 31) (.fork 1 7500 (.leaf 32) (.leaf 0)))))
                  (.fork 3 50000
                    (.leaf 30)
                    (.fork 3 75000
                      (.fork 3 62500 (.leaf 33) (.fork 1 7500 (.leaf 34) (.leaf 0)))
                      (.fork 3 87500
                        (.fork 1 7500
                          (.fork 0 87500
                            (.leaf 35)
                            (.fork 3 81250 (.fork 1 3750 (.leaf 36) (.fork 2 10937 (.leaf 37) (.leaf 38))) (.leaf 1)))
                          (.leaf 0))
                        (.leaf 1)))))))))
        (.fork 4 50000
          (.fork 0 50000
            (.fork 1 7500 (.leaf 39) (.leaf 40))
            (.fork 2 18750
              (.fork 0 75000
                (.fork 3 50000
                  (.leaf 41)
                  (.fork 3 75000
                    (.fork 3 62500 (.leaf 42) (.fork 1 7500 (.leaf 43) (.leaf 0)))
                    (.fork 3 87500 (.leaf 44) (.fork 1 7500 (.leaf 45) (.leaf 0)))))
                (.fork 3 50000
                  (.leaf 46)
                  (.fork 3 75000
                    (.fork 3 62500 (.leaf 47) (.fork 1 7500 (.leaf 43) (.leaf 0)))
                    (.fork 3 87500 (.fork 1 7500 (.leaf 48) (.leaf 0)) (.leaf 1)))))
              (.fork 3 50000
                (.leaf 49)
                (.fork 3 75000 (.leaf 50) (.fork 3 87500 (.leaf 51) (.fork 1 7500 (.leaf 49) (.leaf 0)))))))
          (.fork 0 50000
            (.fork 1 7500 (.leaf 52) (.leaf 53))
            (.fork 2 18750
              (.fork 0 75000
                (.fork 3 50000
                  (.leaf 53)
                  (.fork 3 75000 (.leaf 54) (.fork 3 87500 (.leaf 55) (.fork 1 7500 (.leaf 56) (.leaf 0)))))
                (.fork 3 50000
                  (.leaf 57)
                  (.fork 3 75000
                    (.fork 3 62500 (.leaf 58) (.fork 1 7500 (.leaf 59) (.leaf 0)))
                    (.fork 3 87500 (.fork 1 7500 (.fork 1 3750 (.leaf 60) (.leaf 61)) (.leaf 0)) (.leaf 1)))))
              (.fork 1 7500 (.fork 4 75000 (.leaf 62) (.leaf 63)) (.leaf 64))))))
      (.fork 0 50000
        (.leaf 2)
        (.fork 3 50000
          (.leaf 2)
          (.fork 4 50000
            (.fork 2 37500 (.leaf 65) (.leaf 66))
            (.fork 2 37500
              (.fork 1 7500
                (.fork 4 75000
                  (.leaf 67)
                  (.fork 2 31250
                    (.fork 0 75000 (.leaf 68) (.leaf 69))
                    (.fork 4 87500 (.fork 0 75000 (.leaf 70) (.leaf 71)) (.leaf 72))))
                (.fork 2 31250 (.fork 3 75000 (.leaf 73) (.leaf 0)) (.leaf 74)))
              (.fork 1 7500
                (.fork 0 75000
                  (.leaf 2)
                  (.fork 1 3750
                    (.leaf 2)
                    (.fork 1 5625
                      (.fork 3 75000 (.leaf 2) (.fork 3 87500 (.leaf 2) (.leaf 1)))
                      (.fork 3 75000 (.leaf 2) (.leaf 75)))))
                (.leaf 75)))))))
    (.fork 2 75000
      (.fork 0 50000
        (.leaf 76)
        (.fork 1 7500 (.leaf 2) (.fork 3 50000 (.leaf 2) (.fork 2 62500 (.leaf 77) (.leaf 2)))))
      (.fork 3 50000
        (.fork 2 87500
          (.leaf 2)
          (.fork 3 25000 (.fork 0 50000 (.leaf 76) (.fork 2 93750 (.leaf 2) (.leaf 2))) (.leaf 76)))
        (.leaf 2))))
theorem budRun : budTree.run (budRule.check budMove) budBox = true := by
  decide +kernel


def seedRule : Rule := ⟨94000,42900,0,100000,107000,100000,74000,100000⟩
def seedBox : Block 6 := ![⟨100000,105600⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def seedMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨12000,12000,70000,0,21938,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨20000,20000,70000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,21942,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨0,100000,55000,100000,0,0⟩,
    ⟨40000,40000,63500,0,0,0⟩,
    ⟨30000,30000,66500,0,0,0⟩,
    ⟨30000,30000,62500,0,0,0⟩,
    ⟨30000,30000,62500,0,60959,0⟩,
    ⟨20000,20000,65000,0,47121,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨30000,30000,62500,0,63671,0⟩,
    ⟨40000,40000,63500,100000,0,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,60954,0⟩,
    ⟨20000,20000,65000,100000,47126,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨30000,30000,62500,100000,63669,0⟩,
    ⟨64000,64000,60000,0,53823,0⟩,
    ⟨50000,50000,60000,0,67045,0⟩,
    ⟨50000,50000,60000,0,0,0⟩,
    ⟨64000,64000,50000,0,65669,0⟩,
    ⟨64000,64000,50000,100000,59638,0⟩,
    ⟨50000,50000,55000,100000,67225,0⟩,
    ⟨50000,50000,60000,100000,0,0⟩,
    ⟨64000,64000,40000,100000,68782,0⟩,
    ⟨100000,100000,50000,0,63997,0⟩,
    ⟨100000,100000,30000,0,59895,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def seedTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 4 50000
            (.fork 2 3125
              (.fork 2 1562 (.leaf 3) (.fork 3 50000 (.leaf 4) (.leaf 5)))
              (.fork 3 50000
                (.fork 3 25000 (.leaf 6) (.leaf 7))
                (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 8) (.leaf 9)) (.leaf 4)) (.leaf 4))))
            (.fork 4 75000
              (.fork 2 3125
                (.fork 2 1562 (.leaf 10) (.fork 3 50000 (.leaf 11) (.leaf 12)))
                (.fork 3 50000
                  (.fork 3 25000 (.leaf 13) (.leaf 14))
                  (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 15) (.leaf 16)) (.leaf 11)) (.leaf 11))))
              (.leaf 17)))
          (.fork 4 50000
            (.fork 3 50000
              (.fork 3 25000 (.leaf 18) (.fork 3 37500 (.leaf 19) (.fork 1 7500 (.leaf 20) (.leaf 21))))
              (.fork 2 9375 (.fork 3 75000 (.leaf 22) (.leaf 23)) (.leaf 24)))
            (.fork 3 50000
              (.fork 3 25000 (.leaf 25) (.fork 3 37500 (.leaf 26) (.fork 1 7500 (.leaf 27) (.leaf 28))))
              (.fork 2 9375 (.fork 3 75000 (.leaf 29) (.leaf 30)) (.leaf 31)))))
        (.fork 4 50000
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 32)
              (.fork 3 75000 (.leaf 33) (.fork 3 87500 (.fork 1 7500 (.leaf 34) (.leaf 0)) (.leaf 1))))
            (.leaf 35))
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 36)
              (.fork 3 75000 (.leaf 37) (.fork 3 87500 (.fork 1 7500 (.leaf 38) (.leaf 0)) (.leaf 1))))
            (.fork 3 50000 (.leaf 2) (.leaf 39)))))
      (.fork 1 7500 (.leaf 2) (.fork 2 37500 (.fork 4 50000 (.leaf 40) (.leaf 41)) (.leaf 2))))
    (.fork 2 75000
      (.leaf 2)
      (.fork 3 50000
        (.fork 2 87500
          (.fork 3 25000
            (.fork 2 81250
              (.leaf 2)
              (.fork 3 12500
                (.fork 1 7500
                  (.leaf 2)
                  (.fork 2 84375
                    (.leaf 2)
                    (.fork 3 6250
                      (.fork 1 11250
                        (.leaf 2)
                        (.fork 2 85937
                          (.leaf 2)
                          (.fork 3 3125
                            (.fork 1 13125
                              (.leaf 2)
                              (.fork 2 86718
                                (.fork 3 1562
                                  (.fork 1 14062
                                    (.leaf 2)
                                    (.fork 2 86327 (.fork 0 102800 (.leaf 2) (.leaf 2)) (.fork 0 102800 (.leaf 2) (.leaf 2))))
                                  (.leaf 2))
                                (.fork 3 1562
                                  (.fork 1 14062
                                    (.leaf 2)
                                    (.fork 2 87109 (.fork 0 102800 (.leaf 2) (.leaf 2)) (.fork 0 102800 (.leaf 2) (.leaf 2))))
                                  (.leaf 2))))
                            (.leaf 2))))
                      (.leaf 2))))
                (.leaf 2)))
            (.leaf 2))
          (.fork 3 25000 (.fork 2 93750 (.leaf 2) (.leaf 2)) (.leaf 42)))
        (.leaf 2))))
theorem seedRun : seedTree.run (seedRule.check seedMove) seedBox = true := by
  decide +kernel


def stemRule : Rule := ⟨90000,42900,0,100000,107000,100000,74000,100000⟩
def stemBox : Block 6 := ![⟨105600,118000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def stemMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,75000,0,0,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨5000,5000,70000,0,23897,0⟩,
    ⟨20000,20000,66500,0,0,0⟩,
    ⟨12000,12000,66500,0,41447,0⟩,
    ⟨5000,5000,66500,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,75000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,23901,0⟩,
    ⟨30000,30000,70000,100000,0,0⟩,
    ⟨12000,12000,66500,100000,41467,0⟩,
    ⟨5000,5000,66500,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨30000,30000,65000,0,0,0⟩,
    ⟨30000,30000,65000,0,62321,0⟩,
    ⟨30000,30000,66500,0,0,0⟩,
    ⟨20000,20000,63500,0,36758,0⟩,
    ⟨20000,20000,63500,0,55136,0⟩,
    ⟨40000,40000,62500,0,67658,0⟩,
    ⟨20000,20000,65000,0,66756,0⟩,
    ⟨30000,30000,62500,0,68540,0⟩,
    ⟨30000,30000,63500,100000,0,0⟩,
    ⟨30000,30000,65000,100000,62313,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨20000,20000,63500,100000,36791,0⟩,
    ⟨20000,20000,63500,100000,55129,0⟩,
    ⟨40000,40000,60000,100000,67491,0⟩,
    ⟨20000,20000,65000,100000,66753,0⟩,
    ⟨30000,30000,62500,100000,68537,0⟩,
    ⟨64000,64000,62500,0,68190,0⟩,
    ⟨50000,50000,60000,0,70125,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨80000,80000,55000,0,78360,0⟩,
    ⟨64000,64000,50000,100000,70505,0⟩,
    ⟨50000,50000,55000,100000,69746,0⟩,
    ⟨80000,80000,55000,100000,0,0⟩,
    ⟨80000,80000,40000,100000,78099,0⟩,
    ⟨100000,100000,30000,0,77928,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def stemTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 4 50000
              (.fork 2 3125
                (.fork 2 1562
                  (.fork 1 7500
                    (.fork 3 25000 (.fork 2 781 (.leaf 3) (.fork 1 3750 (.leaf 4) (.leaf 3))) (.leaf 3))
                    (.leaf 3))
                  (.fork 3 25000 (.fork 3 12500 (.leaf 5) (.leaf 6)) (.leaf 7)))
                (.fork 3 25000
                  (.fork 3 12500 (.leaf 8) (.leaf 5))
                  (.fork 1 7500 (.leaf 5) (.fork 3 37500 (.leaf 9) (.leaf 10)))))
              (.fork 2 3125
                (.fork 2 1562
                  (.fork 1 7500
                    (.fork 3 25000 (.fork 2 781 (.leaf 11) (.fork 1 3750 (.leaf 12) (.leaf 11))) (.leaf 11))
                    (.leaf 11))
                  (.fork 3 25000 (.fork 3 12500 (.leaf 13) (.leaf 14)) (.leaf 15)))
                (.fork 3 25000
                  (.fork 3 12500 (.leaf 16) (.leaf 13))
                  (.fork 1 7500 (.leaf 13) (.fork 3 37500 (.leaf 17) (.leaf 18))))))
            (.fork 1 7500
              (.fork 3 75000
                (.fork 4 50000 (.fork 2 3125 (.leaf 19) (.leaf 6)) (.fork 2 3125 (.leaf 20) (.leaf 14)))
                (.leaf 1))
              (.leaf 21)))
          (.fork 4 50000
            (.fork 3 50000
              (.fork 2 9375
                (.fork 3 25000
                  (.leaf 22)
                  (.fork 3 37500
                    (.leaf 23)
                    (.fork 1 7500 (.leaf 24) (.fork 3 43750 (.fork 1 11250 (.leaf 25) (.leaf 0)) (.leaf 26)))))
                (.leaf 27))
              (.fork 2 9375 (.leaf 28) (.leaf 29)))
            (.fork 3 50000
              (.fork 2 9375
                (.fork 3 25000
                  (.leaf 30)
                  (.fork 3 37500
                    (.leaf 31)
                    (.fork 1 7500 (.leaf 32) (.fork 3 43750 (.fork 1 11250 (.leaf 33) (.leaf 0)) (.leaf 34)))))
                (.leaf 35))
              (.fork 2 9375 (.leaf 36) (.leaf 37)))))
        (.fork 4 50000
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 38)
              (.fork 3 75000 (.fork 3 62500 (.leaf 39) (.fork 1 7500 (.leaf 40) (.leaf 0))) (.leaf 1)))
            (.leaf 41))
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 42)
              (.fork 3 75000 (.fork 3 62500 (.leaf 43) (.fork 1 7500 (.leaf 44) (.leaf 0))) (.leaf 1)))
            (.leaf 45))))
      (.fork 1 7500
        (.leaf 2)
        (.fork 3 50000 (.leaf 2) (.fork 1 11250 (.fork 2 37500 (.leaf 46) (.leaf 2)) (.leaf 0)))))
    (.fork 2 75000 (.leaf 2) (.leaf 2)))
theorem stemRun : stemTree.run (stemRule.check stemMove) stemBox = true := by
  decide +kernel


def leafRule : Rule := ⟨85400,42900,0,100000,107000,100000,74000,100000⟩
def leafBox : Block 6 := ![⟨118000,135000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def leafMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨12000,12000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,6041,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨20000,20000,70000,0,69928,0⟩,
    ⟨12000,12000,70000,0,30216,0⟩,
    ⟨5000,5000,66500,0,0,0⟩,
    ⟨5000,5000,66500,0,30424,0⟩,
    ⟨30000,30000,75000,0,64761,0⟩,
    ⟨40000,40000,70000,0,0,0⟩,
    ⟨20000,20000,75000,0,46356,0⟩,
    ⟨20000,20000,66500,0,67932,0⟩,
    ⟨20000,20000,66500,0,71192,0⟩,
    ⟨12000,12000,75000,0,48298,0⟩,
    ⟨20000,20000,66500,0,77960,0⟩,
    ⟨20000,20000,66500,0,0,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨20000,20000,65000,0,71038,0⟩,
    ⟨12000,12000,66500,0,45348,0⟩,
    ⟨12000,12000,66500,0,53268,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,75000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,6035,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨12000,12000,66500,100000,25925,0⟩,
    ⟨12000,12000,66500,100000,29262,0⟩,
    ⟨5000,5000,66500,100000,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨30000,30000,65000,100000,61817,0⟩,
    ⟨20000,20000,66500,100000,71061,0⟩,
    ⟨20000,20000,66500,100000,71287,0⟩,
    ⟨20000,20000,66500,100000,0,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨20000,20000,65000,100000,70991,0⟩,
    ⟨12000,12000,65000,100000,42035,0⟩,
    ⟨12000,12000,66500,100000,51018,0⟩,
    ⟨0,100000,55000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨40000,40000,65000,0,0,0⟩,
    ⟨30000,30000,70000,0,53368,0⟩,
    ⟨30000,30000,70000,0,69728,0⟩,
    ⟨40000,40000,66500,0,0,0⟩,
    ⟨30000,30000,70000,0,60805,0⟩,
    ⟨30000,30000,66500,0,58315,0⟩,
    ⟨30000,30000,66500,0,71099,0⟩,
    ⟨40000,40000,70000,0,76887,0⟩,
    ⟨20000,20000,62500,0,59621,0⟩,
    ⟨30000,30000,65000,0,78967,0⟩,
    ⟨20000,20000,62500,0,51382,0⟩,
    ⟨30000,30000,65000,0,0,0⟩,
    ⟨20000,20000,63500,0,65387,0⟩,
    ⟨30000,30000,63500,0,73225,0⟩,
    ⟨20000,20000,62500,0,67988,0⟩,
    ⟨20000,20000,63500,0,68664,0⟩,
    ⟨30000,30000,62500,0,78670,0⟩,
    ⟨40000,40000,70000,0,70435,0⟩,
    ⟨50000,50000,66500,0,74945,0⟩,
    ⟨40000,40000,62500,0,77603,0⟩,
    ⟨20000,20000,65000,0,76909,0⟩,
    ⟨80000,80000,60000,0,0,0⟩,
    ⟨30000,30000,63500,0,79152,0⟩,
    ⟨30000,30000,60000,0,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨40000,40000,62500,100000,72424,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨30000,30000,63500,100000,78516,0⟩,
    ⟨20000,20000,62500,100000,51355,0⟩,
    ⟨30000,30000,65000,100000,0,0⟩,
    ⟨20000,20000,62500,100000,65984,0⟩,
    ⟨30000,30000,63500,100000,73194,0⟩,
    ⟨20000,20000,62500,100000,66961,0⟩,
    ⟨20000,20000,63500,100000,0,0⟩,
    ⟨20000,20000,63500,100000,68241,0⟩,
    ⟨30000,30000,62500,100000,73102,0⟩,
    ⟨30000,30000,62500,100000,75676,0⟩,
    ⟨20000,20000,62500,100000,61799,0⟩,
    ⟨40000,40000,60000,100000,73349,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨40000,40000,60000,100000,69794,0⟩,
    ⟨40000,40000,60000,100000,76448,0⟩,
    ⟨20000,20000,62500,100000,70824,0⟩,
    ⟨40000,40000,60000,100000,0,0⟩,
    ⟨30000,30000,60000,100000,71130,0⟩,
    ⟨20000,20000,60000,100000,50681,0⟩,
    ⟨80000,80000,55000,0,57038,0⟩,
    ⟨64000,64000,50000,100000,29809,0⟩,
    ⟨64000,64000,66500,0,65719,0⟩,
    ⟨64000,64000,60000,0,54587,0⟩,
    ⟨64000,64000,62500,0,78248,0⟩,
    ⟨50000,50000,60000,0,76389,0⟩,
    ⟨80000,80000,60000,0,71839,0⟩,
    ⟨64000,64000,50000,0,63717,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨64000,64000,50000,100000,79096,0⟩,
    ⟨40000,40000,55000,100000,71800,0⟩,
    ⟨50000,50000,50000,100000,70555,0⟩,
    ⟨64000,64000,50000,100000,71299,0⟩,
    ⟨100000,100000,55000,0,73886,0⟩,
    ⟨100000,100000,30000,0,67629,0⟩,
    ⟨100000,100000,20000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def leafTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 4 50000
              (.fork 2 3125
                (.fork 3 25000
                  (.fork 2 1562
                    (.fork 4 25000
                      (.leaf 3)
                      (.fork 1 7500
                        (.fork 4 37500
                          (.leaf 4)
                          (.fork 3 12500
                            (.fork 2 781
                              (.fork 0 126500
                                (.fork 1 3750
                                  (.fork 2 390
                                    (.fork 1 1875 (.fork 3 6250 (.fork 2 195 (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4))
                                    (.leaf 5))
                                  (.fork 1 5625 (.fork 3 6250 (.fork 2 390 (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4)))
                                (.leaf 4))
                              (.leaf 5))
                            (.fork 1 3750 (.fork 2 781 (.leaf 4) (.leaf 5)) (.leaf 4))))
                        (.fork 3 12500 (.fork 2 781 (.leaf 4) (.fork 3 6250 (.leaf 6) (.leaf 4))) (.leaf 7))))
                    (.fork 3 12500
                      (.fork 0 126500
                        (.fork 1 7500 (.leaf 8) (.fork 3 6250 (.leaf 9) (.leaf 6)))
                        (.fork 1 7500 (.leaf 8) (.fork 1 11250 (.leaf 8) (.leaf 6))))
                      (.leaf 10)))
                  (.fork 2 1562 (.leaf 4) (.fork 3 37500 (.fork 1 7500 (.leaf 6) (.leaf 7)) (.leaf 7))))
                (.fork 3 25000
                  (.fork 1 7500
                    (.leaf 11)
                    (.fork 2 4687
                      (.fork 3 12500 (.leaf 12) (.fork 3 18750 (.leaf 13) (.fork 1 11250 (.leaf 14) (.leaf 15))))
                      (.fork 3 12500
                        (.leaf 16)
                        (.fork 3 18750
                          (.fork 1 11250 (.leaf 17) (.fork 4 25000 (.leaf 18) (.leaf 19)))
                          (.fork 1 11250 (.leaf 20) (.fork 4 25000 (.leaf 21) (.leaf 22)))))))
                  (.fork 2 4687
                    (.fork 3 37500 (.fork 1 7500 (.leaf 8) (.leaf 6)) (.leaf 6))
                    (.fork 4 25000
                      (.leaf 5)
                      (.fork 3 37500
                        (.fork 1 7500
                          (.leaf 23)
                          (.fork 3 31250 (.fork 1 11250 (.fork 2 5468 (.leaf 24) (.leaf 25)) (.leaf 0)) (.leaf 26)))
                        (.leaf 27))))))
              (.fork 4 75000
                (.fork 2 3125
                  (.fork 4 62500
                    (.fork 3 25000
                      (.fork 2 1562
                        (.fork 1 7500
                          (.fork 4 56250
                            (.fork 3 12500
                              (.fork 2 781
                                (.fork 0 126500
                                  (.fork 1 3750
                                    (.fork 2 390
                                      (.fork 1 1875 (.fork 3 6250 (.fork 2 195 (.leaf 28) (.leaf 29)) (.leaf 28)) (.leaf 28))
                                      (.leaf 29))
                                    (.fork 1 5625 (.fork 3 6250 (.fork 2 390 (.leaf 28) (.leaf 29)) (.leaf 28)) (.leaf 28)))
                                  (.leaf 28))
                                (.leaf 29))
                              (.fork 1 3750 (.fork 2 781 (.leaf 28) (.leaf 29)) (.leaf 28)))
                            (.leaf 30))
                          (.fork 3 12500
                            (.fork 2 781 (.leaf 28) (.fork 0 126500 (.leaf 31) (.fork 3 6250 (.leaf 31) (.leaf 30))))
                            (.leaf 30)))
                        (.fork 3 12500 (.fork 1 7500 (.leaf 32) (.fork 3 6250 (.leaf 32) (.leaf 31))) (.leaf 33)))
                      (.fork 2 1562 (.leaf 28) (.fork 3 37500 (.fork 1 7500 (.leaf 31) (.leaf 30)) (.leaf 30))))
                    (.leaf 34))
                  (.fork 3 25000
                    (.fork 3 12500
                      (.leaf 35)
                      (.fork 2 4687
                        (.fork 1 7500 (.leaf 32) (.fork 0 126500 (.leaf 36) (.fork 3 18750 (.leaf 37) (.leaf 38))))
                        (.fork 1 7500 (.leaf 39) (.fork 3 18750 (.leaf 40) (.fork 1 11250 (.leaf 41) (.leaf 42))))))
                    (.fork 2 4687
                      (.fork 3 37500 (.fork 1 7500 (.leaf 32) (.leaf 38)) (.leaf 31))
                      (.fork 3 37500
                        (.fork 1 7500
                          (.leaf 43)
                          (.fork 3 31250 (.fork 1 11250 (.fork 2 5468 (.leaf 44) (.leaf 45)) (.leaf 0)) (.leaf 46)))
                        (.leaf 47)))))
                (.leaf 48)))
            (.fork 2 3125 (.leaf 49) (.fork 4 50000 (.leaf 6) (.leaf 31))))
          (.fork 4 50000
            (.fork 3 50000
              (.fork 1 7500
                (.leaf 50)
                (.fork 2 9375
                  (.fork 3 25000
                    (.fork 2 7812
                      (.fork 3 12500
                        (.leaf 51)
                        (.fork 3 18750
                          (.leaf 52)
                          (.fork 1 11250
                            (.leaf 53)
                            (.fork 0 126500
                              (.leaf 54)
                              (.fork 3 21875 (.fork 1 13125 (.leaf 55) (.leaf 0)) (.fork 1 13125 (.leaf 56) (.leaf 0)))))))
                      (.leaf 57))
                    (.fork 1 11250
                      (.fork 2 7812
                        (.fork 4 25000
                          (.leaf 9)
                          (.fork 5 1562
                            (.leaf 58)
                            (.fork 3 37500
                              (.fork 3 31250
                                (.leaf 59)
                                (.fork 0 126500
                                  (.leaf 60)
                                  (.fork 3 34375 (.fork 1 9375 (.leaf 61) (.fork 2 7031 (.leaf 62) (.leaf 63))) (.leaf 64))))
                              (.leaf 65))))
                        (.leaf 66))
                      (.leaf 0)))
                  (.fork 3 25000 (.fork 4 25000 (.leaf 67) (.leaf 68)) (.fork 1 11250 (.leaf 69) (.leaf 0)))))
              (.fork 2 9375
                (.leaf 70)
                (.fork 3 75000
                  (.fork 3 62500 (.fork 1 7500 (.leaf 71) (.leaf 72)) (.fork 1 7500 (.leaf 73) (.leaf 0)))
                  (.leaf 1))))
            (.fork 3 50000
              (.fork 3 25000
                (.fork 3 12500 (.leaf 74) (.fork 1 7500 (.leaf 74) (.leaf 75)))
                (.fork 2 9375
                  (.fork 2 7812
                    (.fork 3 37500
                      (.fork 1 7500
                        (.leaf 76)
                        (.fork 3 31250
                          (.fork 1 11250 (.leaf 77) (.leaf 0))
                          (.fork 1 11250
                            (.fork 0 126500
                              (.leaf 78)
                              (.fork 3 34375 (.fork 1 9375 (.leaf 79) (.fork 2 7031 (.leaf 80) (.leaf 81))) (.leaf 82)))
                            (.leaf 0))))
                      (.fork 1 7500 (.leaf 83) (.leaf 84)))
                    (.fork 3 37500
                      (.fork 1 7500 (.leaf 74) (.leaf 85))
                      (.fork 1 7500 (.leaf 74) (.fork 3 43750 (.fork 1 11250 (.leaf 86) (.leaf 0)) (.leaf 87)))))
                  (.fork 3 37500
                    (.leaf 88)
                    (.fork 1 7500
                      (.leaf 89)
                      (.fork 3 43750 (.fork 1 11250 (.leaf 90) (.leaf 0)) (.fork 1 11250 (.leaf 91) (.leaf 0)))))))
              (.fork 2 9375
                (.leaf 92)
                (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 93) (.leaf 94)) (.leaf 95)) (.leaf 1))))))
        (.fork 1 7500
          (.fork 4 50000 (.leaf 96) (.leaf 97))
          (.fork 4 50000
            (.fork 2 18750
              (.fork 3 50000
                (.fork 2 15625 (.fork 3 25000 (.leaf 98) (.fork 1 11250 (.leaf 99) (.leaf 0))) (.leaf 100))
                (.fork 1 11250 (.fork 3 75000 (.leaf 101) (.leaf 0)) (.leaf 0)))
              (.fork 3 50000 (.leaf 102) (.fork 1 11250 (.leaf 103) (.leaf 0))))
            (.fork 3 50000
              (.fork 3 25000 (.leaf 104) (.leaf 105))
              (.fork 2 18750 (.fork 2 15625 (.leaf 106) (.leaf 107)) (.leaf 108))))))
      (.fork 1 7500
        (.leaf 2)
        (.fork 4 50000 (.fork 2 37500 (.leaf 109) (.leaf 2)) (.fork 2 37500 (.leaf 110) (.leaf 111)))))
    (.leaf 2))
theorem leafRun : leafTree.run (leafRule.check leafMove) leafBox = true := by
  decide +kernel
end Stone
end Bits

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}

structure Spot (a z t e d : ℝ) : Prop where
  pa : 0 < a
  pz : 0 < z
  uz : z ≤ 0.15
  nt : 0 ≤ t
  ut : t ≤ 1
  uc : t ≤ 1+z-a*z
  max : e+0.24998*a < 1
  product : z*e+1.9*z*z < 1.96*d

def Wins (s m Y b R h U L a z t e u d : ℝ) : Prop :=
  ∃ p q x o i : ℝ, 0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ i ∧
    0 ≤ ticket s m Y b R h U L a z t e u d p q x o i

lemma pct {v : ℕ} (h : v ≤ 100000) : cv v ≤ 1 := (cv_mono h).trans_eq cv_one

lemma Inside_low {x : Fin 6 → ℝ} {B : Block 6} (g : Inside 100000 B x) (j : Fin 6) :
    cv (B j).1 ≤ x j := by
  have h := (g j).1
  norm_num at h
  unfold cv
  linarith

lemma top_choice (lo : 0.14 ≤ t) (hi : t ≤ 1) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (ps : 0.82 ≤ s) (nz : 0 ≤ z) (uz : z ≤ 0.15) (na : 0 ≤ a) (ua : a ≤ 1.35) :
    let w := a*z*(1-t)
    let D := t+w
    0 < D ∧ 0 ≤ w+m*z*D ∧ w+m*z*D ≤ s*D*(1-0.4*z) := by
  intro w D
  have n : 0 ≤ w := mul_nonneg (mul_nonneg na nz) (sub_nonneg.mpr hi)
  have pw : 0 < D := by unfold D; linarith only [n,lo]
  have aw : w ≤ 0.203 := by
    unfold w
    linarith only [mul_le_mul ua uz nz (by norm_num),mul_nonneg (mul_nonneg na nz)
      (by linarith : 0 ≤ t)]
  have m' : m*z ≤ 0.069 := by linarith only [mul_le_mul lm uz nz (by norm_num)]
  refine ⟨pw,add_nonneg n (mul_nonneg (mul_nonneg pm nz) pw.le),?_⟩
  have e : w ≤ 0.6*D := by unfold D; linarith only [lo,aw]
  linarith only [e,mul_le_mul_of_nonneg_right m' pw.le,
    mul_le_mul (mul_le_mul_of_nonneg_right ps pw.le)
      (by linarith only [uz] : 0.94 ≤ 1-0.4*z) (by norm_num) (mul_nonneg (by linarith only [ps]) pw.le),pw]

lemma pace_win (w : Spot a z t e d) (ua : a ≤ 1.35) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (lo : 0.14 ≤ t) (ps : 0.82 ≤ s) (av : 0 ≤ pace s m 0 R h U L a z t e d) :
    Wins s m 0 1 R h U L a z t e u d := by
  obtain ⟨pD,px,ux⟩ := top_choice lo w.ut pm lm ps w.pz.le w.uz w.pa.le ua
  let W := a*z*(1-t)
  let D := t+W
  let X := W+m*z*D
  let x := X/(s*D*(1-0.4*z))
  have pos : 0 < s*D*(1-0.4*z) := mul_pos (mul_pos (by linarith) pD) (by linarith only [w.uz])
  have hx : x * (s*D*(1-0.4*z)) = X := div_mul_cancel₀ _ pos.ne'
  refine ⟨1,1,x,0,0,zero_le_one,le_rfl,one_pos,le_rfl,div_nonneg px pos.le,
      (div_le_one pos).mpr ux,le_rfl,zero_le_one,le_rfl,?_⟩
  apply nonneg_of_mul_nonneg_left _ (mul_pos pos (show 0 < 1-0.4*z by linarith only [w.uz]))
  apply le_trans av
  apply le_of_eq
  have eq : den 0 1 a z t 1 = D := by simp [den,D,W]
  unfold pace ticket
  dsimp only
  rw [eq]
  change (1+z)*(s*D*((1-0.4*z)*(1-0.4*z))*(D*(amount s m 0 L a z d+e*(1+m*z))-a*W-e*(a*z))+
    a*X*(2*value h a z t d*(s*D*(1-0.4*z))-(1+R*d*(a*z))*X))-
      e*s*D*((1-0.4*z)*(1-0.4*z))*(s*D*(1-0.4*z)*(1+U*(1-a)*z)+a*z*X) = _
  rw [← hx]
  unfold X at hx
  unfold W at hx ⊢
  linear_combination (1+z)*s*D*(1-0.4*z)^2*a*u*hx

def Certifies (r : Rule) (u : Fin 6 → ℝ) :=
    Spot (u 0) (u 1) (u 2) (u 3) (u 5) →
    (cv r.B = 1 → u 0 ≤ 1.35) →
    Wins (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U)
      (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)

theorem Rule.verify (r : Rule) (pick : ℕ → Move) (u : Fin 6 → ℝ) (B : Block 6) (i : ℕ)
    (hx : Inside 100000 B u) (ok : r.check pick B i = true) : Certifies r u := by
  intro w st
  match i with
  | 0 =>
    have m : 1960000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 19 * (B 1).1 * (B 1).1 := of_decide_eq_true ok
    have m' : (1960000:ℝ) * ↑(B 5).2 ≤ 10 * ↑(B 1).1 * ↑(B 3).1 + 19 * ↑(B 1).1 * ↑(B 1).1 := by exact_mod_cast m
    have b := mul_le_mul (Inside_low hx 1) (Inside_low hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_low hx 1) (Inside_low hx 1) (cv_n _) w.pz.le
    have e := (hx 5).2
    norm_num at e
    unfold cv at b c
    linarith only [b,c,e,m',w.product]
  | 1 =>
    have m : 10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1 := of_decide_eq_true ok
    have m' : (10000000000:ℝ) ≤ 100000 * ↑(B 3).1 + 24998 * ↑(B 0).1 := by exact_mod_cast m
    have a := Inside_low hx 0
    have e := Inside_low hx 3
    unfold cv at a e
    linarith only [a,e,m',w.max]
  | 2 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨y,b,t,s,m⟩,l⟩ := ok
    have uB : cv r.B = 1 := by rw [b,cv_one]
    have nY : cv r.Y = 0 := by rw [y]; norm_num [cv]
    have a := r.dynamic_ok _ _ hx l
    rw [nY] at a
    rw [nY,uB]
    apply pace_win w (st uB) (cv_n _) _ _ _ a
    · exact (cv_mono m).trans (by norm_num [cv])
    · exact le_trans (by norm_num [cv]) ((cv_mono t).trans (Inside_low hx 2))
    · exact le_trans (by norm_num [cv]) (cv_mono s)
  | j+3 =>
    simp only [check,Move.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨q,g,v,o,x,k⟩,e⟩ := ok
    have qp : 0 < cv (pick j).Q := by unfold cv; positivity
    have mx : cv (pick j).X + cv (pick j).F ≤ 1 := by
      have b := pct x
      unfold cv at *
      rw [Nat.cast_add,add_mul] at b
      exact b
    refine ⟨_,_,_,_,_,cv_n _,cv_mono g,qp,pct v,?_,?_,cv_n _,pct o,cv_n _,
      r.static_ok (pick j) _ _ hx e⟩
    · exact add_nonneg (cv_n _) (mul_nonneg (cv_n _) (sub_nonneg.mpr w.uc))
    · rcases k with h|h
      · rw [h]
        norm_num [cv] at mx ⊢
        linarith only [mx,show (0:ℝ) ≤ ↑(pick j).F by positivity]
      · have a := cv_one.ge.trans ((cv_mono h).trans (Inside_low hx 0))
        have u' : 1+u 1-u 0*u 1-u 2 ≤ 1 := by
          linarith only [w.nt,mul_le_mul_of_nonneg_right a w.pz.le]
        exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right (cv_n _) u')) mx


def Gives (a z d s m Y b R h U L : ℝ) :=
   ∀ t e u, Spot a z t e d → 0 ≤ e → 0 ≤ u → u ≤ 1 → Wins s m Y b R h U L a z t e u d

lemma to_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,15000),(0,100000),(0,100000),(0,100000),(625,2500)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,w.uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma use_run {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,15000),(0,100000),(0,100000),(0,100000),(625,2500)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  exact Tree.good (r.verify pick) T (to_cube w ne nu uu ld ud a0 a1) run w step

lemma budGives (z : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 1 0.429 0 1 1.07 0 1 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (r:=budRule)
    (pick:=budMove) (T:=budTree) budRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,budRule]; linarith)
  norm_num [cv,budRule] at k ⊢
  exact k

lemma seedGives (z : ℝ) (a0 : 1 ≤ a) (a1 : a ≤ 1.056) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.94 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=100000) (hi:=105600) (a:=a) (z:=z) (r:=seedRule)
    (pick:=seedMove) (T:=seedTree) seedRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,seedRule]; linarith)
  norm_num [cv,seedRule] at k ⊢
  exact k

lemma stemGives (z : ℝ) (a0 : 1.056 ≤ a) (a1 : a ≤ 1.18) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.9 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=105600) (hi:=118000) (a:=a) (z:=z) (r:=stemRule)
    (pick:=stemMove) (T:=stemTree) stemRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,stemRule]; linarith)
  norm_num [cv,stemRule] at k ⊢
  exact k

lemma leafGives (z : ℝ) (a0 : 1.18 ≤ a) (a1 : a ≤ 1.35) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.854 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=118000) (hi:=135000) (a:=a) (z:=z) (r:=leafRule)
    (pick:=leafMove) (T:=leafTree) leafRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,leafRule]; linarith)
  norm_num [cv,leafRule] at k ⊢
  exact k

open Lamp (blend share)
noncomputable def toll (s m Y U a z x : ℝ) :=
  s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) - (1+2*Y) - m*z

lemma den_pos (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) : 0 < den Y b a z t q := by
  have pb : 0 < b := lt_of_lt_of_le zero_lt_one ba
  have h : 0 ≤ b-t := sub_nonneg.mpr (ut.trans ba)
  unfold den
  rcases nt.eq_or_lt with e|e
  · subst t; simp; positivity
  positivity

lemma charge (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q)
    (ni : 0 ≤ i) (cr : z*e+1.9*z*z < 1.96*d)
    (ok : 0 ≤ ticket s m Y b R h U L a z t e u d p q x o i) :
    a*(blend b Y p q (a*z) t u o + (s*x*(1-0.4*z)-Y-m*z)*u -
      s*x*(2*value h a z t d - (1+R*d*(a*z))*x)) +
      e*(toll s m Y U a z x+share b Y p q (a*z) t) ≤ amount s m Y L a z d := by
  have pd := den_pos ba ny na nz nt ut pq
  unfold ticket at ok
  dsimp only at ok
  unfold blend toll share
  change 0 < (1+2*Y)*b*t+q*(a*z)*(b-t) at pd
  unfold den at ok
  generalize (1+2*Y)*b*t+q*(a*z)*(b-t) = D at ok pd ⊢
  field_simp
  unfold Lamp.bar
  unfold bar at ok
  linarith only [ok,mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 1+z by linarith only [nz]) pd.le) ni) (show 0 ≤ 1.96*d-z*e-1.9*z*z by linarith only [cr])]

end Stone
end Bits

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}

lemma discount (p : Point δ z γ ν β c k e P (γ*E+ν*J) F J u h f r)
    (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    Point δ z γ 0 0 c k e (P+ν*J) (γ*E) F J u h f r := by
  have a : 0 ≤ ν*h := mul_nonneg nν p.extra
  have b : 0 ≤ β*max 0 (f-z) := mul_nonneg nβ (le_max_left ..)
  refine ⟨p.zero,p.full,p.length,p.extra,p.common,by linarith only [a,b,p.cap],
    by linarith only [a,b,p.large],?_⟩
  intro J' w pj jw cw fw
  have pw := pj.trans_le jw
  have w1 : 0 ≤ 1-f/w := sub_nonneg.mpr ((div_le_one pw).mpr (p.full.trans cw))
  have j1 : J' ≤ denom w J' f := by
    unfold denom
    apply le_of_mul_le_mul_left _ pw
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right jw p.zero]
  have i : ν*J ≤ denom w J' f * (ν*J/J') := by
    rw [← mul_div_assoc,le_div_iff₀ pj]
    linarith only [mul_le_mul_of_nonneg_right j1 (mul_nonneg nν nJ)]
  rw [add_div]
  linarith only [p.test _ _ pj jw cw fw,i,mul_nonneg (mul_nonneg pj.le w1) (add_nonneg a b)]


open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}

def coarse (s m Y R U a z δ t k B r w x : ℝ) :=
  k*(r + (s*x*(1-0.4*z)-Y-m*z)*w - s*x*(2*t-(1+R*δ*k)*x)) +
    B*toll s m Y U a z x

lemma coarse_cost {H : ℝ}
    (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) (nu : 0 ≤ γ*u)
    (nb : 0 ≤ B) (np : 0 ≤ P) (pk : 0 < k) (uk : k ≤ 1)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+0)
    (uf : 1-δ+F ≤ max 1 c*b+0)
    (ns : 0 ≤ s) (us : s ≤ 1) (ny : 0 ≤ Y) (nm : 0 ≤ m)
    (spot : Spot a z t (B/z) δ) (eq : f = max 1 c*t) (ak : a*z = k)
    (win : Wins s m Y b R H U L a z t (B/z) (min 1 (γ*u)) δ) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧
      coarse s m Y R U a z δ (value H a z t δ) k B r (γ*u) x ≤
        z*amount s m Y L a z δ + (1+2*Y)*P := by
  obtain ⟨p,q,x,o,i,lp,up,pq,uq,nx,ux,no,uo,ni,g⟩ := win
  refine ⟨x,nx,ux,?_⟩
  have bill := charge pb ny spot.pa spot.pz spot.nt spot.ut pq ni spot.product g
  rw [ak] at bill
  have zb := mul_le_mul_of_nonneg_left bill spot.pz.le
  rw [mul_add z,← mul_assoc z (B/z),show ∀ A : ℝ, z*(a*A)= k*A by
      intro A; rw [← mul_assoc,mul_comm z,ak],mul_div_cancel₀ _ spot.pz.ne'] at zb
  have bound := mixed h₀ nu nb np pb ub uf (le_refl 0) spot.nt spot.ut eq
    pk uk ny lp up pq uq no uo
  have ls : s*x*(1-0.4*z)-Y-m*z ≤ 1 := by
    linarith only [mul_le_of_le_one_right ns ux,us,ny,mul_nonneg nm spot.pz.le,mul_nonneg (mul_nonneg ns nx) spot.pz.le]
  have c1 := mul_le_mul_of_nonneg_right ls
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 (γ*u))))
  unfold coarse
  linarith only [zb,bound,c1]


open Strong Sample
variable {H W : ℝ}
def terms (s m z δ γ : ℝ) : Rates := { S := s/(1-δ), L := m*z*γ }

def loss (δ z T γ : ℝ) := z*((0.32*z+1.16*δ)*z+0.017*δ+0.429*γ*T)

lemma compare (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*(1+R*δ*k))
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := terms s m z δ γ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P B J F H ≤
    coarse s m 0 R U a z δ t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+m*z*γ*T+(γ*E)) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,terms,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]


lemma cash_out (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s 0.429 0 1 a z δ + (1+2*0)*(P+ν*J) +
      (s*c*(1-c)+0.429*z*γ*T+(γ*E)) =
      loss δ z T γ + (k-z)+P+(γ*E+ν*J) := by
  unfold amount loss
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring

def ask (δ z T : ℝ) := δ*(2+T)*(1+z)/((1-δ)*(1-0.4*z))

structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.00625 ≤ δ
  ud : δ ≤ 0.025
  pz : 0 < z
  uz : z ≤ 0.15
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.62
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  room : γ*T+1.9*z*z < 1.96*δ
  deal : 1-δ+F ≤ 1
  budget : γ*E+0.24999*k < z

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma shrink : 0 < 1-0.4*z := by linarith only [g.uz]
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) (mul_pos g.den g.shrink)
lemma ua : a ≤ 4.001 := by
  have m := mul_nonneg g.pg.le g.ne
  apply le_of_mul_le_mul_right _ g.pz
  linarith only [g.ak,g.budget,m,g.pz]
lemma uk : k ≤ 0.601 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.ua g.uz g.pz.le (by norm_num)]
lemma ultra : (1-δ)*γ*(1-0.4*z) = δ*(2+T)*(1+z) := by
  rw [mul_comm _ γ,mul_assoc γ,g.price,ask,div_mul_cancel₀ _ (mul_pos g.den g.shrink).ne']
lemma len : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z) := by
  rw [g.edge,g.ultra]
  linarith only [mul_nonneg (mul_nonneg g.pd.le g.nt) g.pz.le]


lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.74)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]



lemma slope : 1-δ+δ*k ≤ (1-δ)*(1+1.07*δ*k) := by
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
    (mul_nonneg g.pd.le g.pk.le)]
lemma norm (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 0) ∨ (1 ≤ a ∧ h = 1)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have cap : max 1 c ≤ 1+z :=
    max_le (by linarith only [g.pz]) (by linarith only [g.edge,g.pk,g.uz])
  have p : δ*(max 1 c) ≤ (1-δ)*((1.07+1.07*z)*δ) := by
    linarith only [mul_le_mul_of_nonneg_left cap g.pd.le,
      mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
        (mul_nonneg g.pd.le (by linarith only [g.pz] : 0 ≤ 1+z))]
  have a' : (1-δ)*((1+(1.07+1.07*z)*δ)*t) ≥ max 1 c*t-(1-δ)*((max 1 c-1)*t) := by
    linarith only [mul_le_mul_of_nonneg_right p nt]
  rw [eq]
  unfold value
  rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
  · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_right c1] at a' ⊢
    linarith only [a',mul_nonneg g.den.le (mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr ut))]
  · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_left c1] at a' ⊢
    linarith only [a',congrArg ((1-δ)*·) g.edge,congrArg ((1-δ)*·) g.ak]

lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) δ := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,g.pz,g.uz,div_nonneg ff p.le,(div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,?_⟩
  · exact (div_le_self ff m).trans (by linarith only [uf,g.edge,g.ak])
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.room,mul_le_mul_of_nonneg_left g.et g.pg.le]


lemma claim (G : Gives a z δ s 0.429 0 1 1.07 W U 1)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : (a ≤ 1 ∧ W = 0 ∧ U = 1) ∨ (1 ≤ a ∧ W = 1 ∧ U = 0.74)) :
    Claim (terms s 0.429 z δ γ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H (loss δ z T γ) := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      mul_nonneg (mul_nonneg (by norm_num) g.pz.le) g.pg.le,le_rfl,le_rfl,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have ub : c ≤ max 1 c*1+0 := by simpa using le_max_right (1:ℝ) c
  have uf : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using g.deal.trans (le_max_left ..)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) le_rfl ub uf ns us
    le_rfl (by norm_num) spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [terms],by simp [terms],?_⟩
  refine (compare g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=W) spot.nt spot.ut eq (by tauto)) g.slope g.len (g.allowance (U:=U) nx (by tauto))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_out (E:=E) g.edge g.ak)

theorem low (aa : a ≤ 1.35) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H (loss δ z T γ) := by
  rcases le_total a 1 with i|i
  · exact ⟨_,g.claim (budGives z g.pa.le i g.ld g.ud) (by norm_num) le_rfl nν nβ nJ
      (.inl ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.056 with j|j
  · exact ⟨_,g.claim (seedGives z i j g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.18 with b|b
  · exact ⟨_,g.claim (stemGives z j b g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
  exact ⟨_,g.claim (leafGives z b aa g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩

end Frame
end Fold

end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}


def waxRule : Rule := ⟨86300,0,0,100001,107000,100000,74000,0⟩
def waxBox : Block 6 := ![⟨135000,160000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def waxMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨4000,4000,75000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨62500,62500,70000,0,0,0⟩,
    ⟨15000,15000,70000,0,0,0⟩,
    ⟨7500,7500,66500,0,0,0⟩,
    ⟨25000,25000,66500,0,0,0⟩,
    ⟨100000,100000,70000,0,0,0⟩,
    ⟨15000,15000,70000,100000,0,0⟩,
    ⟨7500,7500,66500,100000,0,0⟩,
    ⟨25000,25000,66500,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨15000,15000,66500,0,0,0⟩,
    ⟨7500,7500,65000,0,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨15000,15000,66500,100000,0,0⟩,
    ⟨500,500,65000,100000,0,0⟩,
    ⟨100000,100000,62500,0,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨25000,25000,65000,0,52015,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨62500,62500,60000,100000,0,0⟩,
    ⟨25000,25000,65000,100000,51969,0⟩,
    ⟨25000,25000,65000,100000,0,0⟩,
    ⟨37500,37500,65000,100000,0,0⟩,
    ⟨4000,4000,50000,100000,0,0⟩,
    ⟨75000,75000,60000,100000,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def waxTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 2 3125
              (.fork 4 50000
                (.fork 4 25000
                  (.leaf 3)
                  (.fork 2 1562
                    (.fork 3 25000
                      (.fork 2 781 (.fork 2 390 (.leaf 4) (.leaf 5)) (.fork 3 12500 (.leaf 6) (.leaf 7)))
                      (.leaf 8))
                    (.fork 3 25000 (.leaf 9) (.leaf 10))))
                (.fork 4 75000
                  (.fork 4 62500
                    (.fork 2 1562
                      (.fork 3 25000
                        (.fork 2 781 (.fork 2 390 (.leaf 11) (.leaf 12)) (.fork 3 12500 (.leaf 13) (.leaf 14)))
                        (.leaf 15))
                      (.fork 3 25000 (.leaf 16) (.leaf 17)))
                    (.leaf 18))
                  (.leaf 19)))
              (.fork 4 50000
                (.fork 3 25000 (.leaf 20) (.fork 2 4687 (.fork 3 37500 (.leaf 21) (.leaf 22)) (.leaf 23)))
                (.fork 3 25000 (.leaf 24) (.fork 2 4687 (.fork 3 37500 (.leaf 25) (.leaf 26)) (.leaf 27)))))
            (.fork 2 3125
              (.leaf 28)
              (.fork 4 50000
                (.fork 3 75000 (.fork 2 4687 (.leaf 29) (.fork 3 62500 (.leaf 30) (.leaf 31))) (.leaf 1))
                (.fork 3 75000 (.fork 2 4687 (.leaf 32) (.fork 3 62500 (.leaf 33) (.leaf 34))) (.leaf 1)))))
          (.fork 3 50000
            (.leaf 35)
            (.fork 3 75000
              (.fork 4 50000
                (.fork 2 9375
                  (.fork 1 2500
                    (.leaf 36)
                    (.fork 4 25000
                      (.leaf 37)
                      (.fork 5 1562
                        (.leaf 38)
                        (.fork 0 147500 (.leaf 39) (.fork 3 62500 (.leaf 40) (.fork 3 68750 (.leaf 39) (.leaf 1)))))))
                  (.leaf 41))
                (.fork 2 9375
                  (.fork 1 2500
                    (.leaf 42)
                    (.fork 4 75000
                      (.fork 5 1562
                        (.leaf 43)
                        (.fork 0 147500 (.leaf 44) (.fork 3 62500 (.leaf 45) (.fork 3 68750 (.leaf 44) (.leaf 1)))))
                      (.leaf 46)))
                  (.leaf 47)))
              (.leaf 1))))
        (.leaf 48))
      (.fork 2 37500 (.leaf 49) (.leaf 50)))
    (.fork 2 75000 (.fork 4 50000 (.leaf 50) (.leaf 51)) (.leaf 51)))
theorem waxRun : waxTree.run (waxRule.check waxMove) waxBox = true := by
  decide +kernel


def rindRule : Rule := ⟨85500,0,3800,100001,107000,100000,74000,0⟩
def rindBox : Block 6 := ![⟨160000,212000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def rindMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨1000,1000,70000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨1000,1000,70000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨37500,37500,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨50000,50000,66500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨15000,15000,65000,100000,0,0⟩,
    ⟨0,100000,63500,0,0,0⟩,
    ⟨75000,75000,62500,0,0,0⟩,
    ⟨25000,25000,60000,0,0,0⟩,
    ⟨25000,25000,60000,100000,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def rindTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 2 3125
              (.fork 3 25000
                (.fork 2 1562
                  (.fork 3 12500
                    (.fork 2 781
                      (.fork 4 50000
                        (.fork 2 390 (.fork 2 195 (.leaf 3) (.leaf 4)) (.leaf 5))
                        (.fork 2 390 (.fork 2 195 (.leaf 6) (.leaf 7)) (.leaf 8)))
                      (.fork 4 50000 (.leaf 9) (.leaf 10)))
                    (.fork 4 50000 (.leaf 3) (.leaf 6)))
                  (.fork 3 12500 (.leaf 11) (.fork 4 50000 (.leaf 12) (.leaf 13))))
                (.fork 4 50000 (.leaf 3) (.leaf 6)))
              (.fork 3 25000 (.leaf 14) (.fork 4 50000 (.leaf 15) (.leaf 16))))
            (.leaf 17))
          (.fork 3 50000 (.leaf 18) (.fork 4 50000 (.leaf 19) (.leaf 20))))
        (.leaf 21))
      (.leaf 22))
    (.fork 2 75000 (.leaf 23) (.leaf 24)))
theorem rindRun : rindTree.run (rindRule.check rindMove) rindBox = true := by
  decide +kernel


def twigRule : Rule := ⟨89000,0,12000,100001,107000,100000,74000,0⟩
def twigBox : Block 6 := ![⟨212000,256000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def twigMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨7500,7500,66500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨50000,50000,65000,0,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def twigTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250 (.fork 2 3125 (.fork 2 1562 (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))
theorem twigRun : twigTree.run (twigRule.check twigMove) twigBox = true := by
  decide +kernel


def barkRule : Rule := ⟨90000,0,18500,100001,107000,100000,74000,0⟩
def barkBox : Block 6 := ![⟨256000,300000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def barkMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def barkTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250 (.fork 2 3125 (.fork 2 1562 (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))
theorem barkRun : barkTree.run (barkRule.check barkMove) barkBox = true := by
  decide +kernel


def fernRule : Rule := ⟨90900,0,25000,100001,107000,100000,74000,0⟩
def fernBox : Block 6 := ![⟨300000,400100⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def fernMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨50000,50000,75000,0,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def fernTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500 (.fork 2 6250 (.fork 2 3125 (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6))
      (.leaf 7))
    (.leaf 8))
theorem fernRun : fernTree.run (fernRule.check fernMove) fernBox = true := by
  decide +kernel
lemma tight_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (uz : z ≤ 0.05) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,5000),(0,100000),(0,100000),(0,100000),(625,2500)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma use_short {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,5000),(0,100000),(0,100000),(0,100000),(625,2500)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (uz : z ≤ 0.05) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  exact Tree.good (r.verify pick) T (tight_cube w ne nu uu uz ld ud a0 a1) run w step

lemma waxGives (a0 : 1.35 ≤ a) (a1 : a ≤ 1.6) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.863 0 0 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=135000) (hi:=160000) (a:=a) (z:=z) (r:=waxRule)
    (pick:=waxMove) (T:=waxTree) waxRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,waxRule])
  norm_num [cv,waxRule] at k ⊢
  exact k

lemma rindGives (a0 : 1.6 ≤ a) (a1 : a ≤ 2.12) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.855 0 0.038 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=160000) (hi:=212000) (a:=a) (z:=z) (r:=rindRule)
    (pick:=rindMove) (T:=rindTree) rindRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,rindRule])
  norm_num [cv,rindRule] at k ⊢
  exact k

lemma twigGives (a0 : 2.12 ≤ a) (a1 : a ≤ 2.56) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.89 0 0.12 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=212000) (hi:=256000) (a:=a) (z:=z) (r:=twigRule)
    (pick:=twigMove) (T:=twigTree) twigRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,twigRule])
  norm_num [cv,twigRule] at k ⊢
  exact k

lemma barkGives (a0 : 2.56 ≤ a) (a1 : a ≤ 3) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.9 0 0.185 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=256000) (hi:=300000) (a:=a) (z:=z) (r:=barkRule)
    (pick:=barkMove) (T:=barkTree) barkRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,barkRule])
  norm_num [cv,barkRule] at k ⊢
  exact k

lemma fernGives (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.909 0 0.25 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=fernRule)
    (pick:=fernMove) (T:=fernTree) fernRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,fernRule])
  norm_num [cv,fernRule] at k ⊢
  exact k

end Stone
end Bits

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}

open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}


open Strong Sample
variable {H W : ℝ}

def marks (s Y δ : ℝ) : Rates := { S := s/(1-δ), Y := Y }

lemma compare_marks (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*(1+R*δ*k))
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := marks s Y δ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P B J F H ≤
    coarse s 0 Y R U a z δ t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-B)) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,marks,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]



lemma cash_marks (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s 0 Y 0 a z δ + (1+2*Y)*(P+ν*J) +
      (s*c*(1-c)+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-(γ*E+ν*J))) =
      0+(k-z)+P+(γ*E+ν*J) := by
  unfold amount
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma claim_high (G : Gives a z δ s 0 Y 1.00001 1.07 1 0.74 0)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : 1 ≤ a) (ny : 0 ≤ Y) :
    Claim (marks s Y δ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      le_rfl,le_rfl,ny,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have mb : max 1 c ≤ max 1 c*1.00001+0 := by
    rw [add_zero]
    exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (by norm_num)
  have ub := (le_max_right ..).trans mb
  have uf := g.deal.trans ((le_max_left ..).trans mb)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) (by norm_num) ub uf ns us
    ny le_rfl spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [marks],by simp [marks],?_⟩
  refine (compare_marks g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=1) spot.nt spot.ut eq (.inr ⟨hu,rfl⟩)) g.slope g.len (g.allowance (U:=0.74) nx (.inr ⟨hu,rfl⟩))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_marks (E:=E) g.edge g.ak)


theorem near (aa : 1.35 ≤ a) (uz : z ≤ 0.05) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 1.6 with a0|a0
  · exact ⟨_,g.claim_high (waxGives aa a0 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.12 with a1|a1
  · exact ⟨_,g.claim_high (rindGives a0 a1 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.56 with a2|a2
  · exact ⟨_,g.claim_high (twigGives a1 a2 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 3 with a3|a3
  · exact ⟨_,g.claim_high (barkGives a2 a3 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  exact ⟨_,g.claim_high (fernGives a3 g.ua uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩

end Frame
end Fold

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Boost
open Strong Soft Arcs Track Infer
variable {c b z n A Q T u γ ν β k e P J E H R : ℝ}

def Grant (G : Web V) (X Y : Finset V) (w t p : V → ℝ) (c b z Q A : ℝ) :=
  0 ≤ Q ∧ 0 ≤ A ∧ ∀ i ∈ tail Y t, (p i)^2 ≤ Q * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i) + A



lemma projected_cap (m : Cap G X a) (sub : Y ⊆ X) :
    Cap (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) a := by
  intro I h j
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have inj : Set.InjOn (orig (V:=V)) (I : Set (V ⊕ V)) := by
    intro i hi k hk e
    by_contra ne
    exact j i hi k hk ne (show G.link (orig i) (orig k) by rw [e]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply m
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact sub (orig_mem (mem_sdiff.mp (h hu)).1)
  intro i hi k hk ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  exact j u hu v hv fun d => ne (congrArg orig d)

lemma reward (m : Survey G X Y w l t δ c k b T) (h : Cap G X a) (nn : (a:ℝ) ≤ n)
    (y : Grant G X Y w t p c b z Q A) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) (p ∘ orig) (Q*c+A*n) := by
  let f := fun i => Real.sqrt (max 0 ((p i)^2 - A))
  have v : Bonus G X Y w t f c b z Q := by
    refine ⟨y.1,fun i hi => ?_⟩
    unfold f
    rw [Real.sq_sqrt (le_max_left ..)]
    exact max_le (mul_nonneg y.1 (le_max_left ..))
      (sub_le_iff_le_add.mpr (y.2.2 _ hi))
  intro I s j
  have r := m.reward v I s j
  have u : (I.card:ℝ) ≤ n := (by exact_mod_cast projected_cap (t:=t) h m.sub I s j : (I.card:ℝ) ≤ a).trans nn
  apply le_trans _ (add_le_add r (mul_le_mul_of_nonneg_left u y.2.1))
  rw [mul_comm A,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Function.comp_apply,f,Real.sq_sqrt (le_max_left ..)]
  exact sub_le_iff_le_add.mp (le_max_right ..)


variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
lemma square (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.square (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x

lemma box_bound (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.boxFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.box (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x


open Strong.Sample
def capCost (A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F

def tariff (ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*sqFee δ c k T E f u x s + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff ν β z a δ γ c k T E u h f x y s t) + capCost A B₀ n a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B

section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

def job (ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)

lemma sum_rate (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c (1+e) z a.Q A) (q' : Grant G X Y w t q c (1+e) z a.O B₀) :
    (∑ i ∈ tail Y t,rem w t i * job ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (square m.survey cap nn nk u p' m.len) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-0.24999*k-P-(γ*E+ν*J)) by linarith only [m.cost]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (claim : Suffices A B₀ n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H
  let cost := job ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c (1+e) z a.Q A := by
    refine ⟨claim.1.2.2.1,claim.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c (1+e) z a.O B₀ := by
    refine ⟨claim.1.2.2.2.1,claim.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m cp nn claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]


end
end Boost

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Chord
open Boost Infer Strong Sample
variable {δ z γ ν β c k e T P F E J u h f r b n B A W D L H q p x y : ℝ}

def span (k f : ℝ) := f+k*(1-f)
def slope (δ : ℝ) := 0.16+δ
def gift (z k : ℝ) := 0.95*z*k
def rest (δ b : ℝ) := b*slope δ-1.1*δ
def value (δ z k : ℝ) := 1-δ-k/2+gift z k
def base (δ z k b : ℝ) :=
  (k-z)*(1-(1-δ)*b)-rest δ b*(2*(0.16-z))-b*k*gift z k/2
def score (δ z k b f : ℝ) :=
  base δ z k b*slope δ*span k f+k*((rest δ b*span k f+2.2*δ*k*(1-f))*
      (value δ z k-f)-slope δ*k*(1-f))

structure Pays (δ z k b : ℝ) : Prop where
  pb : 0 < b
  low : 2.2*δ*k ≤ rest δ b*(1-k)
  first : 0 ≤ base δ z k b+k*(b*value δ z k-0.75001)
  last : 0 ≤ base δ z k b+k*(b*(value δ z k-k)-0.50002)
  mid : 0 ≤ score δ z k b k
  top : 0 ≤ score δ z k b (1+z-k)

/-- Lower envelope of the two available projection estimates. -/
lemma partial_cost (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (c1 : c ≤ 1) (f1 : 1-δ+F ≤ 1) (_pk : 0 < k)
    (h : f ≤ k) (uk : k ≤ 1/2) (np : 0 ≤ P) (nb : 0 ≤ B) :
    k*r ≤ P + B/2 + k*(0.75001-γ*u/2) - 0.24999*f := by
  have l := (Bright.point_bounds h₀).2
  have h1 := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h)
  rcases h₀.zero.eq_or_lt with hf|hf
  · rw [← hf] at h1 ⊢
    linarith only [h1,np,nb]
  have one : 0 < 1-f := by linarith only [h,uk]
  have i : f/(1-f) ≤ 1 := (div_le_one one).mpr (by linarith only [h,uk])
  have d := h₀.test (f/(1-f)) 1 (div_pos hf one) i c1 f1
  simp only [zero_mul,add_zero,denom,div_one,div_mul_cancel₀ _ one.ne'] at d
  rw [div_div_eq_mul_div] at d
  have d' := mul_le_mul_of_nonneg_right d hf.le
  have w : f*r ≤ P+B/2+f*(0.5-γ*u/2) := by
    field_simp at d'
    linarith only [d',mul_nonneg np hf.le]
  linarith only [w,h1,hf]


lemma Pays.low_range (w : Pays δ z k b) (pk : 0 < k) (nf : 0 ≤ f) (kf : f ≤ k) :
    0 ≤ base δ z k b+k*(b*(value δ z k-f)-0.75001)+0.24999*f := by
  apply nonneg_of_mul_nonneg_left _ pk
  linarith only [mul_nonneg w.first (sub_nonneg.mpr kf),mul_nonneg w.last nf]

lemma Pays.upper_range (w : Pays δ z k b) (pk : 0 < k) (edge : c+k=1+z)
    (kf : k ≤ f) (cf : f ≤ c) :
    0 ≤ score δ z k b f := by
  have top : 0 ≤ score δ z k b c := by rw [show c=1+z-k by linarith only [edge]]; exact w.top
  rcases (kf.trans cf).eq_or_lt with e|lt
  · rw [show f=k by linarith only [e,kf,cf]]; exact w.mid
  have a := mul_nonneg w.mid (sub_nonneg.mpr cf)
  have d := mul_nonneg top (sub_nonneg.mpr kf)
  have v := mul_nonneg (mul_nonneg pk.le (sub_nonneg.mpr w.low))
    (mul_nonneg (sub_nonneg.mpr cf) (sub_nonneg.mpr kf))
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr lt)
  unfold score span at *
  linarith only [a,d,mul_nonneg v (sub_pos.mpr lt).le]

def rules (δ b : ℝ) : Rates := { B := b/2, L := rest δ b }

structure Range (δ z γ k c T n : ℝ) : Prop where
  pd : 0 < δ
  nz : 0 ≤ z
  pk : 0 < k
  uk : k ≤ 1/2
  edge : c+k=1+z
  c1 : c ≤ 1
  sk : slope δ ≤ k
  ga : 2.2*δ ≤ γ
  paid : 0.95*z*n ≤ 1
  t : T ≤ 2*(0.16-z)

namespace Range
variable (g : Range δ z γ k c T n) (w : Pays δ z k b)
include g

lemma rpos : 0 < slope δ := by unfold slope; linarith only [g.pd]
include w

lemma rn : 0 ≤ rest δ b := by
  refine nonneg_of_mul_nonneg_left ((show 0 ≤ 2.2*δ*k from ?_).trans w.low)
    (by linarith only [g.uk])
  exact mul_nonneg (mul_nonneg (by norm_num) g.pd.le) g.pk.le

omit w in
lemma gift_bound : (gift z k)^2*n ≤ k*gift z k := by
  unfold gift
  linarith only [mul_le_mul_of_nonneg_left g.paid (mul_nonneg g.nz (sq_nonneg k))]


def clears (δ z γ k b P E u f r y : ℝ) :=
    k*r+(b*y*slope δ-rest δ b)*k*u+(b*(slope δ-k+k*y)-rest δ b)*E ≤
      P+γ*E+base δ z k b+k*b*y*(value δ z k-f)

lemma translate (ny : 0 ≤ y) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (ok : clears δ z γ k b (P+ν*J) E u f r y) :
    k*(r-tariff ν β z (rules δ b) δ γ c k T E u h f 0 y 0 (gift z k)) +
      capCost 0 ((gift z k)^2) n (rules δ b) δ z γ c k T E P (γ*E+ν*J) J F H ≤
        0 + (k-z)+P+(γ*E+ν*J) := by
  have i1 := mul_le_mul_of_nonneg_left g.t (g.rn w)
  have i2 := mul_le_mul_of_nonneg_left g.gift_bound w.pb.le
  have i3 := mul_le_mul_of_nonneg_left g.t (mul_nonneg w.pb.le ne)
  have i4 := mul_le_mul_of_nonneg_left g.t
    (mul_nonneg (mul_nonneg (mul_nonneg g.pk.le w.pb.le) ny) nu)
  simp only [tariff,capCost,rules,boxFee,zero_mul,add_zero,sub_zero]
  rw [show c=1+z-k by linarith only [g.edge]]
  unfold clears base value slope at ok
  linarith only [ok,i1,i2,i3,i4]

lemma first_part (p : Point δ z γ 0 0 c k e P (γ*E) F J u h f r)
    (np : 0 ≤ P) (ne : 0 ≤ E) (f1 : 1-δ+F ≤ 1) (fk : f ≤ k) :
    clears δ z γ k b P E u f r 1 := by
  have a := partial_cost p g.c1 f1 g.pk fk g.uk np
    (mul_nonneg (by linarith only [g.ga,g.pd]) ne)
  have j := w.low_range g.pk p.zero fk
  have u1 := mul_le_mul_of_nonneg_right g.ga (mul_nonneg g.pk.le p.length)
  have e1 := mul_le_mul_of_nonneg_right g.ga ne
  unfold clears
  generalize base δ z k b = s at j ⊢
  unfold rest
  linarith only [a,j,u1,e1]

lemma latter (p : Point δ z γ 0 0 c k e P (γ*E) F J u h f r)
    (ne : 0 ≤ E) (f1 : 1-δ+F ≤ 1) (kf : k ≤ f) :
    ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ clears δ z γ k b P E u f r y := by
  have a : 0 ≤ k*(1-f) := mul_nonneg g.pk.le (sub_nonneg.mpr (p.full.trans g.c1))
  have d : 0 < span k f := add_pos_of_pos_of_nonneg (g.pk.trans_le kf) a
  have v : 2*(k*(1-f)) ≤ span k f := by
    unfold span
    linarith only [kf,mul_nonneg g.pk.le p.zero]
  have u' : k+k*(1-f) ≤ span k f := by unfold span; linarith only [kf]
  have den := mul_pos (mul_pos w.pb g.rpos) d
  let y := (rest δ b*span k f+2.2*δ*k*(1-f))/(b*slope δ*span k f)
  have py : 0 ≤ y := by
    exact div_nonneg (add_nonneg (mul_nonneg (g.rn w) d.le) (by
      linarith only [mul_nonneg g.pd.le a])) den.le
  have uy : y ≤ 1 := by
    apply (div_le_one den).mpr
    unfold rest
    linarith only [mul_le_mul_of_nonneg_left v g.pd.le]
  have hy : y*(b*slope δ*span k f) = rest δ b*span k f+2.2*δ*k*(1-f) :=
    div_mul_cancel₀ _ den.ne'
  refine ⟨y,py,uy,?_⟩
  have pay : (b*y*slope δ-rest δ b)*span k f ≤ γ*(k*(1-f)) := by
    linarith only [hy,mul_le_mul_of_nonneg_right g.ga a]
  have pay' : (b*(slope δ-k+k*y)-rest δ b)*span k f ≤ γ*(span k f-k) := by
    have w1 := mul_nonneg (mul_nonneg w.pb.le (sub_nonneg.mpr uy))
      (mul_nonneg (sub_nonneg.mpr g.sk) d.le)
    linarith only [pay,w1,mul_le_mul_of_nonneg_left u'
      (by linarith only [g.ga,g.pd] : 0 ≤ γ)]
  have env : k*(k*(1-f)) ≤ span k f*(base δ z k b+k*b*y*(value δ z k-f)) := by
    apply le_of_mul_le_mul_left _ g.rpos
    have i := w.upper_range g.pk g.edge kf p.full
    unfold score at i
    rw [← hy] at i
    linarith only [i]
  have r₀ := p.test k 1 g.pk (by linarith only [g.uk]) g.c1 f1
  simp only [zero_mul,add_zero,denom,div_one] at r₀
  change span k f*(r-P/k) ≤ _ at r₀
  have r₁ := mul_le_mul_of_nonneg_right r₀ g.pk.le
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ g.pk.ne'] at r₁
  unfold clears
  apply le_of_mul_le_mul_left _ d
  linarith only [env,r₁,mul_le_mul_of_nonneg_right pay' ne,
    mul_le_mul_of_nonneg_right pay (mul_nonneg g.pk.le p.length)]

theorem offer (f1 : 1-δ+F ≤ 1) (np : 0 ≤ P) (ne : 0 ≤ E)
    (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    Suffices 0 ((gift z k)^2) n (rules δ b) δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  refine ⟨⟨le_rfl,div_nonneg w.pb.le (by norm_num),le_rfl,le_rfl,g.rn w,le_rfl,
    le_rfl,le_rfl⟩,le_rfl,sq_nonneg _,?_⟩
  intro u h f r i
  have p := Fold.discount i nν nβ nJ
  have s : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ clears δ z γ k b (P+ν*J) E u f r y := by
    rcases le_total f k with a|a
    · exact ⟨_,zero_le_one,le_rfl,g.first_part w p (add_nonneg np (mul_nonneg nν nJ)) ne f1 a⟩
    exact g.latter w p ne f1 a
  obtain ⟨y,ny,uy,v⟩ := s
  exact ⟨0,y,0,gift z k,le_rfl,zero_le_one,ny,uy,
    by simp [rules],by simp [rules],g.translate w ny i.length ne v⟩
end Range
end Chord

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Chord.Prune
open Bits

def form0 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 84
  let a0 := Pack.aff b 2 (B 1).1 (B 1).2
  let a1 := Pack.aff b 6 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 6 1 1)
  let a3 := a1.times (Pack.aff b 2 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 6 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 2 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a0.times a39
  let a46 := a9.times (Pack.const 2)
  let a47 := a46.times (Pack.aff b 2 1 1)
  let a48 := a45.times (Pack.aff b 1 1 1)
  let a49 := a47.minus a48
  let a50 := a49.times (Pack.const 1000000)
  let a51 := a50.times (Pack.aff b 6 1 1)
  let a52 := a37.times (Pack.aff b 1 1 1)
  let a53 := a51.plus a52
  let a54 := a12.times a53
  let a55 := Pack.const 75001
  let a56 := a55.times (Pack.const 200000000000)
  let a57 := a56.times (Pack.aff b 6 1 1)
  let a58 := a57.times (Pack.aff b 2 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a54.minus a59
  let a61 := a0.times a60
  let a62 := a61.times (Pack.const 2)
  let a63 := a44.plus a62
  Pack.pass b 12 a63

lemma form0_ok (rate : ℕ) : Proves 3 100000 (form0 rate) (fun u => 0 ≤ (u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5+u 1*(↑(rate)*0.00001*(1-u 2-u 1*0.5+0.95*u 0*u 1)-0.75001)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![6,2,1]
  let b := 84
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p0.mul p39
  have p46 := p9.scale 2
  have p47 := p46.lift 1
  have p48 := p45.lift 2
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p49.scale 1000000
  have p51 := p50.lift 0
  have p52 := p37.lift 2
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p12.mul p53
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p56 := p55.scale 200000000000
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.lift 2
  have p60 := p54.sub p59 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p61.scale 2
  have p63 := p44.add p62 (by decide +kernel)
  refine p63.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form1 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 84
  let a0 := Pack.aff b 2 (B 1).1 (B 1).2
  let a1 := Pack.aff b 6 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 6 1 1)
  let a3 := a1.times (Pack.aff b 2 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 6 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 2 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a0.times a39
  let a46 := a9.times (Pack.const 2)
  let a47 := a46.times (Pack.aff b 2 1 1)
  let a48 := a45.times (Pack.aff b 1 1 1)
  let a49 := a47.minus a48
  let a50 := a49.times (Pack.const 1000000)
  let a51 := a50.times (Pack.aff b 6 1 1)
  let a52 := a37.times (Pack.aff b 1 1 1)
  let a53 := a51.plus a52
  let a54 := a0.times (Pack.const 2000000)
  let a55 := a54.times (Pack.aff b 6 1 1)
  let a56 := a55.times (Pack.aff b 1 1 1)
  let a57 := a53.minus a56
  let a58 := a12.times a57
  let a59 := Pack.const 25001
  let a60 := a59.times (Pack.const 400000000000)
  let a61 := a60.times (Pack.aff b 6 1 1)
  let a62 := a61.times (Pack.aff b 2 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a58.minus a63
  let a65 := a0.times a64
  let a66 := a65.times (Pack.const 2)
  let a67 := a44.plus a66
  Pack.pass b 12 a67

lemma form1_ok (rate : ℕ) : Proves 3 100000 (form1 rate) (fun u => 0 ≤ (u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5+u 1*(↑(rate)*0.00001*(1-u 2-u 1*0.5+0.95*u 0*u 1-u 1)-0.50002)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![6,2,1]
  let b := 84
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p0.mul p39
  have p46 := p9.scale 2
  have p47 := p46.lift 1
  have p48 := p45.lift 2
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p49.scale 1000000
  have p51 := p50.lift 0
  have p52 := p37.lift 2
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p0.scale 2000000
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.sub p56 (by decide +kernel)
  have p58 := p12.mul p57
  have p59 := Cert.atom (x:=t) (s:=s) (b:=b) 25001 50000 0.50002 (by norm_num)
  have p60 := p59.scale 400000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p58.sub p63 (by decide +kernel)
  have p65 := p0.mul p64
  have p66 := p65.scale 2
  have p67 := p44.add p66 (by decide +kernel)
  refine p67.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form2 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 141
  let a0 := Pack.aff b 3 (B 1).1 (B 1).2
  let a1 := Pack.aff b 15 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 15 1 1)
  let a3 := a1.times (Pack.aff b 3 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 15 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 3 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 3 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a44.times a21
  let a46 := a7.times (Pack.aff b 3 1 1)
  let a47 := a46.minus a0
  let a48 := a0.times a47
  let a49 := a0.times (Pack.const 100000)
  let a50 := a49.times (Pack.aff b 3 1 1)
  let a51 := a50.plus a48
  let a52 := a45.times a51
  let a53 := a26.times a51
  let a54 := Pack.const 11
  let a55 := a54.times a6
  let a56 := a55.times a0
  let a57 := a56.times a47
  let a58 := a57.times (Pack.const 20000)
  let a59 := a53.plus a58
  let a60 := a0.times a39
  let a61 := a9.times (Pack.const 2)
  let a62 := a61.times (Pack.aff b 3 1 1)
  let a63 := a60.times (Pack.aff b 1 1 1)
  let a64 := a62.minus a63
  let a65 := a64.times (Pack.const 1000000)
  let a66 := a65.times (Pack.aff b 15 1 1)
  let a67 := a37.times (Pack.aff b 1 1 1)
  let a68 := a66.plus a67
  let a69 := a0.times (Pack.const 2000000)
  let a70 := a69.times (Pack.aff b 15 1 1)
  let a71 := a70.times (Pack.aff b 1 1 1)
  let a72 := a68.minus a71
  let a73 := a59.times a72
  let a74 := a21.times a0
  let a75 := a74.times a47
  let a76 := a75.times (Pack.const 20000000000000000)
  let a77 := a76.times (Pack.aff b 15 1 1)
  let a78 := a77.times (Pack.aff b 3 1 1)
  let a79 := a78.times (Pack.aff b 1 1 1)
  let a80 := a73.minus a79
  let a81 := a0.times a80
  let a82 := a81.times (Pack.const 2)
  let a83 := a52.plus a82
  Pack.pass b 30 a83

lemma form2_ok (rate : ℕ) : Proves 3 100000 (form2 rate) (fun u => 0 ≤ ((u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5)*(0.16+u 2)*(u 1+u 1*(1-u 1))+u 1*(((↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(u 1+u 1*(1-u 1))+2.2*u 2*u 1*(1-u 1))*(1-u 2-u 1*0.5+0.95*u 0*u 1-u 1)-(0.16+u 2)*u 1*(1-u 1))) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 141
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p44.mul p21
  have p46 := p7.lift 1
  have p47 := p46.sub p0 (by decide +kernel)
  have p48 := p0.mul p47
  have p49 := p0.scale 100000
  have p50 := p49.lift 1
  have p51 := p50.add p48 (by decide +kernel)
  have p52 := p45.mul p51
  have p53 := p26.mul p51
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 11 5 2.2 (by norm_num)
  have p55 := p54.mul p6
  have p56 := p55.mul p0
  have p57 := p56.mul p47
  have p58 := p57.scale 20000
  have p59 := p53.add p58 (by decide +kernel)
  have p60 := p0.mul p39
  have p61 := p9.scale 2
  have p62 := p61.lift 1
  have p63 := p60.lift 2
  have p64 := p62.sub p63 (by decide +kernel)
  have p65 := p64.scale 1000000
  have p66 := p65.lift 0
  have p67 := p37.lift 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p0.scale 2000000
  have p70 := p69.lift 0
  have p71 := p70.lift 2
  have p72 := p68.sub p71 (by decide +kernel)
  have p73 := p59.mul p72
  have p74 := p21.mul p0
  have p75 := p74.mul p47
  have p76 := p75.scale 20000000000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p73.sub p79 (by decide +kernel)
  have p81 := p0.mul p80
  have p82 := p81.scale 2
  have p83 := p52.add p82 (by decide +kernel)
  refine p83.yes (m:=30) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form3 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 144
  let a0 := Pack.aff b 3 (B 1).1 (B 1).2
  let a1 := Pack.aff b 15 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.aff b 15 1 1)
  let a3 := a1.times (Pack.aff b 3 1 1)
  let a4 := a2.minus a3
  let a5 := Pack.const 1
  let a6 := Pack.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := Pack.const rate
  let a11 := Pack.const 1
  let a12 := a10.times a11
  let a13 := a9.times a12
  let a14 := a5.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a4.times a16
  let a18 := Pack.const 4
  let a19 := a18.times (Pack.const 4000)
  let a20 := a19.times (Pack.aff b 1 1 1)
  let a21 := a20.plus a6
  let a22 := a12.times a21
  let a23 := Pack.const 11
  let a24 := a23.times a6
  let a25 := a24.times (Pack.const 10000)
  let a26 := a22.minus a25
  let a27 := Pack.const 2
  let a28 := a19.times (Pack.aff b 15 1 1)
  let a29 := a28.minus a1
  let a30 := a27.times a29
  let a31 := a26.times a30
  let a32 := a31.times (Pack.aff b 3 1 1)
  let a33 := a17.minus a32
  let a34 := a12.times a0
  let a35 := Pack.const 19
  let a36 := a35.times a1
  let a37 := a36.times a0
  let a38 := a34.times a37
  let a39 := Pack.const 1
  let a40 := a38.times a39
  let a41 := a33.times (Pack.const 4000000)
  let a42 := a41.times (Pack.aff b 3 1 1)
  let a43 := a40.times (Pack.aff b 1 1 1)
  let a44 := a42.minus a43
  let a45 := a44.times a21
  let a46 := a7.times (Pack.aff b 15 1 1)
  let a47 := a46.plus a1
  let a48 := a47.times (Pack.aff b 3 1 1)
  let a49 := a48.minus a2
  let a50 := a46.times (Pack.aff b 3 1 1)
  let a51 := a50.minus a49
  let a52 := a0.times a51
  let a53 := a49.times (Pack.const 100000)
  let a54 := a53.times (Pack.aff b 3 1 1)
  let a55 := a54.plus a52
  let a56 := a45.times a55
  let a57 := a26.times a55
  let a58 := Pack.const 11
  let a59 := a58.times a6
  let a60 := a59.times a0
  let a61 := a60.times a51
  let a62 := a61.times (Pack.const 20000)
  let a63 := a57.plus a62
  let a64 := a0.times a39
  let a65 := a9.times (Pack.const 2)
  let a66 := a65.times (Pack.aff b 3 1 1)
  let a67 := a64.times (Pack.aff b 1 1 1)
  let a68 := a66.minus a67
  let a69 := a68.times (Pack.const 1000000)
  let a70 := a69.times (Pack.aff b 15 1 1)
  let a71 := a37.times (Pack.aff b 1 1 1)
  let a72 := a70.plus a71
  let a73 := a49.times (Pack.const 2000000)
  let a74 := a73.times (Pack.aff b 1 1 1)
  let a75 := a72.minus a74
  let a76 := a63.times a75
  let a77 := a21.times a0
  let a78 := a77.times a51
  let a79 := a78.times (Pack.const 20000000000000000)
  let a80 := a79.times (Pack.aff b 15 1 1)
  let a81 := a80.times (Pack.aff b 3 1 1)
  let a82 := a81.times (Pack.aff b 1 1 1)
  let a83 := a76.minus a82
  let a84 := a0.times a83
  let a85 := a84.times (Pack.const 2)
  let a86 := a56.plus a85
  Pack.pass b 45 a86

lemma form3_ok (rate : ℕ) : Proves 3 100000 (form3 rate) (fun u => 0 ≤ ((u 1-u 0)*(1-(1-u 2)*(↑(rate)*0.00001))-(↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(2*(0.16-u 0))-↑(rate)*0.00001*u 1*(0.95*u 0*u 1)*0.5)*(0.16+u 2)*(1+u 0-u 1+u 1*(1-(1+u 0-u 1)))+u 1*(((↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(1+u 0-u 1+u 1*(1-(1+u 0-u 1)))+2.2*u 2*u 1*(1-(1+u 0-u 1)))*(1-u 2-u 1*0.5+0.95*u 0*u 1-(1+u 0-u 1))-(0.16+u 2)*u 1*(1-(1+u 0-u 1)))) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 144
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 1
  have p1 := hr 0
  have p2 := p0.lift 0
  have p3 := p1.lift 1
  have p4 := p2.sub p3 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 2
  have p7 := p5.scale 100000
  have p8 := p7.lift 2
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p12 := p10.mul p11
  have p13 := p9.mul p12
  have p14 := p5.scale 10000000000
  have p15 := p14.lift 2
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p4.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p19 := p18.scale 4000
  have p20 := p19.lift 2
  have p21 := p20.add p6 (by decide +kernel)
  have p22 := p12.mul p21
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p24 := p23.mul p6
  have p25 := p24.scale 10000
  have p26 := p22.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p28 := p19.lift 0
  have p29 := p28.sub p1 (by decide +kernel)
  have p30 := p27.mul p29
  have p31 := p26.mul p30
  have p32 := p31.lift 1
  have p33 := p17.sub p32 (by decide +kernel)
  have p34 := p12.mul p0
  have p35 := Cert.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p36 := p35.mul p1
  have p37 := p36.mul p0
  have p38 := p34.mul p37
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p40 := p38.mul p39
  have p41 := p33.scale 4000000
  have p42 := p41.lift 1
  have p43 := p40.lift 2
  have p44 := p42.sub p43 (by decide +kernel)
  have p45 := p44.mul p21
  have p46 := p7.lift 0
  have p47 := p46.add p1 (by decide +kernel)
  have p48 := p47.lift 1
  have p49 := p48.sub p2 (by decide +kernel)
  have p50 := p46.lift 1
  have p51 := p50.sub p49 (by decide +kernel)
  have p52 := p0.mul p51
  have p53 := p49.scale 100000
  have p54 := p53.lift 1
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := p45.mul p55
  have p57 := p26.mul p55
  have p58 := Cert.atom (x:=t) (s:=s) (b:=b) 11 5 2.2 (by norm_num)
  have p59 := p58.mul p6
  have p60 := p59.mul p0
  have p61 := p60.mul p51
  have p62 := p61.scale 20000
  have p63 := p57.add p62 (by decide +kernel)
  have p64 := p0.mul p39
  have p65 := p9.scale 2
  have p66 := p65.lift 1
  have p67 := p64.lift 2
  have p68 := p66.sub p67 (by decide +kernel)
  have p69 := p68.scale 1000000
  have p70 := p69.lift 0
  have p71 := p37.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p49.scale 2000000
  have p74 := p73.lift 2
  have p75 := p72.sub p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p21.mul p0
  have p78 := p77.mul p51
  have p79 := p78.scale 20000000000000000
  have p80 := p79.lift 0
  have p81 := p80.lift 1
  have p82 := p81.lift 2
  have p83 := p76.sub p82 (by decide +kernel)
  have p84 := p0.mul p83
  have p85 := p84.scale 2
  have p86 := p56.add p85 (by decide +kernel)
  refine p86.yes (m:=45) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def form4 (rate : ℕ) (B : Block 3) : Bool :=
  let b := 58
  let a0 := Pack.const rate
  let a1 := Pack.const 1
  let a2 := a0.times a1
  let a3 := Pack.const 4
  let a4 := Pack.aff b 1 (B 2).1 (B 2).2
  let a5 := a3.times (Pack.const 4000)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.plus a4
  let a8 := a2.times a7
  let a9 := Pack.const 11
  let a10 := a9.times a4
  let a11 := a10.times (Pack.const 10000)
  let a12 := a8.minus a11
  let a13 := Pack.const 1
  let a14 := Pack.aff b 2 (B 1).1 (B 1).2
  let a15 := a13.times (Pack.const 100000)
  let a16 := a15.times (Pack.aff b 2 1 1)
  let a17 := a16.minus a14
  let a18 := a12.times a17
  let a19 := Pack.const 11
  let a20 := a19.times a4
  let a21 := a20.times a14
  let a22 := a21.times (Pack.const 20000)
  let a23 := a18.minus a22
  Pack.pass b 4 a23

lemma form4_ok (rate : ℕ) : Proves 3 100000 (form4 rate) (fun u => 0 ≤ (↑(rate)*0.00001*(0.16+u 2)-1.1*u 2)*(1-u 1)-2.2*u 2*u 1) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![4,2,1]
  let b := 58
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) rate 1 (↑rate) (by simp)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p2 := p0.mul p1
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 4 25 0.16 (by norm_num)
  have p4 := hr 2
  have p5 := p3.scale 4000
  have p6 := p5.lift 2
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := p2.mul p7
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p10 := p9.mul p4
  have p11 := p10.scale 10000
  have p12 := p8.sub p11 (by decide +kernel)
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p14 := hr 1
  have p15 := p13.scale 100000
  have p16 := p15.lift 1
  have p17 := p16.sub p14 (by decide +kernel)
  have p18 := p12.mul p17
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 11 5 2.2 (by norm_num)
  have p20 := p19.mul p4
  have p21 := p20.mul p14
  have p22 := p21.scale 20000
  have p23 := p18.sub p22 (by decide +kernel)
  refine p23.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def region : Block 3 := ![⟨7000,12490⟩,⟨22000,50000⟩,⟨625,2500⟩]

def ledger : Tree 3 :=
  (.fork 1 36000
    (.fork 1 29000 (.leaf 82700) (.leaf 71800))
    (.fork 1 43000
      (.fork 1 39500 (.leaf 64100) (.fork 1 41250 (.leaf 60900) (.fork 1 42125 (.leaf 59500) (.leaf 58300))))
      (.fork 1 46500
        (.fork 1 44750 (.fork 1 43875 (.leaf 57100) (.leaf 56000)) (.fork 1 45625 (.leaf 54900) (.leaf 53800)))
        (.leaf 50400))))
def check (B : Block 3) (i : ℕ) : Bool :=
  decide (0 < i) && form0 i B && form1 i B && form2 i B && form3 i B && form4 i B

theorem accept : ledger.run check region = true := by decide +kernel

theorem sound (u : Fin 3 → ℝ) (B : Block 3) (i : ℕ)
    (h : Inside 100000 B u) (q : check B i = true) :
    ∃ b, Pays (u 2) (u 0) (u 1) b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨⟨⟨⟨p,r⟩,s⟩,t⟩,v⟩,x⟩ := q
  refine ⟨↑i*0.00001,?_,?_,?_,?_,?_,?_⟩
  · positivity
  · exact sub_nonneg.mp (form4_ok i _ _ h x)
  all_goals
    simp only [score,base,rest,value,gift,slope,span,div_eq_mul_inv,
      show (2:ℝ)⁻¹ = 0.5 by norm_num]
  · exact form0_ok i _ _ h r
  · exact form1_ok i _ _ h s
  · exact form2_ok i _ _ h t
  · exact form3_ok i _ _ h v

theorem uniform {z k d : ℝ} (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (lz : 0.07 ≤ z) (uz : z ≤ 0.1249) (lk : 0.22 ≤ k) (uk : k ≤ 0.5) :
    ∃ b, Pays d z k b := by
  have h : Inside 100000 region ![z,k,d] := by
    intro i
    fin_cases i <;> norm_num [region] <;> constructor <;> linarith
  exact Tree.good sound ledger h accept

end Chord.Prune

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}

def mix (a b c d v z : ℝ) := (a+b*z)*(1-v)+(c+d*z)*v

def cost (z k L R g H s m M Y q p t x o j v n f E u : ℝ) :=
  let C := 1+z-k
  let G := 1-0.4*z
  let N := 1+2*Y+j
  let B := (k-z)*(1-s*C)-(2*Y+j)*(z-0.24999*k)-s*q*q*R*C-m*L-M*H
  let A := k*(s*x*(2*(C-R*f)-(1+(R-1)*k)*x)-(s*x*G-Y-m)*u+v*(1-k-f)
      -(1-p)*(0.75001-0.5*u+o*(0.24999-0.5*u)))+n*f*(1-k-z-f)
  (f*N+t*k*(1-f))*(B+A+E*(N+m-s*(G-g*k*(1-x))))-
    p*k*(t*k*(1-f)*(1-u)+N*E)

def Pointwise (z k L R g H s m M Y q f : ℝ) : Prop :=
  ∃ p t x o j v n : ℝ, 0 ≤ p ∧ p ≤ t ∧ 0 < t ∧ t ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ j ∧ 0 ≤ v ∧ 0 ≤ n ∧ n ≤ M ∧
    0 ≤ (M-v)*k-n*f ∧ 0 ≤ 2*s*x*q*(2*s*x*q)-v*v*(1-k-f) ∧
    ∀ E u, 0 ≤ E → E ≤ L → E ≤ z-0.24999*k → 0 ≤ u → u ≤ 1 →
      0 ≤ cost z k L R g H s m M Y q p t x o j v n f E u

def Cover (z k L R g H : ℝ) : Prop :=
  ∃ s m M Y q, 0 ≤ s ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ q ∧ s ≤ 1+Y+m ∧
    ∀ f, 0 ≤ f → f ≤ 1 → Pointwise z k L R g H s m M Y q f

lemma choose_scale (nw : 0 ≤ w) (uw : w ≤ 1)
    (ne : 0 ≤ E) (ue : E ≤ L) (e' : E ≤ R) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ E = t*((1-w)*L+w*R) := by
  have b : E ≤ (1-w)*L+w*R := by
    linarith only [mul_le_mul_of_nonneg_left ue (sub_nonneg.mpr uw),
      mul_le_mul_of_nonneg_left e' nw]
  obtain ⟨t,⟨lo,hi⟩,e⟩ := Bits.affine_unit (And.intro ne b)
  exact ⟨t,lo,hi,by linarith⟩


def cv (x : ℕ) : ℝ := x*0.00001
def extend (B : Block 3) : Block 5 :=
  ![B 0,B 1,B 2,(0,100000),(0,100000)]

def check0 (offset toll testx al bl ar br slope award fee mult width surplus credit fine valx prize weight opt levy drive damp : ℕ) (B : Block 5) : Bool :=
  let b := 344
  let a0 := Pack.aff b 4 (B 2).1 (B 2).2
  let a1 := Pack.const 1
  let a2 := Pack.const 2
  let a3 := Pack.const offset
  let a4 := Pack.const 1
  let a5 := a3.times a4
  let a6 := a2.times a5
  let a7 := a1.times (Pack.const 100000)
  let a8 := a7.plus a6
  let a9 := Pack.const toll
  let a10 := a9.times a4
  let a11 := a8.plus a10
  let a12 := a0.times a11
  let a13 := Pack.const testx
  let a14 := a13.times a4
  let a15 := Pack.const al
  let a16 := a15.times a4
  let a17 := Pack.const bl
  let a18 := a17.times a4
  let a19 := Pack.aff b 16 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a16.times (Pack.const 100000)
  let a22 := a21.times (Pack.aff b 16 1 1)
  let a23 := a22.plus a20
  let a24 := Pack.aff b 80 (B 0).1 (B 0).2
  let a25 := a7.times (Pack.aff b 80 1 1)
  let a26 := a25.minus a24
  let a27 := a23.times a26
  let a28 := Pack.const ar
  let a29 := a28.times a4
  let a30 := Pack.const br
  let a31 := a30.times a4
  let a32 := a31.times a19
  let a33 := a29.times (Pack.const 100000)
  let a34 := a33.times (Pack.aff b 16 1 1)
  let a35 := a34.plus a32
  let a36 := a35.times a24
  let a37 := a27.plus a36
  let a38 := a14.times a37
  let a39 := a7.times (Pack.aff b 4 1 1)
  let a40 := a39.minus a0
  let a41 := a38.times a40
  let a42 := a12.times (Pack.const 1000000000000000)
  let a43 := a42.times (Pack.aff b 80 1 1)
  let a44 := a43.times (Pack.aff b 16 1 1)
  let a45 := a44.plus a41
  let a46 := a19.times (Pack.const 10000000000)
  let a47 := a46.times (Pack.aff b 80 1 1)
  let a48 := a37.minus a47
  let a49 := Pack.const slope
  let a50 := a49.times a4
  let a51 := a7.times (Pack.aff b 16 1 1)
  let a52 := a51.plus a19
  let a53 := a52.times (Pack.const 10000000000)
  let a54 := a53.times (Pack.aff b 80 1 1)
  let a55 := a54.minus a37
  let a56 := a50.times a55
  let a57 := a1.times (Pack.const 100000000000000000000)
  let a58 := a57.times (Pack.aff b 80 1 1)
  let a59 := a58.times (Pack.aff b 16 1 1)
  let a60 := a59.minus a56
  let a61 := a48.times a60
  let a62 := a6.plus a10
  let a63 := Pack.const 24999
  let a64 := a63.times a37
  let a65 := a19.times (Pack.const 1000000000000000)
  let a66 := a65.times (Pack.aff b 80 1 1)
  let a67 := a66.minus a64
  let a68 := a62.times a67
  let a69 := a68.times (Pack.const 10000000000)
  let a70 := a69.times (Pack.aff b 80 1 1)
  let a71 := a70.times (Pack.aff b 16 1 1)
  let a72 := a61.minus a71
  let a73 := Pack.const award
  let a74 := a73.times a4
  let a75 := a50.times a74
  let a76 := a75.times a74
  let a77 := Pack.const fee
  let a78 := a77.times a4
  let a79 := a76.times a78
  let a80 := a79.times a55
  let a81 := a80.times (Pack.aff b 80 1 1)
  let a82 := a81.times (Pack.aff b 16 1 1)
  let a83 := a72.minus a82
  let a84 := Pack.const mult
  let a85 := a84.times a4
  let a86 := Pack.const width
  let a87 := a86.times a4
  let a88 := Pack.const 19
  let a89 := a88.times a19
  let a90 := a89.times a19
  let a91 := a87.times (Pack.const 1000000)
  let a92 := a91.times (Pack.aff b 16 1 1)
  let a93 := a92.times (Pack.aff b 16 1 1)
  let a94 := a93.minus a90
  let a95 := a85.times a94
  let a96 := a95.times (Pack.const 10000000000000000000)
  let a97 := a96.times (Pack.aff b 80 1 1)
  let a98 := a97.times (Pack.aff b 80 1 1)
  let a99 := a83.minus a98
  let a100 := Pack.const surplus
  let a101 := a100.times a4
  let a102 := Pack.const credit
  let a103 := a102.times a4
  let a104 := Pack.const fine
  let a105 := a104.times a4
  let a106 := a105.times a19
  let a107 := a103.times (Pack.const 100000)
  let a108 := a107.times (Pack.aff b 16 1 1)
  let a109 := a108.minus a106
  let a110 := a101.times a109
  let a111 := a110.times (Pack.const 100000000000000000000)
  let a112 := a111.times (Pack.aff b 80 1 1)
  let a113 := a112.times (Pack.aff b 80 1 1)
  let a114 := a113.times (Pack.aff b 16 1 1)
  let a115 := a99.minus a114
  let a116 := Pack.const valx
  let a117 := a116.times a4
  let a118 := a50.times a117
  let a119 := a78.times a0
  let a120 := a55.times (Pack.aff b 4 1 1)
  let a121 := a119.times (Pack.const 100000)
  let a122 := a121.times (Pack.aff b 80 1 1)
  let a123 := a122.times (Pack.aff b 16 1 1)
  let a124 := a120.minus a123
  let a125 := a2.times a124
  let a126 := a78.minus a7
  let a127 := a126.times a37
  let a128 := a59.plus a127
  let a129 := a128.times a117
  let a130 := a125.times (Pack.const 10000000000)
  let a131 := a129.times (Pack.aff b 4 1 1)
  let a132 := a130.minus a131
  let a133 := a118.times a132
  let a134 := Pack.const 2
  let a135 := a134.times a19
  let a136 := a1.times (Pack.const 500000)
  let a137 := a136.times (Pack.aff b 16 1 1)
  let a138 := a137.minus a135
  let a139 := a118.times a138
  let a140 := a5.times (Pack.const 50000000000)
  let a141 := a140.times (Pack.aff b 16 1 1)
  let a142 := a139.minus a141
  let a143 := a85.times (Pack.const 50000000000)
  let a144 := a143.times (Pack.aff b 16 1 1)
  let a145 := a142.minus a144
  let a146 := Pack.aff b 1 (B 4).1 (B 4).2
  let a147 := a145.times a146
  let a148 := a133.times (Pack.aff b 1 1 1)
  let a149 := a147.times (Pack.const 200000000000000)
  let a150 := a149.times (Pack.aff b 80 1 1)
  let a151 := a150.times (Pack.aff b 4 1 1)
  let a152 := a148.minus a151
  let a153 := Pack.const prize
  let a154 := a153.times a4
  let a155 := a1.times (Pack.const 1000000000000000)
  let a156 := a155.times (Pack.aff b 80 1 1)
  let a157 := a156.times (Pack.aff b 16 1 1)
  let a158 := a157.minus a37
  let a159 := a158.times (Pack.aff b 4 1 1)
  let a160 := a0.times (Pack.const 10000000000)
  let a161 := a160.times (Pack.aff b 80 1 1)
  let a162 := a161.times (Pack.aff b 16 1 1)
  let a163 := a159.minus a162
  let a164 := a154.times a163
  let a165 := a164.times (Pack.const 1000000000000000)
  let a166 := a165.times (Pack.aff b 1 1 1)
  let a167 := a152.plus a166
  let a168 := Pack.const weight
  let a169 := a168.times a4
  let a170 := a7.minus a169
  let a171 := Pack.const 75001
  let a172 := Pack.const 1
  let a173 := a172.times a146
  let a174 := a171.times (Pack.const 2)
  let a175 := a174.times (Pack.aff b 1 1 1)
  let a176 := a175.minus a173
  let a177 := Pack.const opt
  let a178 := a177.times a4
  let a179 := a63.times (Pack.const 2)
  let a180 := a179.times (Pack.aff b 1 1 1)
  let a181 := a180.minus a173
  let a182 := a178.times a181
  let a183 := a176.times (Pack.const 100000)
  let a184 := a183.plus a182
  let a185 := a170.times a184
  let a186 := a185.times (Pack.const 50000000000000000000)
  let a187 := a186.times (Pack.aff b 80 1 1)
  let a188 := a187.times (Pack.aff b 16 1 1)
  let a189 := a188.times (Pack.aff b 4 1 1)
  let a190 := a167.minus a189
  let a191 := a37.times a190
  let a192 := Pack.const levy
  let a193 := a192.times a4
  let a194 := a193.times a0
  let a195 := a158.minus a47
  let a196 := a195.times (Pack.aff b 4 1 1)
  let a197 := a196.minus a162
  let a198 := a194.times a197
  let a199 := a191.times (Pack.aff b 4 1 1)
  let a200 := a198.times (Pack.const 10000000000000000000000000)
  let a201 := a200.times (Pack.aff b 80 1 1)
  let a202 := a201.times (Pack.aff b 16 1 1)
  let a203 := a202.times (Pack.aff b 1 1 1)
  let a204 := a199.plus a203
  let a205 := a115.times (Pack.const 1000000000000000)
  let a206 := a205.times (Pack.aff b 4 1 1)
  let a207 := a206.times (Pack.aff b 4 1 1)
  let a208 := a207.times (Pack.aff b 1 1 1)
  let a209 := a208.plus a204
  let a210 := Pack.aff b 2 (B 3).1 (B 3).2
  let a211 := Pack.const drive
  let a212 := a211.times a4
  let a213 := a7.minus a212
  let a214 := a213.times a94
  let a215 := a212.times a67
  let a216 := a214.times (Pack.const 1000000000)
  let a217 := a216.times (Pack.aff b 80 1 1)
  let a218 := a215.times (Pack.aff b 16 1 1)
  let a219 := a217.plus a218
  let a220 := a210.times a219
  let a221 := a11.plus a85
  let a222 := Pack.const damp
  let a223 := a222.times a4
  let a224 := a223.times a37
  let a225 := a7.minus a117
  let a226 := a224.times a225
  let a227 := a138.times (Pack.const 20000000000000000000)
  let a228 := a227.times (Pack.aff b 80 1 1)
  let a229 := a228.minus a226
  let a230 := a50.times a229
  let a231 := a221.times (Pack.const 10000000000000000000000000)
  let a232 := a231.times (Pack.aff b 80 1 1)
  let a233 := a232.times (Pack.aff b 16 1 1)
  let a234 := a233.minus a230
  let a235 := a220.times a234
  let a236 := a209.times (Pack.const 10000000000)
  let a237 := a236.times (Pack.aff b 16 1 1)
  let a238 := a237.times (Pack.aff b 2 1 1)
  let a239 := a235.times (Pack.aff b 4 1 1)
  let a240 := a239.times (Pack.aff b 4 1 1)
  let a241 := a240.times (Pack.aff b 1 1 1)
  let a242 := a238.plus a241
  let a243 := a45.times a242
  let a244 := a169.times a37
  let a245 := a7.times (Pack.aff b 1 1 1)
  let a246 := a245.minus a146
  let a247 := a41.times a246
  let a248 := a11.times a220
  let a249 := a247.times (Pack.const 100000)
  let a250 := a249.times (Pack.aff b 16 1 1)
  let a251 := a250.times (Pack.aff b 2 1 1)
  let a252 := a248.times (Pack.aff b 4 1 1)
  let a253 := a252.times (Pack.aff b 1 1 1)
  let a254 := a251.plus a253
  let a255 := a244.times a254
  let a256 := a255.times (Pack.const 1000000000000000000000000000000)
  let a257 := a256.times (Pack.aff b 80 1 1)
  let a258 := a257.times (Pack.aff b 16 1 1)
  let a259 := a258.times (Pack.aff b 4 1 1)
  let a260 := a259.times (Pack.aff b 4 1 1)
  let a261 := a243.minus a260
  Pack.pass b 320 a261

lemma check0_ok (offset toll testx al bl ar br slope award fee mult width surplus credit fine valx prize weight opt levy drive damp : ℕ) : Proves 5 100000 (check0 offset toll testx al bl ar br slope award fee mult width surplus credit fine valx prize weight opt levy drive damp) (fun u => 0 ≤ cost (u 1) (mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1)) (cv width-1.9*u 1*u 1) (cv fee) (cv damp) (cv credit-cv fine*u 1)
    (cv slope) (cv mult) (cv surplus) (cv offset) (cv award) (cv weight) (cv testx) (cv valx) (cv opt) (cv toll) (cv prize) (cv levy) (u 2)
    (u 3*((1-cv drive)*(cv width-1.9*u 1*u 1)+cv drive*(u 1-0.24999*(mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1))))) (u 4)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,16,4,2,1]
  let b := 344
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := hr 2
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) offset 1 (↑offset) (by simp)
  have p4 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := p2.mul p5
  have p7 := p1.scale 100000
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) toll 1 (↑toll) (by simp)
  have p10 := p9.mul p4
  have p11 := p8.add p10 (by decide +kernel)
  have p12 := p0.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) testx 1 (↑testx) (by simp)
  have p14 := p13.mul p4
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) al 1 (↑al) (by simp)
  have p16 := p15.mul p4
  have p17 := Cert.atom (x:=t) (s:=s) (b:=b) bl 1 (↑bl) (by simp)
  have p18 := p17.mul p4
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p16.scale 100000
  have p22 := p21.lift 1
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := hr 0
  have p25 := p7.lift 0
  have p26 := p25.sub p24 (by decide +kernel)
  have p27 := p23.mul p26
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) ar 1 (↑ar) (by simp)
  have p29 := p28.mul p4
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) br 1 (↑br) (by simp)
  have p31 := p30.mul p4
  have p32 := p31.mul p19
  have p33 := p29.scale 100000
  have p34 := p33.lift 1
  have p35 := p34.add p32 (by decide +kernel)
  have p36 := p35.mul p24
  have p37 := p27.add p36 (by decide +kernel)
  have p38 := p14.mul p37
  have p39 := p7.lift 2
  have p40 := p39.sub p0 (by decide +kernel)
  have p41 := p38.mul p40
  have p42 := p12.scale 1000000000000000
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p44.add p41 (by decide +kernel)
  have p46 := p19.scale 10000000000
  have p47 := p46.lift 0
  have p48 := p37.sub p47 (by decide +kernel)
  have p49 := Cert.atom (x:=t) (s:=s) (b:=b) slope 1 (↑slope) (by simp)
  have p50 := p49.mul p4
  have p51 := p7.lift 1
  have p52 := p51.add p19 (by decide +kernel)
  have p53 := p52.scale 10000000000
  have p54 := p53.lift 0
  have p55 := p54.sub p37 (by decide +kernel)
  have p56 := p50.mul p55
  have p57 := p1.scale 100000000000000000000
  have p58 := p57.lift 0
  have p59 := p58.lift 1
  have p60 := p59.sub p56 (by decide +kernel)
  have p61 := p48.mul p60
  have p62 := p6.add p10 (by decide +kernel)
  have p63 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p64 := p63.mul p37
  have p65 := p19.scale 1000000000000000
  have p66 := p65.lift 0
  have p67 := p66.sub p64 (by decide +kernel)
  have p68 := p62.mul p67
  have p69 := p68.scale 10000000000
  have p70 := p69.lift 0
  have p71 := p70.lift 1
  have p72 := p61.sub p71 (by decide +kernel)
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) award 1 (↑award) (by simp)
  have p74 := p73.mul p4
  have p75 := p50.mul p74
  have p76 := p75.mul p74
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) fee 1 (↑fee) (by simp)
  have p78 := p77.mul p4
  have p79 := p76.mul p78
  have p80 := p79.mul p55
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p72.sub p82 (by decide +kernel)
  have p84 := Cert.atom (x:=t) (s:=s) (b:=b) mult 1 (↑mult) (by simp)
  have p85 := p84.mul p4
  have p86 := Cert.atom (x:=t) (s:=s) (b:=b) width 1 (↑width) (by simp)
  have p87 := p86.mul p4
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p89 := p88.mul p19
  have p90 := p89.mul p19
  have p91 := p87.scale 1000000
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.sub p90 (by decide +kernel)
  have p95 := p85.mul p94
  have p96 := p95.scale 10000000000000000000
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p83.sub p98 (by decide +kernel)
  have p100 := Cert.atom (x:=t) (s:=s) (b:=b) surplus 1 (↑surplus) (by simp)
  have p101 := p100.mul p4
  have p102 := Cert.atom (x:=t) (s:=s) (b:=b) credit 1 (↑credit) (by simp)
  have p103 := p102.mul p4
  have p104 := Cert.atom (x:=t) (s:=s) (b:=b) fine 1 (↑fine) (by simp)
  have p105 := p104.mul p4
  have p106 := p105.mul p19
  have p107 := p103.scale 100000
  have p108 := p107.lift 1
  have p109 := p108.sub p106 (by decide +kernel)
  have p110 := p101.mul p109
  have p111 := p110.scale 100000000000000000000
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p99.sub p114 (by decide +kernel)
  have p116 := Cert.atom (x:=t) (s:=s) (b:=b) valx 1 (↑valx) (by simp)
  have p117 := p116.mul p4
  have p118 := p50.mul p117
  have p119 := p78.mul p0
  have p120 := p55.lift 2
  have p121 := p119.scale 100000
  have p122 := p121.lift 0
  have p123 := p122.lift 1
  have p124 := p120.sub p123 (by decide +kernel)
  have p125 := p2.mul p124
  have p126 := p78.sub p7 (by decide +kernel)
  have p127 := p126.mul p37
  have p128 := p59.add p127 (by decide +kernel)
  have p129 := p128.mul p117
  have p130 := p125.scale 10000000000
  have p131 := p129.lift 2
  have p132 := p130.sub p131 (by decide +kernel)
  have p133 := p118.mul p132
  have p134 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p135 := p134.mul p19
  have p136 := p1.scale 500000
  have p137 := p136.lift 1
  have p138 := p137.sub p135 (by decide +kernel)
  have p139 := p118.mul p138
  have p140 := p5.scale 50000000000
  have p141 := p140.lift 1
  have p142 := p139.sub p141 (by decide +kernel)
  have p143 := p85.scale 50000000000
  have p144 := p143.lift 1
  have p145 := p142.sub p144 (by decide +kernel)
  have p146 := hr 4
  have p147 := p145.mul p146
  have p148 := p133.lift 4
  have p149 := p147.scale 200000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 2
  have p152 := p148.sub p151 (by decide +kernel)
  have p153 := Cert.atom (x:=t) (s:=s) (b:=b) prize 1 (↑prize) (by simp)
  have p154 := p153.mul p4
  have p155 := p1.scale 1000000000000000
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.sub p37 (by decide +kernel)
  have p159 := p158.lift 2
  have p160 := p0.scale 10000000000
  have p161 := p160.lift 0
  have p162 := p161.lift 1
  have p163 := p159.sub p162 (by decide +kernel)
  have p164 := p154.mul p163
  have p165 := p164.scale 1000000000000000
  have p166 := p165.lift 4
  have p167 := p152.add p166 (by decide +kernel)
  have p168 := Cert.atom (x:=t) (s:=s) (b:=b) weight 1 (↑weight) (by simp)
  have p169 := p168.mul p4
  have p170 := p7.sub p169 (by decide +kernel)
  have p171 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p172 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p173 := p172.mul p146
  have p174 := p171.scale 2
  have p175 := p174.lift 4
  have p176 := p175.sub p173 (by decide +kernel)
  have p177 := Cert.atom (x:=t) (s:=s) (b:=b) opt 1 (↑opt) (by simp)
  have p178 := p177.mul p4
  have p179 := p63.scale 2
  have p180 := p179.lift 4
  have p181 := p180.sub p173 (by decide +kernel)
  have p182 := p178.mul p181
  have p183 := p176.scale 100000
  have p184 := p183.add p182 (by decide +kernel)
  have p185 := p170.mul p184
  have p186 := p185.scale 50000000000000000000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p167.sub p189 (by decide +kernel)
  have p191 := p37.mul p190
  have p192 := Cert.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p193 := p192.mul p4
  have p194 := p193.mul p0
  have p195 := p158.sub p47 (by decide +kernel)
  have p196 := p195.lift 2
  have p197 := p196.sub p162 (by decide +kernel)
  have p198 := p194.mul p197
  have p199 := p191.lift 2
  have p200 := p198.scale 10000000000000000000000000
  have p201 := p200.lift 0
  have p202 := p201.lift 1
  have p203 := p202.lift 4
  have p204 := p199.add p203 (by decide +kernel)
  have p205 := p115.scale 1000000000000000
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 4
  have p209 := p208.add p204 (by decide +kernel)
  have p210 := hr 3
  have p211 := Cert.atom (x:=t) (s:=s) (b:=b) drive 1 (↑drive) (by simp)
  have p212 := p211.mul p4
  have p213 := p7.sub p212 (by decide +kernel)
  have p214 := p213.mul p94
  have p215 := p212.mul p67
  have p216 := p214.scale 1000000000
  have p217 := p216.lift 0
  have p218 := p215.lift 1
  have p219 := p217.add p218 (by decide +kernel)
  have p220 := p210.mul p219
  have p221 := p11.add p85 (by decide +kernel)
  have p222 := Cert.atom (x:=t) (s:=s) (b:=b) damp 1 (↑damp) (by simp)
  have p223 := p222.mul p4
  have p224 := p223.mul p37
  have p225 := p7.sub p117 (by decide +kernel)
  have p226 := p224.mul p225
  have p227 := p138.scale 20000000000000000000
  have p228 := p227.lift 0
  have p229 := p228.sub p226 (by decide +kernel)
  have p230 := p50.mul p229
  have p231 := p221.scale 10000000000000000000000000
  have p232 := p231.lift 0
  have p233 := p232.lift 1
  have p234 := p233.sub p230 (by decide +kernel)
  have p235 := p220.mul p234
  have p236 := p209.scale 10000000000
  have p237 := p236.lift 1
  have p238 := p237.lift 3
  have p239 := p235.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 4
  have p242 := p238.add p241 (by decide +kernel)
  have p243 := p45.mul p242
  have p244 := p169.mul p37
  have p245 := p7.lift 4
  have p246 := p245.sub p146 (by decide +kernel)
  have p247 := p41.mul p246
  have p248 := p11.mul p220
  have p249 := p247.scale 100000
  have p250 := p249.lift 1
  have p251 := p250.lift 3
  have p252 := p248.lift 2
  have p253 := p252.lift 4
  have p254 := p251.add p253 (by decide +kernel)
  have p255 := p244.mul p254
  have p256 := p255.scale 1000000000000000000000000000000
  have p257 := p256.lift 0
  have p258 := p257.lift 1
  have p259 := p258.lift 2
  have p260 := p259.lift 2
  have p261 := p243.sub p260 (by decide +kernel)
  refine p261.yes (m:=320) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check1 (surplus prize al bl ar br levy : ℕ) (B : Block 5) : Bool :=
  let b := 84
  let a0 := Pack.const surplus
  let a1 := Pack.const 1
  let a2 := a0.times a1
  let a3 := Pack.const prize
  let a4 := a3.times a1
  let a5 := a2.minus a4
  let a6 := Pack.const al
  let a7 := a6.times a1
  let a8 := Pack.const bl
  let a9 := a8.times a1
  let a10 := Pack.aff b 2 (B 1).1 (B 1).2
  let a11 := a9.times a10
  let a12 := a7.times (Pack.const 100000)
  let a13 := a12.times (Pack.aff b 2 1 1)
  let a14 := a13.plus a11
  let a15 := Pack.const 1
  let a16 := Pack.aff b 4 (B 0).1 (B 0).2
  let a17 := a15.times (Pack.const 100000)
  let a18 := a17.times (Pack.aff b 4 1 1)
  let a19 := a18.minus a16
  let a20 := a14.times a19
  let a21 := Pack.const ar
  let a22 := a21.times a1
  let a23 := Pack.const br
  let a24 := a23.times a1
  let a25 := a24.times a10
  let a26 := a22.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 2 1 1)
  let a28 := a27.plus a25
  let a29 := a28.times a16
  let a30 := a20.plus a29
  let a31 := a5.times a30
  let a32 := Pack.const levy
  let a33 := a32.times a1
  let a34 := Pack.aff b 1 (B 2).1 (B 2).2
  let a35 := a33.times a34
  let a36 := a31.times (Pack.aff b 1 1 1)
  let a37 := a35.times (Pack.const 10000000000)
  let a38 := a37.times (Pack.aff b 4 1 1)
  let a39 := a38.times (Pack.aff b 2 1 1)
  let a40 := a36.minus a39
  Pack.pass b 8 a40

lemma check1_ok (surplus prize al bl ar br levy : ℕ) : Proves 5 100000 (check1 surplus prize al bl ar br levy) (fun u => 0 ≤ (cv surplus-cv prize)*(mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1))-cv levy*u 2) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![4,2,1,1,1]
  let b := 84
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) surplus 1 (↑surplus) (by simp)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p2 := p0.mul p1
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) prize 1 (↑prize) (by simp)
  have p4 := p3.mul p1
  have p5 := p2.sub p4 (by decide +kernel)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) al 1 (↑al) (by simp)
  have p7 := p6.mul p1
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) bl 1 (↑bl) (by simp)
  have p9 := p8.mul p1
  have p10 := hr 1
  have p11 := p9.mul p10
  have p12 := p7.scale 100000
  have p13 := p12.lift 1
  have p14 := p13.add p11 (by decide +kernel)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p16 := hr 0
  have p17 := p15.scale 100000
  have p18 := p17.lift 0
  have p19 := p18.sub p16 (by decide +kernel)
  have p20 := p14.mul p19
  have p21 := Cert.atom (x:=t) (s:=s) (b:=b) ar 1 (↑ar) (by simp)
  have p22 := p21.mul p1
  have p23 := Cert.atom (x:=t) (s:=s) (b:=b) br 1 (↑br) (by simp)
  have p24 := p23.mul p1
  have p25 := p24.mul p10
  have p26 := p22.scale 100000
  have p27 := p26.lift 1
  have p28 := p27.add p25 (by decide +kernel)
  have p29 := p28.mul p16
  have p30 := p20.add p29 (by decide +kernel)
  have p31 := p5.mul p30
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p33 := p32.mul p1
  have p34 := hr 2
  have p35 := p33.mul p34
  have p36 := p31.lift 2
  have p37 := p35.scale 10000000000
  have p38 := p37.lift 0
  have p39 := p38.lift 1
  have p40 := p36.sub p39 (by decide +kernel)
  refine p40.yes (m:=8) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check2 (slope valx award prize al bl ar br : ℕ) (B : Block 5) : Bool :=
  let b := 123
  let a0 := Pack.const 2
  let a1 := Pack.const slope
  let a2 := Pack.const 1
  let a3 := a1.times a2
  let a4 := a0.times a3
  let a5 := Pack.const valx
  let a6 := a5.times a2
  let a7 := a4.times a6
  let a8 := Pack.const award
  let a9 := a8.times a2
  let a10 := a7.times a9
  let a11 := a10.times a10
  let a12 := Pack.const prize
  let a13 := a12.times a2
  let a14 := a13.times a13
  let a15 := Pack.const 1
  let a16 := Pack.const al
  let a17 := a16.times a2
  let a18 := Pack.const bl
  let a19 := a18.times a2
  let a20 := Pack.aff b 2 (B 1).1 (B 1).2
  let a21 := a19.times a20
  let a22 := a17.times (Pack.const 100000)
  let a23 := a22.times (Pack.aff b 2 1 1)
  let a24 := a23.plus a21
  let a25 := Pack.aff b 4 (B 0).1 (B 0).2
  let a26 := a15.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 4 1 1)
  let a28 := a27.minus a25
  let a29 := a24.times a28
  let a30 := Pack.const ar
  let a31 := a30.times a2
  let a32 := Pack.const br
  let a33 := a32.times a2
  let a34 := a33.times a20
  let a35 := a31.times (Pack.const 100000)
  let a36 := a35.times (Pack.aff b 2 1 1)
  let a37 := a36.plus a34
  let a38 := a37.times a25
  let a39 := a29.plus a38
  let a40 := a15.times (Pack.const 1000000000000000)
  let a41 := a40.times (Pack.aff b 4 1 1)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a42.minus a39
  let a44 := Pack.aff b 1 (B 2).1 (B 2).2
  let a45 := a43.times (Pack.aff b 1 1 1)
  let a46 := a44.times (Pack.const 10000000000)
  let a47 := a46.times (Pack.aff b 4 1 1)
  let a48 := a47.times (Pack.aff b 2 1 1)
  let a49 := a45.minus a48
  let a50 := a14.times a49
  let a51 := a11.times (Pack.aff b 4 1 1)
  let a52 := a51.times (Pack.aff b 2 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a50.times (Pack.const 100000)
  let a55 := a53.minus a54
  Pack.pass b 8 a55

lemma check2_ok (slope valx award prize al bl ar br : ℕ) : Proves 5 100000 (check2 slope valx award prize al bl ar br) (fun u => 0 ≤ 2*cv slope*cv valx*cv award*(2*cv slope*cv valx*cv award)-cv prize*cv prize*(1-(mix (cv al) (cv bl) (cv ar) (cv br) (u 0) (u 1))-u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![4,2,1,1,1]
  let b := 123
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) slope 1 (↑slope) (by simp)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p3 := p1.mul p2
  have p4 := p0.mul p3
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) valx 1 (↑valx) (by simp)
  have p6 := p5.mul p2
  have p7 := p4.mul p6
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) award 1 (↑award) (by simp)
  have p9 := p8.mul p2
  have p10 := p7.mul p9
  have p11 := p10.mul p10
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) prize 1 (↑prize) (by simp)
  have p13 := p12.mul p2
  have p14 := p13.mul p13
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p16 := Cert.atom (x:=t) (s:=s) (b:=b) al 1 (↑al) (by simp)
  have p17 := p16.mul p2
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) bl 1 (↑bl) (by simp)
  have p19 := p18.mul p2
  have p20 := hr 1
  have p21 := p19.mul p20
  have p22 := p17.scale 100000
  have p23 := p22.lift 1
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := hr 0
  have p26 := p15.scale 100000
  have p27 := p26.lift 0
  have p28 := p27.sub p25 (by decide +kernel)
  have p29 := p24.mul p28
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) ar 1 (↑ar) (by simp)
  have p31 := p30.mul p2
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) br 1 (↑br) (by simp)
  have p33 := p32.mul p2
  have p34 := p33.mul p20
  have p35 := p31.scale 100000
  have p36 := p35.lift 1
  have p37 := p36.add p34 (by decide +kernel)
  have p38 := p37.mul p25
  have p39 := p29.add p38 (by decide +kernel)
  have p40 := p15.scale 1000000000000000
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p42.sub p39 (by decide +kernel)
  have p44 := hr 2
  have p45 := p43.lift 2
  have p46 := p44.scale 10000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p45.sub p48 (by decide +kernel)
  have p50 := p14.mul p49
  have p51 := p11.lift 0
  have p52 := p51.lift 1
  have p53 := p52.lift 2
  have p54 := p50.scale 100000
  have p55 := p53.sub p54 (by decide +kernel)
  refine p55.yes (m:=8) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Range where
  al : ℕ
  bl : ℕ
  ar : ℕ
  br : ℕ
  fee : ℕ
  damp : ℕ
  width : ℕ
  credit : ℕ
  fine : ℕ
  slope : ℕ
  mult : ℕ
  surplus : ℕ
  offset : ℕ
  award : ℕ

structure Move where
  weight : ℕ
  testx : ℕ
  valx : ℕ
  opt : ℕ
  toll : ℕ
  drive : ℕ
  prize : ℕ
  levy : ℕ

def Range.ck0 (r : Range) (g : Move) (B : Block 3) :=
  check0 r.offset g.toll g.testx r.al r.bl r.ar r.br r.slope r.award r.fee r.mult r.width r.surplus r.credit r.fine g.valx g.prize g.weight g.opt g.levy g.drive r.damp (extend B)


def Range.ck1 (r : Range) (g : Move) (B : Block 3) :=
  check1 r.surplus g.prize r.al r.bl r.ar r.br g.levy (extend B)


def Range.ck2 (r : Range) (g : Move) (B : Block 3) :=
  check2 r.slope g.valx r.award g.prize r.al r.bl r.ar r.br (extend B)


lemma extend_in {B : Block 3} {y : Fin 3 → ℝ} (d : Inside 100000 B y)
    (ne : 0 ≤ E) (ue : E ≤ 1) (nu : 0 ≤ u) (uu : u ≤ 1) :
    Inside 100000 (extend B) ![y 0,y 1,y 2,E,u] := by
  intro i
  fin_cases i
  · exact d 0
  · exact d 1
  · exact d 2
  all_goals norm_num [extend] <;> constructor <;> linarith

def Range.accept (r : Range) (p : ℕ → Move) (B : Block 3) (i : ℕ) :=
  let g := p i
  decide (g.weight ≤ g.testx ∧ 0 < g.testx ∧ g.testx ≤ 100000 ∧ g.valx ≤ 100000 ∧
    g.opt ≤ 100000 ∧ g.drive ≤ 100000 ∧ g.levy ≤ r.surplus) &&
    r.ck0 g B && r.ck1 g B && r.ck2 g B

lemma cv_pos {a : ℕ} (h : 0 < a) : 0 < cv a := by unfold cv; positivity
lemma cv_n (a : ℕ) : 0 ≤ cv a := by unfold cv; positivity
lemma cv_m {a b : ℕ} (h : a ≤ b) : cv a ≤ cv b :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num)
lemma cv_u {a : ℕ} (h : a ≤ 100000) : cv a ≤ 1 :=
  (cv_m h).trans_eq (by norm_num [cv])

def Range.goal (r : Range) (v z f : ℝ) :=
  Pointwise z (mix (cv r.al) (cv r.bl) (cv r.ar) (cv r.br) v z)
    (cv r.width-1.9*z*z) (cv r.fee) (cv r.damp) (cv r.credit-cv r.fine*z)
    (cv r.slope) (cv r.mult) (cv r.surplus) (cv r.offset) (cv r.award) f

lemma Range.sound (r : Range) (p : ℕ → Move) (y : Fin 3 → ℝ) (B : Block 3) (i : ℕ)
    (h : Inside 100000 B y) (t : r.accept p B i = true) : r.goal (y 0) (y 1) (y 2) := by
  let g := p i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨w0,w1,w2,w3,w4,w5,w6⟩,h0⟩,h1⟩,h2⟩ := t
  have d := extend_in h le_rfl zero_le_one le_rfl zero_le_one
  refine ⟨cv g.weight,cv g.testx,cv g.valx,cv g.opt,cv g.toll,cv g.prize,cv g.levy,
    cv_n _,cv_m w0,cv_pos w1,cv_u w2,cv_n _,cv_u w3,cv_n _,cv_u w4,
    cv_n _,cv_n _,cv_n _,cv_m w6,?_,?_,?_⟩
  · exact check1_ok r.surplus g.prize r.al r.bl r.ar r.br g.levy _ _ d h1
  · exact check2_ok r.slope g.valx r.award g.prize r.al r.bl r.ar r.br _ _ d h2
  intro E u ne ue u' nu uu
  obtain ⟨b,nb,ub,e⟩ := choose_scale (cv_n g.drive) (cv_u w5) ne ue u'
  rw [e]
  exact check0_ok r.offset g.toll g.testx r.al r.bl r.ar r.br r.slope r.award
    r.fee r.mult r.width r.surplus r.credit r.fine g.valx g.prize g.weight g.opt g.levy
    g.drive r.damp _ _ (extend_in h nb ub nu uu) h0


def box (l h a b : ℕ) : Block 3 := ![(l,h),(a,b),(0,100000)]

lemma Range.covers (r : Range) (p : ℕ → Move) (t : Tree 3) (l h a b : ℕ)
    (m : r.slope ≤ 100000+r.offset+r.mult)
    (ok : t.run (r.accept p) (box l h a b) = true)
    (lv : cv l ≤ v) (hv : v ≤ cv h) (lz : cv a ≤ z) (hz : z ≤ cv b) :
    Cover z (mix (cv r.al) (cv r.bl) (cv r.ar) (cv r.br) v z)
      (cv r.width-1.9*z*z) (cv r.fee) (cv r.damp) (cv r.credit-cv r.fine*z) := by
  refine ⟨cv r.slope,cv r.mult,cv r.surplus,cv r.offset,cv r.award,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_,?_⟩
  · refine (cv_m m).trans ?_
    unfold cv
    push_cast
    linarith
  intro f nf uf
  have w : Inside 100000 (box l h a b) ![v,z,f] := by
    unfold cv at lv hv lz hz
    intro i
    fin_cases i <;> norm_num [box] <;> constructor <;> linarith
  exact Tree.good (P:=fun y => r.goal (y 0) (y 1) (y 2)) (r.sound p) t w ok

end Cascade

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}

def lower1Rule : Range := ⟨0,135000,0,400100,101460,65000,2800,105000,0,84833,7093,0,0,0⟩

def lower1Choice : ℕ → Move
  | 0 => ⟨0,100000,73333,7747,0,0,0,0⟩
  | 1 => ⟨2696,2696,70000,4467,0,0,0,0⟩
  | 2 => ⟨6357,6357,66667,1631,0,0,0,0⟩
  | 3 => ⟨20000,20000,70000,1890,0,0,0,0⟩
  | 4 => ⟨24296,24296,66667,425,0,0,0,0⟩
  | 5 => ⟨40000,40000,66667,0,0,0,0,0⟩
  | 6 => ⟨60000,60000,66667,0,0,0,0,0⟩
  | 7 => ⟨87879,87879,56667,0,0,0,0,0⟩
  | 8 => ⟨100000,100000,30000,100000,0,0,0,0⟩
  | 9 => ⟨100000,100000,10000,0,0,0,0,0⟩
  | _ => ⟨100000,100000,5146,0,0,0,0,0⟩

def lower1Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.leaf 2))
            (.fork 2 4687 (.leaf 3) (.leaf 4)))
          (.fork 2 9375 (.leaf 5) (.leaf 6)))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))

theorem lower1Run : lower1Tree.run (lower1Rule.accept lower1Choice) (box 0 50000 5000 7000) = true := by
  decide +kernel

def lower2Rule : Range := ⟨0,135000,0,400100,101460,65000,2800,105000,0,91253,14249,0,9289,0⟩

def lower2Choice : ℕ → Move
  | 0 => ⟨0,100000,78374,0,0,0,0,0⟩
  | 1 => ⟨5171,5171,79982,0,20000,100000,0,0⟩
  | 2 => ⟨12192,12192,77993,0,20000,100000,0,0⟩
  | 3 => ⟨24387,24387,75615,0,20000,100000,0,0⟩
  | 4 => ⟨60000,60000,72459,0,60000,0,0,0⟩
  | 5 => ⟨100000,100000,60000,0,60000,0,0,0⟩
  | 6 => ⟨100000,100000,40000,100000,20000,0,0,0⟩
  | _ => ⟨100000,100000,12276,0,0,0,0,0⟩

def lower2Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125 (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
          (.leaf 4))
        (.leaf 5))
      (.leaf 6))
    (.leaf 7))

theorem lower2Run : lower2Tree.run (lower2Rule.accept lower2Choice) (box 50000 100000 5000 7000) = true := by
  decide +kernel

theorem lower (nv : 0 ≤ v) (uv : v ≤ 1) (lz : 0.05 ≤ z) (uz : z ≤ 0.07) :
    Cover z (mix 0 1.35 0 4.001 v z) (0.028-1.9*z*z) 1.0146 0.65 (1.05-0*z) := by
  rcases le_total v 0.5 with e0|e0
  · have ans := Range.covers (v:=v) (z:=z) lower1Rule lower1Choice lower1Tree 0 50000 5000 7000
      (by decide +kernel) lower1Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
    norm_num [lower1Rule,cv] at ans ⊢
    exact ans
  · have ans := Range.covers (v:=v) (z:=z) lower2Rule lower2Choice lower2Tree 50000 100000 5000 7000
      (by decide +kernel) lower2Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
    norm_num [lower2Rule,cv] at ans ⊢
    exact ans

def edge1Rule : Range := ⟨0,135000,22000,0,101460,65000,2800,105000,0,84347,11539,0,0,0⟩

def edge1Choice : ℕ → Move
  | 0 => ⟨0,100000,76667,730,0,0,0,0⟩
  | 1 => ⟨7292,7292,73333,0,0,0,0,0⟩
  | 2 => ⟨17193,17193,73333,462,0,0,0,0⟩
  | 3 => ⟨33777,33777,70000,0,0,0,0,0⟩
  | 4 => ⟨47287,47287,70000,0,0,0,0,0⟩
  | 5 => ⟨67553,67553,66667,0,0,0,0,0⟩
  | 6 => ⟨100000,100000,65012,0,0,0,0,0⟩
  | 7 => ⟨100000,100000,46667,0,0,0,0,0⟩
  | 8 => ⟨100000,100000,33333,100000,0,0,0,0⟩
  | 9 => ⟨100000,100000,16667,0,0,0,0,0⟩
  | _ => ⟨100000,100000,7229,0,0,0,0,0⟩

def edge1Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125 (.fork 2 1562 (.leaf 0) (.leaf 1)) (.leaf 2))
          (.fork 2 9375 (.leaf 3) (.leaf 4)))
        (.fork 2 18750 (.leaf 5) (.leaf 6)))
      (.fork 2 37500 (.leaf 7) (.leaf 8)))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))

theorem edge1Run : edge1Tree.run (edge1Rule.accept edge1Choice) (box 0 100000 7000 11500) = true := by
  decide +kernel

theorem edge (nv : 0 ≤ v) (uv : v ≤ 1) (lz : 0.07 ≤ z) (uz : z ≤ 0.115) :
    Cover z (mix 0 1.35 0.22 0 v z) (0.028-1.9*z*z) 1.0146 0.65 (1.05-0*z) := by
  have ans := Range.covers (v:=v) (z:=z) edge1Rule edge1Choice edge1Tree 0 100000 7000 11500
    (by decide +kernel) edge1Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
    (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
  norm_num [edge1Rule,cv] at ans ⊢
  exact ans

def peak1Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,94256,0,4047,19210,2354⟩

def peak1Choice : ℕ → Move
  | 0 => ⟨0,100000,75902,143,0,0,3813,4047⟩
  | 1 => ⟨3632,3632,75110,140,0,0,3792,3591⟩
  | 2 => ⟨6054,6054,74317,0,0,0,3772,2582⟩
  | 3 => ⟨9993,9993,74324,241,0,100000,3791,1802⟩
  | 4 => ⟨14277,14277,73135,167,0,100000,3750,1394⟩
  | 5 => ⟨23561,23561,72350,0,0,100000,3749,1048⟩
  | 6 => ⟨39677,39677,69172,0,20000,0,3623,994⟩
  | 7 => ⟨90000,90000,70001,0,60000,100000,3749,524⟩
  | 8 => ⟨100000,100000,53333,0,60000,0,2924,988⟩
  | 9 => ⟨100000,100000,33333,0,20000,0,2031,887⟩
  | 10 => ⟨100000,100000,22427,0,0,0,1880,762⟩
  | 11 => ⟨100000,100000,15344,0,0,0,0,0⟩
  | _ => ⟨100000,100000,10000,0,0,0,0,0⟩

def peak1Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.fork 2 2343 (.leaf 2) (.leaf 3)))
            (.fork 2 4687 (.leaf 4) (.leaf 5)))
          (.fork 2 9375 (.leaf 6) (.leaf 7)))
        (.leaf 8))
      (.leaf 9))
    (.fork 2 75000 (.fork 2 62500 (.leaf 10) (.leaf 11)) (.leaf 12)))

theorem peak1Run : peak1Tree.run (peak1Rule.accept peak1Choice) (box 0 50000 7000 7900) = true := by
  decide +kernel

def peak2Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,88450,5821,8593,12587,4382⟩

def peak2Choice : ℕ → Move
  | 0 => ⟨0,100000,80000,232,0,0,7021,8593⟩
  | 1 => ⟨711,711,79827,305,0,0,7015,8593⟩
  | 2 => ⟨1424,1424,79530,166,0,0,6997,8593⟩
  | 3 => ⟨2798,2798,79134,0,0,0,6980,8593⟩
  | 4 => ⟨4618,4618,78738,0,0,0,6963,8593⟩
  | 5 => ⟨6598,6598,78143,0,0,0,6928,8593⟩
  | 6 => ⟨9239,9239,78150,107,0,0,6964,8593⟩
  | 7 => ⟨11880,11880,77357,0,0,0,6929,8593⟩
  | 8 => ⟨14520,14520,76667,0,0,0,6904,7927⟩
  | 9 => ⟨17159,17159,76667,0,0,0,6940,6650⟩
  | 10 => ⟨30000,30000,76579,0,20000,0,6970,5712⟩
  | 11 => ⟨38918,38918,76190,0,20000,0,6972,4565⟩
  | 12 => ⟨47566,47566,75405,0,20000,0,6977,3792⟩
  | 13 => ⟨90000,90000,75427,0,60000,0,7058,2701⟩
  | 14 => ⟨100000,100000,58700,0,60000,0,5622,2614⟩
  | 15 => ⟨100000,100000,36667,0,20000,0,3904,2063⟩
  | 16 => ⟨100000,100000,23053,0,0,0,3377,1836⟩
  | 17 => ⟨100000,100000,18341,0,0,0,3611,0⟩
  | 18 => ⟨100000,100000,16667,0,0,0,0,0⟩
  | _ => ⟨100000,100000,10000,0,0,0,0,0⟩

def peak2Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781
                (.fork 2 390 (.fork 2 195 (.leaf 0) (.leaf 1)) (.leaf 2))
                (.fork 2 1171 (.leaf 3) (.leaf 4)))
              (.fork 2 2343 (.leaf 5) (.leaf 6)))
            (.fork 2 4687 (.fork 2 3906 (.leaf 7) (.leaf 8)) (.fork 2 5468 (.leaf 9) (.leaf 10))))
          (.fork 2 9375 (.fork 2 7812 (.leaf 11) (.leaf 12)) (.leaf 13)))
        (.leaf 14))
      (.leaf 15))
    (.fork 2 75000 (.fork 2 62500 (.leaf 16) (.fork 2 68750 (.leaf 17) (.leaf 18))) (.leaf 19)))

theorem peak2Run : peak2Tree.run (peak2Rule.accept peak2Choice) (box 0 25000 7900 8800) = true := by
  decide +kernel

def peak3Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,91913,1641,9261,20942,4649⟩

def peak3Choice : ℕ → Move
  | 0 => ⟨0,100000,81173,0,0,0,7978,9261⟩
  | 1 => ⟨719,719,80975,0,0,0,7969,9261⟩
  | 2 => ⟨1696,1696,80678,0,0,0,7950,9261⟩
  | 3 => ⟨3333,3333,80282,0,0,0,7932,9261⟩
  | 4 => ⟨4666,4666,80685,0,0,0,7992,9261⟩
  | 5 => ⟨6667,6667,80091,0,0,0,7954,9261⟩
  | 6 => ⟨10000,10000,79298,0,0,0,7917,9261⟩
  | 7 => ⟨14151,14151,77705,0,0,100000,7800,9127⟩
  | 8 => ⟨17295,17295,76913,0,0,100000,7763,7799⟩
  | 9 => ⟨20000,20000,76667,0,0,0,7780,6609⟩
  | 10 => ⟨30000,30000,76927,0,20000,0,7850,5508⟩
  | 11 => ⟨33361,33361,75738,0,20000,0,7772,4651⟩
  | 12 => ⟨66785,66785,76553,0,60000,0,7946,3422⟩
  | 13 => ⟨100000,100000,73375,0,130000,0,7705,3037⟩
  | 14 => ⟨100000,100000,61448,0,60000,0,6610,2587⟩
  | 15 => ⟨100000,100000,36667,0,20000,0,4405,2369⟩
  | 16 => ⟨100000,100000,21001,0,0,0,3547,2230⟩
  | 17 => ⟨100000,100000,16289,0,0,0,3846,0⟩
  | 18 => ⟨100000,100000,13947,0,0,0,0,0⟩
  | _ => ⟨100000,100000,7200,0,0,0,0,0⟩

def peak3Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781
                (.fork 2 390 (.fork 2 195 (.leaf 0) (.leaf 1)) (.leaf 2))
                (.fork 2 1171 (.leaf 3) (.leaf 4)))
              (.fork 2 2343 (.leaf 5) (.leaf 6)))
            (.fork 2 4687 (.fork 2 3906 (.leaf 7) (.leaf 8)) (.fork 2 5468 (.leaf 9) (.leaf 10))))
          (.fork 2 9375 (.fork 2 7812 (.leaf 11) (.leaf 12)) (.leaf 13)))
        (.leaf 14))
      (.leaf 15))
    (.fork 2 75000 (.fork 2 62500 (.leaf 16) (.fork 2 68750 (.leaf 17) (.leaf 18))) (.leaf 19)))

theorem peak3Run : peak3Tree.run (peak3Rule.accept peak3Choice) (box 25000 50000 7900 8800) = true := by
  decide +kernel

def peak4Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,101434,0,5228,26816,2464⟩

def peak4Choice : ℕ → Move
  | 0 => ⟨0,100000,77797,0,0,0,4490,5228⟩
  | 1 => ⟨2042,2042,77400,0,0,100000,4479,5228⟩
  | 2 => ⟨4817,4817,76667,0,0,100000,4448,5228⟩
  | 3 => ⟨11359,11359,76667,0,20000,100000,4472,5228⟩
  | 4 => ⟨20000,20000,74031,0,20000,100000,4365,4603⟩
  | 5 => ⟨80000,80000,74846,0,300000,0,4461,3068⟩
  | 6 => ⟨100000,100000,66083,0,300000,0,3983,2490⟩
  | 7 => ⟨100000,100000,53371,0,130000,0,3374,1854⟩
  | 8 => ⟨100000,100000,33333,0,60000,0,2356,1436⟩
  | 9 => ⟨100000,100000,18523,0,20000,0,1851,0⟩
  | 10 => ⟨100000,100000,13333,0,20000,0,0,0⟩
  | _ => ⟨100000,100000,5600,0,0,0,0,0⟩

def peak4Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562 (.fork 2 781 (.fork 2 390 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
            (.fork 2 4687 (.leaf 4) (.leaf 5)))
          (.leaf 6))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.fork 2 62500 (.leaf 9) (.leaf 10)) (.leaf 11)))

theorem peak4Run : peak4Tree.run (peak4Rule.accept peak4Choice) (box 50000 100000 7000 7900) = true := by
  decide +kernel

def peak5Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,95622,0,10236,23571,5050⟩

def peak5Choice : ℕ → Move
  | 0 => ⟨0,100000,76667,0,0,0,8654,10236⟩
  | 1 => ⟨1783,1783,76667,0,0,100000,8677,10236⟩
  | 2 => ⟨4130,4130,77603,0,0,100000,8807,10236⟩
  | 3 => ⟨6817,6817,78807,0,20000,100000,8968,10236⟩
  | 4 => ⟨8764,8764,77611,0,20000,100000,8856,10236⟩
  | 5 => ⟨10712,10712,76415,0,20000,100000,8743,10236⟩
  | 6 => ⟨13638,13638,75820,0,20000,100000,8699,10236⟩
  | 7 => ⟨17536,17536,74227,0,20000,100000,8563,10236⟩
  | 8 => ⟨21432,21432,71835,0,20000,100000,8334,10236⟩
  | 9 => ⟨35193,35193,76642,0,60000,0,8942,6343⟩
  | 10 => ⟨40610,40610,75849,0,60000,0,8901,5725⟩
  | 11 => ⟨70000,70000,71482,0,130000,0,8437,3857⟩
  | 12 => ⟨100000,100000,55570,0,130000,0,6888,3589⟩
  | 13 => ⟨100000,100000,32546,0,60000,0,4527,3060⟩
  | 14 => ⟨100000,100000,19122,0,20000,0,3834,0⟩
  | 15 => ⟨100000,100000,15240,0,20000,0,0,0⟩
  | _ => ⟨100000,100000,4800,0,0,0,0,0⟩

def peak5Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781 (.fork 2 390 (.leaf 0) (.leaf 1)) (.fork 2 1171 (.leaf 2) (.leaf 3)))
              (.fork 2 2343 (.fork 2 1952 (.leaf 4) (.leaf 5)) (.leaf 6)))
            (.fork 2 4687 (.fork 2 3906 (.leaf 7) (.leaf 8)) (.fork 2 5468 (.leaf 9) (.leaf 10))))
          (.leaf 11))
        (.leaf 12))
      (.leaf 13))
    (.fork 2 75000 (.fork 2 62500 (.leaf 14) (.leaf 15)) (.leaf 16)))

theorem peak5Run : peak5Tree.run (peak5Rule.accept peak5Choice) (box 50000 100000 7900 8800) = true := by
  decide +kernel

def peak6Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,86002,4822,10613,12727,5110⟩

def peak6Choice : ℕ → Move
  | 0 => ⟨0,100000,81700,483,0,0,8130,10613⟩
  | 1 => ⟨1504,1504,80504,0,0,0,8031,10613⟩
  | 2 => ⟨3547,3547,80709,0,0,0,8072,10613⟩
  | 3 => ⟨5912,5912,80000,0,0,0,8042,10613⟩
  | 4 => ⟨8279,8279,79124,0,0,0,7995,10613⟩
  | 5 => ⟨12548,12548,80000,0,0,0,8126,10613⟩
  | 6 => ⟨15336,15336,79138,0,0,0,8080,10613⟩
  | 7 => ⟨18124,18124,77546,0,0,0,7960,10613⟩
  | 8 => ⟨28089,28089,77751,0,20000,0,8024,9721⟩
  | 9 => ⟨30000,30000,76555,0,20000,0,7922,9472⟩
  | 10 => ⟨31966,31966,75358,0,20000,0,7819,9257⟩
  | 11 => ⟨33902,33902,74162,0,20000,0,7716,9064⟩
  | 12 => ⟨35839,35839,72966,0,20000,0,7612,8896⟩
  | 13 => ⟨37776,37776,71770,0,20000,0,7508,8744⟩
  | 14 => ⟨39713,39713,71374,0,20000,0,7488,8382⟩
  | 15 => ⟨40000,40000,70977,0,20000,0,7467,8054⟩
  | 16 => ⟨40000,40000,71182,0,20000,0,7509,7284⟩
  | 17 => ⟨41089,41089,71189,0,20000,0,7553,6628⟩
  | 18 => ⟨50000,50000,69597,0,20000,0,7426,6410⟩
  | 19 => ⟨50000,50000,68408,0,20000,0,7342,5756⟩
  | 20 => ⟨100000,100000,66844,0,60000,0,7259,3935⟩
  | 21 => ⟨100000,100000,60503,0,20000,0,6908,3260⟩
  | 22 => ⟨100000,100000,36667,0,20000,0,4426,2722⟩
  | 23 => ⟨100000,100000,24826,0,0,0,4123,0⟩
  | 24 => ⟨100000,100000,21700,0,0,0,4844,0⟩
  | 25 => ⟨100000,100000,18529,0,0,0,0,0⟩
  | 26 => ⟨100000,100000,16973,0,0,0,0,0⟩
  | _ => ⟨100000,100000,10000,0,0,0,0,0⟩

def peak6Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125
            (.fork 2 1562
              (.fork 2 781 (.fork 2 390 (.leaf 0) (.leaf 1)) (.leaf 2))
              (.fork 2 2343 (.leaf 3) (.leaf 4)))
            (.fork 2 4687
              (.fork 2 3906 (.leaf 5) (.leaf 6))
              (.fork 2 5468 (.leaf 7) (.fork 2 5859 (.leaf 8) (.leaf 9)))))
          (.fork 2 9375
            (.fork 2 7812
              (.fork 2 7031 (.fork 2 6640 (.leaf 10) (.leaf 11)) (.fork 2 7421 (.leaf 12) (.leaf 13)))
              (.fork 2 8593 (.fork 2 8202 (.leaf 14) (.leaf 15)) (.leaf 16)))
            (.fork 2 10937 (.fork 2 10156 (.leaf 17) (.leaf 18)) (.leaf 19))))
        (.fork 2 18750 (.leaf 20) (.leaf 21)))
      (.leaf 22))
    (.fork 2 75000
      (.fork 2 62500 (.leaf 23) (.fork 2 68750 (.fork 2 65625 (.leaf 24) (.leaf 25)) (.leaf 26)))
      (.leaf 27)))

theorem peak6Run : peak6Tree.run (peak6Rule.accept peak6Choice) (box 0 50000 8800 10600) = true := by
  decide +kernel

def peak7Rule : Range := ⟨22000,0,0,400100,101460,65000,2800,64000,604000,85036,397,20964,18519,10857⟩

def peak7Choice : ℕ → Move
  | 0 => ⟨0,100000,81097,0,0,0,17721,20964⟩
  | 1 => ⟨3458,3458,80000,0,0,100000,17578,20964⟩
  | 2 => ⟨8155,8155,79115,0,0,100000,17481,20964⟩
  | 3 => ⟨19228,19228,76667,0,20000,0,17133,17533⟩
  | 4 => ⟨62986,62986,73333,0,130000,0,16776,9583⟩
  | 5 => ⟨100000,100000,59269,100000,130000,0,14260,7670⟩
  | 6 => ⟨100000,100000,35445,0,60000,0,9608,0⟩
  | 7 => ⟨100000,100000,26667,0,20000,0,10645,0⟩
  | 8 => ⟨100000,100000,23333,0,20000,0,0,0⟩
  | 9 => ⟨100000,100000,16667,0,20000,0,0,0⟩
  | _ => ⟨100000,100000,4000,0,0,0,0,0⟩

def peak7Tree : Tree 3 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 2 3125 (.fork 2 1562 (.fork 2 781 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
          (.leaf 4))
        (.leaf 5))
      (.leaf 6))
    (.fork 2 75000 (.fork 2 62500 (.fork 2 56250 (.leaf 7) (.leaf 8)) (.leaf 9)) (.leaf 10)))

theorem peak7Run : peak7Tree.run (peak7Rule.accept peak7Choice) (box 50000 100000 8800 10600) = true := by
  decide +kernel

theorem peak (nv : 0 ≤ v) (uv : v ≤ 1) (lz : 0.07 ≤ z) (uz : z ≤ 0.106) :
    Cover z (mix 0.22 0 0 4.001 v z) (0.028-1.9*z*z) 1.0146 0.65 (0.64-6.04*z) := by
  rcases le_total z 0.088 with e0|e0
  · rcases le_total v 0.5 with e1|e1
    · rcases le_total z 0.079 with e2|e2
      · have ans := Range.covers (v:=v) (z:=z) peak1Rule peak1Choice peak1Tree 0 50000 7000 7900
          (by decide +kernel) peak1Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        norm_num [peak1Rule,cv] at ans ⊢
        exact ans
      · rcases le_total v 0.25 with e3|e3
        · have ans := Range.covers (v:=v) (z:=z) peak2Rule peak2Choice peak2Tree 0 25000 7900 8800
            (by decide +kernel) peak2Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
            (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          norm_num [peak2Rule,cv] at ans ⊢
          exact ans
        · have ans := Range.covers (v:=v) (z:=z) peak3Rule peak3Choice peak3Tree 25000 50000 7900 8800
            (by decide +kernel) peak3Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
            (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          norm_num [peak3Rule,cv] at ans ⊢
          exact ans
    · rcases le_total z 0.079 with e2|e2
      · have ans := Range.covers (v:=v) (z:=z) peak4Rule peak4Choice peak4Tree 50000 100000 7000 7900
          (by decide +kernel) peak4Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        norm_num [peak4Rule,cv] at ans ⊢
        exact ans
      · have ans := Range.covers (v:=v) (z:=z) peak5Rule peak5Choice peak5Tree 50000 100000 7900 8800
          (by decide +kernel) peak5Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
          (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        norm_num [peak5Rule,cv] at ans ⊢
        exact ans
  · rcases le_total v 0.5 with e1|e1
    · have ans := Range.covers (v:=v) (z:=z) peak6Rule peak6Choice peak6Tree 0 50000 8800 10600
        (by decide +kernel) peak6Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      norm_num [peak6Rule,cv] at ans ⊢
      exact ans
    · have ans := Range.covers (v:=v) (z:=z) peak7Rule peak7Choice peak7Tree 50000 100000 8800 10600
        (by decide +kernel) peak7Run (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
        (by norm_num [cv]; linarith) (by norm_num [cv]; linarith)
      norm_num [peak7Rule,cv] at ans ⊢
      exact ans

end Cascade

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}
open Strong Sample Infer Bits.Lamp

lemma root_credit {A D : ℝ}
    (nv : 0 ≤ v) (na : 0 ≤ A) (nh : 0 ≤ h) (cr : 0 ≤ A*A-v*v*D) :
    v*(D-h) ≤ A*Real.sqrt (max 0 (D-h)) := by
  rcases le_total (D-h) 0 with t|t
  · exact (mul_nonpos_of_nonneg_of_nonpos nv t).trans
      (mul_nonneg na (Real.sqrt_nonneg _))
  rw [max_eq_right t]
  let a := Real.sqrt (D-h)
  have an : 0 ≤ a := Real.sqrt_nonneg _
  have eq : a*a = D-h := Real.mul_self_sqrt t
  have cap : v*a ≤ A := by
    apply le_of_sq_le_sq _ na
    rw [mul_pow,pow_two a,eq]
    nlinarith only [cr,mul_nonneg (sq_nonneg v) nh]
  rw [← eq]
  change v*(a*a) ≤ A*Real.sqrt (a*a)
  rw [Real.sqrt_mul_self an,← mul_assoc]
  exact mul_le_mul_of_nonneg_right cap an

lemma split_credit (nv : 0 ≤ v) (nn : 0 ≤ n) (nm : n ≤ M)
    (px : 0 ≤ x) (ns : 0 ≤ s) (nq : 0 ≤ q) (pk : 0 ≤ k)
    (nJ : 0 ≤ J) (nh : 0 ≤ h) (common : f*(1-k-z-f-h) ≤ J)
    (fee : 0 ≤ (M-v)*k-n*f)
    (cr : 0 ≤ 2*s*x*q*(2*s*x*q)-v*v*(1-k-f)) :
    k*(v*(1-k-f)) + n*f*(1-k-z-f) ≤
      M*(J+k*h)+2*s*x*k*(q*Real.sqrt (max 0 (1-k-f-h))) := by
  have bound := root_credit nv (by positivity) nh cr
  linarith only [mul_le_mul_of_nonneg_left bound pk,mul_nonneg fee nh,
    mul_le_mul_of_nonneg_left common nn,mul_le_mul_of_nonneg_right nm nJ]


def fund (z k L R g H s m M Y q x j v n f E u : ℝ) :=
  let C := 1+z-k
  let G := 1-0.4*z
  (k-z)*(1-s*C)-(2*Y+j)*(z-0.24999*k)-s*q*q*R*C-m*L-M*H +
    (k*(s*x*(2*(C-R*f)-(1+(R-1)*k)*x)-(s*x*G-Y-m)*u+v*(1-k-f))
    +n*f*(1-k-z-f))+E*(1+2*Y+j+m-s*(G-g*k*(1-x)))

lemma clear (pk : 0 < k) (nf : 0 ≤ f) (uf : f ≤ 1) (ny : 0 ≤ Y)
    (nj : 0 ≤ j) (pt : 0 < t)
    (d : 0 ≤ cost z k L R g H s m M Y q p t x o j v n f E u) :
    k*blend 1 (Y+j/2) p t k f u o + E*share 1 (Y+j/2) p t k f ≤
      fund z k L R g H s m M Y q x j v n f E u := by
  let W := f*(1+2*Y+j)+t*k*(1-f)
  have pw : 0 < W := by
    have nu : 0 ≤ 1-f := sub_nonneg.mpr uf
    unfold W
    rcases nf.eq_or_lt with e|a
    · subst f
      simp
      positivity
    positivity
  have h : W*(fund z k L R g H s m M Y q x j v n f E u -
       (k*blend 1 (Y+j/2) p t k f u o + E*share 1 (Y+j/2) p t k f)) =
      cost z k L R g H s m M Y q p t x o j v n f E u := by
    unfold blend share bar
    rw [show (1+2*(Y+j/2))*1*f+t*k*(1-f) = W by unfold W; ring]
    have w : W*((t*k*(1-f))/W) = t*k*(1-f) := mul_div_cancel₀ _ pw.ne'
    have w' : W*(p*(1+2*(Y+j/2))*k*1/W) = p*(1+2*(Y+j/2))*k*1 := mul_div_cancel₀ _ pw.ne'
    generalize t*k*(1-f)/W = A at w ⊢
    generalize p*(1+2*(Y+j/2))*k*1/W = B at w' ⊢
    unfold cost fund
    dsimp only
    rw [show f*(1+2*Y+j)+t*k*(1-f) = W from rfl]
    linarith only [congrArg (k*p*(1-u)*·) w,congrArg (E*·) w']
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.symm ▸ d) pw)

def account (z c k L R g H s m M Y q x f E u P J h v : ℝ) :=
  (k-z)*(1-s*c)-2*Y*(z-0.24999*k)-s*q*q*R*c-m*L-M*H +
    k*(s*x*(2*(c-R*f+v)-(1+(R-1)*k)*x)-(s*x*(1-0.4*z)-Y-m)*u)
    +M*(J+k*h)+E*(1+2*Y+m-s*(1-0.4*z-g*k*(1-x)))+(1+2*Y)*P

lemma settle (edge : c+k=1+z) (pk : 0 < k) (nz : 0 ≤ z) (nj : 0 ≤ j)
    (ns : 0 ≤ s) (nx : 0 ≤ x) (ux : x ≤ 1) (top : s ≤ 1+Y+m)
    (cut : 0.24999*k+P+E ≤ z)
    (funds : k*(r+(u-min 1 u)) ≤
      fund z k L R g H s m M Y q x j v n f E (min 1 u)+(1+2*(Y+j/2))*P)
    (reward : k*(v*(1-k-f))+n*f*(1-k-z-f) ≤ M*(J+k*h)+2*s*x*k*a) :
    k*r ≤ account z c k L R g H s m M Y q x f E u P J h a := by
  have small : s*x*(1-0.4*z)-Y-m ≤ 1 := by
    linarith only [top,mul_le_of_le_one_right ns ux,mul_nonneg (mul_nonneg ns nx) nz]
  have t := mul_le_mul_of_nonneg_right small
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 u)))
  unfold account
  unfold fund at funds
  dsimp only at funds
  rw [show 1+z-k=c by linarith only [edge]] at funds
  linarith only [t,funds,reward,mul_le_mul_of_nonneg_left cut nj]

def rate (s m M Y q δ γ : ℝ) : Rates :=
  {S:=s/(1-δ),Q:=q^2,L:=m*γ,H:=M,Y:=Y}


lemma compare {A : ℝ} (pd : 0 ≤ δ) (ud : δ < 1) (nk : 0 ≤ k) (nc : 0 ≤ c)
    (ns : 0 ≤ s) (nm : 0 ≤ m) (nM : 0 ≤ M) (nf : 0 ≤ f)
    (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E) (nv : 0 ≤ v)
    (edge : c+k=1+z) (lp : γ*T ≤ L) (capH : A ≤ H)
    (m1 : 1 ≤ (1-δ)*R)
    (m2 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m3 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z-g*k*(1-x)))
    (bank : k*r ≤ account z c k L R g H s m M Y q x f (γ*E) (γ*u) P J h v) :
    let pay := rate s m M Y q δ γ
    k*(r-bill pay δ γ c k T E u h f x 0 v 0)+
      priceCap pay δ z γ c k T E P (γ*E) J F A ≤ 0+(k-z)+P+γ*E := by
  intro pay
  have d := sub_pos.mpr ud
  have eq : (1-δ)*(s/(1-δ))=s := mul_div_cancel₀ _ d.ne'
  have n := div_nonneg ns d.le
  simp only [bill,priceCap,pay,rate,sqFee,zero_mul,add_zero]
  unfold account at bank
  generalize s/(1-δ)=b at n eq ⊢
  rw [← eq] at bank
  have a₁ := mul_le_mul_of_nonneg_left m1
    (show 0 ≤ b*(2*k*x*f+k*k*x*x+q^2*c) by positivity)
  have a₂ := mul_le_mul_of_nonneg_left m2
    (show 0 ≤ b*k*x*u by positivity)
  have a₃ := mul_le_mul_of_nonneg_left m3 (mul_nonneg n ne)
  have a₄ : 0 ≤ δ*b*k*x*v := by positivity
  have a₅ := congrArg ((1-δ)*b*c*·) (show 1-c=k-z by linarith only [edge])
  linarith only [a₁,a₂,a₃,a₄,a₅,bank,mul_le_mul_of_nonneg_left lp nm,
    mul_le_mul_of_nonneg_left capH nM]


lemma covered {A : ℝ} (h : Fold.Frame δ z γ c k a T E P F)
    (nc : 0 ≤ c) (uc : c ≤ 1) (nJ : 0 ≤ J)
    (budget : 0.24999*k+P+γ*E ≤ z)
    (lp : γ*T ≤ L) (capH : A ≤ H)
    (m1 : 1 ≤ (1-δ)*R) (m2 : (1-δ)*γ*g ≤ 2*δ)
    (cov : Cover z k L R g H) :
    ∃ pay, Claim pay δ z γ 0 0 c k 0 T E P (γ*E) J F A 0 := by
  obtain ⟨s,m,M,Y,q,ns,nm,nM,ny,nq,top,pay⟩ := cov
  refine ⟨rate s m M Y q δ γ,⟨div_nonneg ns h.den.le,le_rfl,sq_nonneg _,le_rfl,
    mul_nonneg nm h.pg.le,nM,ny,le_rfl⟩,?_⟩
  intro u a f r pt
  have nf := pt.zero
  have uf := pt.full.trans uc
  obtain ⟨p,t,x,o,j,v,n,np,up,pt',ut,nx,ux,no,uo,nj,nv,nn,un,fee,cr,w⟩ := pay f nf uf
  have nu := mul_nonneg h.pg.le pt.length
  have nb := mul_nonneg h.pg.le h.ne
  have c₁ : c ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using le_max_right (1:ℝ) c
  have t₁ : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using h.deal.trans (le_max_left ..)
  have b := Bright.mixed (b:=1) (Y:=Y+j/2) pt nu nb h.np le_rfl c₁ t₁ le_rfl nf uf
    (by rw [max_eq_left uc,one_mul]) h.pk (by linarith only [h.uk])
    (by positivity) np up pt' ut no uo
  have y := clear h.pk nf uf ny nj pt'
    (w (γ*E) (min 1 (γ*u)) nb
      ((mul_le_mul_of_nonneg_left h.et h.pg.le).trans lp) (by linarith only [budget,h.np])
      (le_min zero_le_one nu) (min_le_left ..))
  let prize := q*Real.sqrt (max 0 (1-k-f-a))
  have rp : 0 ≤ prize := by unfold prize; positivity
  refine ⟨x,0,prize,0,nx,ux,le_rfl,zero_le_one,?_,by simp [rate],?_⟩
  · simp only [rate,prize,mul_pow,Real.sq_sqrt (le_max_left ..)]
    rw [show c-z+0=1-k by linarith only [h.edge]]
  have m₃ : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z-g*k*(1-x)) := by
    linarith only [h.len,mul_le_mul_of_nonneg_right m2 (mul_nonneg h.pk.le (sub_nonneg.mpr ux))]
  have common : f*(1-k-z-f-a) ≤ J := by
    rw [show 1-k-z=c+2*0-2*z by linarith only [h.edge]]
    exact pt.common
  have reward := split_credit nv nn un nx ns nq h.pk.le nJ pt.extra common fee cr
  apply compare h.pd.le h.sd h.pk.le nc ns nm nM nf nx pt.length h.ne rp h.edge
    lp capH m1 h.len m₃
  apply settle h.edge h.pk h.pz.le nj ns nx ux top budget _ reward
  linarith only [b,y]

end Cascade

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Coast
open Bits
variable {δ A H m T z d R r b t s D v : ℝ}

def pay (B : Block 1) : Bool :=
  let b := 130
  let a0 := Pack.const 49
  let a1 := Pack.const 76
  let a2 := Pack.aff b 1 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := a3.times a2
  let a5 := a0.times (Pack.const 400000000)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.times (Pack.aff b 1 1 1)
  let a8 := a7.minus a4
  let a9 := Pack.const 39
  let a10 := a8.times a9
  let a11 := Pack.const 1
  let a12 := Pack.const 2
  let a13 := a12.times a2
  let a14 := a11.times (Pack.const 500000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a10.times a16
  let a18 := Pack.const 13
  let a19 := Pack.const 231
  let a20 := a19.times a2
  let a21 := a18.times (Pack.const 1250000)
  let a22 := a21.times (Pack.aff b 1 1 1)
  let a23 := a22.minus a20
  let a24 := a17.times a23
  let a25 := a24.times a23
  let a26 := Pack.const 2
  let a27 := a26.times a23
  let a28 := Pack.const 21
  let a29 := a28.times (Pack.const 5000)
  let a30 := a29.times (Pack.aff b 1 1 1)
  let a31 := a30.minus a2
  let a32 := Pack.const 40
  let a33 := a32.times a2
  let a34 := a33.times a2
  let a35 := a31.times (Pack.const 100000)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a34
  let a38 := a27.times (Pack.const 1000)
  let a39 := a38.times (Pack.aff b 1 1 1)
  let a40 := a39.plus a37
  let a41 := a11.times (Pack.const 100000)
  let a42 := a41.times (Pack.aff b 1 1 1)
  let a43 := a42.plus a2
  let a44 := a40.times a43
  let a45 := a44.times a37
  let a46 := a45.times (Pack.const 2000000)
  let a47 := a25.minus a46
  let a48 := Pack.const 1
  let a49 := a48.times (Pack.const 200000000000000000000000000000)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.times (Pack.aff b 1 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a53.times (Pack.aff b 1 1 1)
  let a55 := a47.minus a54
  Pack.pass b 6 a55

lemma pay_ok : Proves 1 100000 pay (fun u => 0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 130
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 49 25 1.96 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 76 1 76 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := p3.mul p2
  have p5 := p0.scale 400000000
  have p6 := p5.lift 0
  have p7 := p6.lift 0
  have p8 := p7.sub p4 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 39 40 0.975 (by norm_num)
  have p10 := p8.mul p9
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p2
  have p14 := p11.scale 500000
  have p15 := p14.lift 0
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p10.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p20 := p19.mul p2
  have p21 := p18.scale 1250000
  have p22 := p21.lift 0
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p17.mul p23
  have p25 := p24.mul p23
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p27 := p26.mul p23
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 21 20 1.05 (by norm_num)
  have p29 := p28.scale 5000
  have p30 := p29.lift 0
  have p31 := p30.sub p2 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 40 1 40 (by norm_num)
  have p33 := p32.mul p2
  have p34 := p33.mul p2
  have p35 := p31.scale 100000
  have p36 := p35.lift 0
  have p37 := p36.sub p34 (by decide +kernel)
  have p38 := p27.scale 1000
  have p39 := p38.lift 0
  have p40 := p39.add p37 (by decide +kernel)
  have p41 := p11.scale 100000
  have p42 := p41.lift 0
  have p43 := p42.add p2 (by decide +kernel)
  have p44 := p40.mul p43
  have p45 := p44.mul p37
  have p46 := p45.scale 2000000
  have p47 := p25.sub p46 (by decide +kernel)
  have p48 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100 0.01 (by norm_num)
  have p49 := p48.scale 200000000000000000000000000000
  have p50 := p49.lift 0
  have p51 := p50.lift 0
  have p52 := p51.lift 0
  have p53 := p52.lift 0
  have p54 := p53.lift 0
  have p55 := p47.sub p54 (by decide +kernel)
  refine p55.yes (m:=6) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

lemma pay_test : Tree.run (fun b _ => pay b) ((.fork 0 8500 (.leaf 0) (.leaf 0)) : Tree 1) ![(2000,15000)] = true := by decide +kernel

lemma pay_all (u : Fin 1 → ℝ) (hu : Inside 100000 ![(2000,15000)] u) :
    0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01 := by
  exact Tree.good (D:=100000) (f:=(fun b _ => pay b)) (P:=fun u => 0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01) (fun x b _ => pay_ok x b)
    _ hu pay_test

lemma pay_range (lo : 0.02 ≤ z) (hi : z ≤ 0.15) :
    0 ≤ (1.96-76*z*z)*0.975*(1-0.4*z)*(1.625-2.31*z)*(1.625-2.31*z)-(2*(1.625-2.31*z)+(1.05-z-40*z*z))*(1+z)*(1.05-z-40*z*z)-0.01 := by
  refine pay_all (fun _ => z) ?_
  intro i
  fin_cases i
  norm_num
  constructor <;> linarith

def peak (B : Block 1) : Bool :=
  let b := 85
  let a0 := Pack.const 70
  let a1 := Pack.const 5143
  let a2 := Pack.const 13
  let a3 := Pack.const 8
  let a4 := Pack.const 2
  let a5 := Pack.aff b 1 (B 0).1 (B 0).2
  let a6 := a4.times a5
  let a7 := a3.times (Pack.const 4000)
  let a8 := a7.times (Pack.aff b 1 1 1)
  let a9 := a8.minus a6
  let a10 := a2.times a9
  let a11 := a1.times (Pack.const 160)
  let a12 := a11.times (Pack.aff b 1 1 1)
  let a13 := a12.minus a10
  let a14 := a0.times a13
  let a15 := a14.times a5
  let a16 := a15.times a5
  let a17 := Pack.const 16
  let a18 := Pack.const 151
  let a19 := a18.times a5
  let a20 := a17.times (Pack.const 100000)
  let a21 := a20.times (Pack.aff b 1 1 1)
  let a22 := a21.minus a19
  let a23 := a13.times (Pack.const 25)
  let a24 := a22.times (Pack.const 8)
  let a25 := a23.minus a24
  let a26 := a25.times a5
  let a27 := a26.times (Pack.const 4000)
  let a28 := a27.times (Pack.aff b 1 1 1)
  let a29 := a16.plus a28
  let a30 := a9.times a5
  let a31 := a25.times (Pack.const 500)
  let a32 := a31.times (Pack.aff b 1 1 1)
  let a33 := a32.plus a30
  let a34 := a33.times a33
  let a35 := a29.times (Pack.const 12500)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a34
  Pack.pass b 5 a37

lemma peak_ok : Proves 1 100000 peak (fun u => 0 ≤ 70*(1.0286-1.625*(0.32-2*u 0))*u 0*u 0+(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0))*u 0-(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)*(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 85
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 70 1 70 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 5143 5000 1.0286 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p4 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p5 := hr 0
  have p6 := p4.mul p5
  have p7 := p3.scale 4000
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := p2.mul p9
  have p11 := p1.scale 160
  have p12 := p11.lift 0
  have p13 := p12.sub p10 (by decide +kernel)
  have p14 := p0.mul p13
  have p15 := p14.mul p5
  have p16 := p15.mul p5
  have p17 := Cert.atom (x:=t) (s:=s) (b:=b) 16 25 0.64 (by norm_num)
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 151 25 6.04 (by norm_num)
  have p19 := p18.mul p5
  have p20 := p17.scale 100000
  have p21 := p20.lift 0
  have p22 := p21.sub p19 (by decide +kernel)
  have p23 := p13.scale 25
  have p24 := p22.scale 8
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := p25.mul p5
  have p27 := p26.scale 4000
  have p28 := p27.lift 0
  have p29 := p16.add p28 (by decide +kernel)
  have p30 := p9.mul p5
  have p31 := p25.scale 500
  have p32 := p31.lift 0
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p33.mul p33
  have p35 := p29.scale 12500
  have p36 := p35.lift 0
  have p37 := p36.sub p34 (by decide +kernel)
  refine p37.yes (m:=5) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

lemma peak_test : Tree.run (fun b _ => peak b) ((.fork 0 9250 (.leaf 0) (.leaf 0)) : Tree 1) ![(7000,11500)] = true := by decide +kernel

lemma peak_all (u : Fin 1 → ℝ) (hu : Inside 100000 ![(7000,11500)] u) :
    0 ≤ 70*(1.0286-1.625*(0.32-2*u 0))*u 0*u 0+(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0))*u 0-(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)*(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0) := by
  exact Tree.good (D:=100000) (f:=(fun b _ => peak b)) (P:=fun u => 0 ≤ 70*(1.0286-1.625*(0.32-2*u 0))*u 0*u 0+(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0))*u 0-(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)*(1.0286-1.625*(0.32-2*u 0)-(0.64-6.04*u 0)+(0.32-2*u 0)*u 0)) (fun x b _ => peak_ok x b)
    _ hu peak_test

lemma peak_range (lo : 0.07 ≤ z) (hi : z ≤ 0.115) :
    0 ≤ 70*(1.0286-1.625*(0.32-2*z))*z*z+(1.0286-1.625*(0.32-2*z)-(0.64-6.04*z))*z-(1.0286-1.625*(0.32-2*z)-(0.64-6.04*z)+(0.32-2*z)*z)*(1.0286-1.625*(0.32-2*z)-(0.64-6.04*z)+(0.32-2*z)*z) := by
  refine peak_all (fun _ => z) ?_
  intro i
  fin_cases i
  norm_num
  constructor <;> linarith

structure Zone (δ A H m T z : ℝ) : Prop where
  pd : 0.00625 ≤ δ
  ud : δ ≤ 0.025
  bm : 2 ≤ m
  nt : 0 ≤ T
  na : 0 ≤ A
  safe : A+1.625*T ≤ 1
  pz : 0 < z
  nh : 0 ≤ H
  av : H+m*z ≤ A+2*δ
  pal : H+m*z ≤ δ*((m+T)^2-m)


namespace Zone
variable (h : Zone δ A H m T z)
include h
lemma nd : 0 < δ := by linarith only [h.pd]
lemma pm : 0 < m := by linarith only [h.bm]
lemma ut : T ≤ 0.62 := by linarith only [h.safe,h.na]
lemma broad : z ≤ 0.525 := by
  linarith only [h.nh,h.av,h.ud,h.safe,h.nt,mul_le_mul_of_nonneg_right h.bm h.pz.le]

lemma small : z ≤ δ*(m-1+2.31*T) := by
  have aux : T*T ≤ 0.31*m*T :=
    mul_le_mul_of_nonneg_right (by linarith only [h.ut,h.bm]) h.nt
  apply le_of_mul_le_mul_left _ h.pm
  linarith only [h.nh,h.pal,mul_le_mul_of_nonneg_left aux h.nd.le]

lemma curve : z*z ≤ δ*(A+2*δ+(-1+2.31*T)*z) := by
  linarith only [mul_le_mul_of_nonneg_left (show m*z ≤ A+2*δ by linarith only [h.nh,h.av])
    h.nd.le,mul_le_mul_of_nonneg_right h.small h.pz.le]

lemma weak : z*z ≤ δ*(1+2*δ-z-(1.625-2.31*z)*T) := by
  linarith only [h.curve,mul_le_mul_of_nonneg_left h.safe h.nd.le]

lemma range : z ≤ 0.15 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.broad]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,h.ud] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.90) h.nd.le, h.ud,
    mul_lt_mul_of_pos_left x h.pz,x]

lemma sharp (d : 70*δ ≤ 1) : z ≤ 0.115 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.range]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,d] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.914) h.nd.le, d,
    mul_lt_mul_of_pos_left x h.pz,x]

lemma uniform : H ≤ 1.05 := by
  linarith only [h.av,h.ud,h.safe,h.nt,mul_nonneg h.pm.le h.pz.le]

end Zone

lemma chord {a c e : ℝ} (pa : 0 < a) (pc : 0 ≤ c) (pd : 0 < D)
    (ht : D*T ≤ R) (nt : 0 ≤ T)
    (right : 0 < a*D*D+e*D*R-c*R*R) : 0 < a+e*T-c*T*T := by
  rcases le_total 0 (e-c*T) with l|l
  · linarith only [pa,mul_nonneg l nt]
  have p := mul_nonneg pd.le nt
  have d := sub_nonneg.mpr ht
  have r : 0 ≤ R := p.trans ht
  apply pos_of_mul_pos_right _ (mul_nonneg pd.le pd.le)
  linarith only [right,mul_nonneg (mul_nonneg (neg_nonneg.mpr l) pd.le) d,
    mul_nonneg (mul_nonneg pc r) d]

lemma bound (lz : 0.02 ≤ z) (uz : z ≤ 0.15) (nt : 0 ≤ T)
    (ut : (1.625-2.31*z)*T ≤ 1.05-z-40*z*z) :
    (2+T)*(1+z)*T <
    (1.96-1.9*(1.05-z-(1.625-2.31*z)*T))*0.975*(1-0.4*z) := by
  have p := pay_range lz uz
  have u : 0 < 1-0.4*z := by linarith
  have r := chord (a:=(1.96-1.9*(1.05-z))*0.975*(1-0.4*z))
    (c:=1+z) (e:=1.9*(1.625-2.31*z)*0.975*(1-0.4*z)-2*(1+z))
    (mul_pos (mul_pos (by linarith) (by norm_num)) u) (by linarith) (by linarith)
    ut nt (by linarith only [p])
  linarith only [r]


namespace Zone
variable (h : Zone δ A H m T z)
include h

lemma room : Fold.ask δ z T*T+1.9*z*z < 1.96*δ := by
  have d : 0 < 1-δ := by linarith only [h.ud]
  have g : 0 < 1-0.4*z := by linarith only [h.range]
  unfold Fold.ask
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_lt_iff₀ (mul_pos d g)]
  have B : δ*(2+T)*(1+z)*T < (1.96*δ-1.9*z*z)*(0.975*(1-0.4*z)) := by
    rcases le_total z 0.02 with l|l
    · have e : (2+T)*(1+z)*T ≤ 2.62*1.02*0.62 :=
        mul_le_mul (mul_le_mul (by linarith only [h.ut]) (by linarith only [l])
          (by linarith only [h.pz]) (by norm_num)) h.ut h.nt (by norm_num)
      have v : 1.83*δ ≤ 1.96*δ-1.9*z*z := by
        linarith only [mul_le_mul l l h.pz.le (by norm_num),h.pd]
      linarith only [mul_le_mul v (show 0.975*0.992 ≤ 0.975*(1-0.4*z) by linarith only [l])
        (by norm_num) (by linarith only [v,h.nd]),mul_le_mul_of_nonneg_left e h.nd.le,h.nd]
    have j : z*z ≤ δ*(1.05-z-(1.625-2.31*z)*T) := by
      linarith only [h.weak,mul_le_mul_of_nonneg_left h.ud h.nd.le]
    have i : (1.625-2.31*z)*T ≤ 1.05-z-40*z*z := by
      apply le_of_mul_le_mul_left _ h.nd
      linarith only [j,mul_le_mul_of_nonneg_right h.ud (mul_nonneg h.pz.le h.pz.le)]
    have q := mul_lt_mul_of_pos_left (bound l h.range h.nt i) h.nd
    linarith only [q,mul_le_mul_of_nonneg_right j g.le]
  have u : 0 ≤ 1.96*δ-1.9*z*z := by
    have j : 0 ≤ δ*(2+T)*(1+z)*T := by
      have := h.nd
      have := h.pz
      have := h.nt
      positivity
    exact nonneg_of_mul_nonneg_left (j.trans B.le) (by positivity)
  linarith only [B,mul_le_mul_of_nonneg_right h.ud (mul_nonneg u g.le)]

end Zone

lemma middle {x : ℝ} (lz : 0.07 ≤ z) (uz : z ≤ 0.115)
    (ep : x*z=1.0286-1.625*(0.32-2*z)-(0.64-6.04*z)) :
    6+18*z ≤ x ∧ (x+(0.32-2*z))^2-x ≤ 70*(x*z+(0.64-6.04*z)) := by
  have p : 0 < z := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [lz,uz,ep,mul_nonneg (sub_nonneg.mpr lz) (sub_nonneg.mpr uz)]
  apply le_of_mul_le_mul_right _ (mul_pos p p)
  linarith only [peak_range lz uz,
    congrArg (fun y => y*z) ep,
    congrArg (fun y => y*z*z) ep,
    congrArg (fun y => (y+(0.32-2*z)*z)^2) ep]

lemma separation {x : ℝ} (lz : 0.07 ≤ z) (uz : z ≤ 0.115) (bm : 2 ≤ m)
    (lx : 6+18*z ≤ x) (lt : 0.32-2*z ≤ T) (step : m*z+1.625*T ≤ x*z+1.625*(0.32-2*z)) :
    (m+T)^2-m-70*m*z ≤ (x+(0.32-2*z))^2-x-70*x*z := by
  have e : m ≤ x := by
    apply le_of_mul_le_mul_right _ (show 0 < z by linarith)
    linarith
  have a : 0.929*(x-m) ≤ x+(0.32-2*z)-(m+T) := by
    linarith only [step,mul_le_mul_of_nonneg_right uz (sub_nonneg.mpr e),e]
  have b : 1+70*z ≤ 0.929*(x+(0.32-2*z)+(m+T)) := by
    linarith only [lx,bm,lt,uz]
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ x+(0.32-2*z)+(m+T) by linarith only [b,lz]),
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr e)]

lemma Zone.peak (h : Zone δ A H m T z) (d : 70*δ ≤ 1) (lz : 0.07 ≤ z)
    (lt : 2*(0.16-z) ≤ T) : H ≤ 0.64-6.04*z := by
  by_contra! l
  have uz := h.sharp d
  let x := (1.0286-1.625*(0.32-2*z)-(0.64-6.04*z))/z
  have e : x*z=1.0286-1.625*(0.32-2*z)-(0.64-6.04*z) := div_mul_cancel₀ _ h.pz.ne'
  obtain ⟨lx,up⟩ := middle lz uz e
  have se := separation lz uz h.bm lx (by linarith only [lt] : 0.32-2*z ≤ T)
    (by linarith only [h.av,h.safe,l,d,e])
  have nn : 0 ≤ (m+T)^2-m := by
    exact nonneg_of_mul_nonneg_right
      ((add_nonneg h.nh (mul_nonneg h.pm.le h.pz.le)).trans h.pal) h.nd
  linarith only [up,se,h.pal,mul_le_mul_of_nonneg_right d nn,l]

end Coast

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Coast
open Arcs Track Soft Infer Strong Fold Cascade
variable {z γ c d e T J H P K Q k A m : ℝ}

lemma ask_high (nd : 0 ≤ δ) (ud : δ < 1) (nt : 0 ≤ T) (nz : 0 ≤ z)
    (uz : z ≤ 0.15) : δ*(2+T) ≤ (1-δ)*ask δ z T := by
  have h : 0 < 1-0.4*z := by linarith
  have r := mul_pos (sub_pos.mpr ud) h
  rw [ask,← mul_div_assoc,le_div_iff₀ r]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ud.le) nd)
    (by linarith : 0 ≤ 2+T)) nz]

lemma core_price (f : Frame δ z γ c k e T K P Q)
    (s : 0.07 ≤ z) : 2.2*δ ≤ γ := by
  apply le_of_mul_le_mul_right _ f.shrink
  apply le_of_mul_le_mul_left _ f.den
  rw [← mul_assoc (1-δ) γ,f.ultra]
  have j : 2.2*(1-0.4*z) ≤ (2+T)*(1+z) := by
    linarith only [s,f.nt,mul_nonneg f.nt f.pz.le]
  linarith only [mul_le_mul_of_nonneg_left j f.pd.le,mul_nonneg (sq_nonneg δ) f.shrink.le]

lemma damp (f : Frame δ z γ c k e T K P Q) (uz : z ≤ 0.115) :
    (1-δ)*γ*0.65 ≤ 2*δ := by
  apply le_of_mul_le_mul_right _ f.shrink
  linarith only [f.ultra,mul_le_mul_of_nonneg_left
    (mul_le_mul (show 2+T ≤ 2.62 by linarith only [f.ut])
      (show 1+z ≤ 1.115 by linarith) (by linarith only [f.pz]) (by norm_num)) f.pd.le,
    mul_le_mul_of_nonneg_left uz f.pd.le,f.pd]


lemma regions (v : Zone δ A H m T z) (d : 70*δ ≤ 1)
    (lz : 0.05 ≤ z) (lk : 1.35*z ≤ k) (uk : k ≤ 4.001*z) :
    (∃ h, H ≤ h ∧ Cover z k (0.028-1.9*z*z) 1.0146 0.65 h) ∨
    (0.07 ≤ z ∧ 0.22 ≤ k ∧ T ≤ 2*(0.16-z)) := by
  rcases le_total z 0.07 with lo|hi
  · obtain ⟨x,⟨p,q⟩,e⟩ := Bits.affine_unit (And.intro lk uk)
    refine Or.inl ⟨1.05,v.uniform,?_⟩
    have h := lower p q lz lo
    rw [show mix 0 1.35 0 4.001 x z=k by simpa [mix] using e,zero_mul,sub_zero] at h
    exact h
  rcases le_total k 0.22 with sm|lg
  · obtain ⟨x,⟨p,q⟩,e⟩ := Bits.affine_unit (And.intro lk sm)
    refine Or.inl ⟨1.05,v.uniform,?_⟩
    have h := edge p q hi (v.sharp d)
    rw [show mix 0 1.35 0.22 0 x z=k by simpa [mix] using e,zero_mul,sub_zero] at h
    exact h
  rcases le_total T (2*(0.16-z)) with lt|gt
  · exact Or.inr ⟨hi,lg,lt⟩
  obtain ⟨x,⟨p,q⟩,e⟩ := Bits.affine_unit (And.intro lg uk)
  have up := v.peak d hi gt
  refine Or.inl ⟨_,up,?_⟩
  have h := Cascade.peak p q hi (by linarith only [up,v.nh])
  rw [show mix 0.22 0 0 4.001 x z=k by simpa [mix] using e] at h
  exact h


theorem quote (v : Zone δ A H m T z) (d : 70*δ ≤ 1) (cp : Cap G X a)
    (am : (a:ℝ) ≤ m) (r : Plan G X Y w l t g δ z γ 0 0 c k 0 T K P J H D)
    (var : variance Y w t ≤ δ) (req : γ = ask δ z T) :
    k ≤ 1.35*z ∧ z ≤ D.total+γ*D.defect Y w l+loss δ z T γ := by
  have sd : δ < 1 := by linarith only [v.ud]
  have pk := r.powerful (req.symm ▸ ask_high v.nd.le sd v.nt v.pz.le v.range) sd
  have frame : Frame δ z γ c k (k/z) T K P (variance Y w t) :=
    ⟨v.pd,v.ud,v.pz,v.range,r.edge,pk,div_mul_cancel₀ _ v.pz.ne',v.nt,v.ut,req,
      r.nE,r.et,r.nP,req.symm ▸ v.room,by linarith only [var],
      by linarith only [r.budget,r.nP]⟩
  rcases le_total (k/z) 1.35 with lo|hi
  · obtain ⟨a',x⟩ := frame.low (e:=0) (H:=H) lo (le_refl 0) (le_refl 0) r.nJ
    have j := r.apply_claim pk x
    rw [paid_eq] at j
    exact ⟨(div_le_iff₀ v.pz).mp lo,by simpa using j⟩
  exfalso
  rcases le_total z 0.05 with small|large
  · obtain ⟨a',x⟩ := frame.near (e:=0) (H:=H) hi small (le_refl 0) (le_refl 0) r.nJ
    linarith only [r.bad,r.apply_claim pk x]
  have lk := (le_div_iff₀ v.pz).mp hi
  have uk := (div_le_iff₀ v.pz).mp frame.ua
  have nc : c ≤ 1 := by linarith only [lk,v.pz,r.edge]
  rcases regions v d large lk uk with ⟨h,uh,u⟩|⟨lz,lk,lt⟩
  · obtain ⟨pay,p⟩ := covered frame r.nc nc r.nJ
      (by linarith only [r.budget]) (by linarith only [frame.room,d]) uh
      (by linarith only [d]) (damp frame (v.sharp d)) u
    have y := r.apply_claim pk (a:=pay) (R:=0) (by simpa using p)
    linarith only [r.bad,y]
  have cap : k ≤ 1/2 := by linarith only [uk,v.sharp d]
  have t : Chord.Range δ z γ k c T m :=
    ⟨v.nd,v.pz.le,pk,cap,r.edge,nc,by unfold Chord.slope; linarith only [v.ud,lk],
      core_price frame lz,by linarith only [v.av,v.nh,v.safe,v.nt,v.ud],lt⟩
  obtain ⟨b,u⟩ := Chord.Prune.uniform v.pd v.ud lz
    (by linarith only [v.sharp d]) lk (by linarith only [cap])
  have s := t.offer u (e:=0) (H:=H) frame.deal r.nP r.nE (le_refl 0) (le_refl 0) r.nJ
  linarith only [r.bad,Boost.apply_charge r cp am pk s]


lemma tight {q j n b S u : ℝ} (h : Savings.Gain.Data z q j n b S u)
    (sz : b+4*n ≤ 1.35*z) :
    1.94*q^2 + 0.84*(z^2-q^2) ≤ z^2+u := by
  have hi : q+3*n ≤ 1.35*z := by linarith only [h.cover,sz,h.size]
  rcases h.alternative with t|t
  · linarith only [t,mul_le_mul_of_nonneg_right hi h.nq,
      mul_nonneg h.nq (sub_nonneg.mpr h.row),congrArg (·*n) h.size,
      sq_nonneg q,sq_nonneg n,sq_nonneg (z-q)]
  have d : 4*j^2*n/S ≤ j*n := by
    apply (div_le_iff₀ (by linarith only [h.sig] : 0 < S)).mpr
    linarith only [mul_le_mul_of_nonneg_right (show 4*j ≤ S by
        linarith only [h.size,h.nn,h.sig,h.cap,h.row]) (mul_nonneg h.nj h.nn)]
  linarith only [t (1/2),d,congrArg (·*n) h.size,mul_le_mul_of_nonneg_right sz h.nn,
    sq_nonneg (1.35*z-q-6*n),sq_nonneg z,sq_nonneg q,mul_nonneg h.nq (sub_nonneg.mpr h.row)]

def speed (d z q : ℝ) := (2-(2.5-0.44*d)*q)*q+(1-0.16*d)*(z^2-q^2)

structure Offer (D : Arcs V W) (G : Web V) (Y : Finset V) (w l : V → ℝ)
    (δ z T d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+ask δ z T*D.defect Y w l+d*loss δ z T (ask δ z T)

lemma cheap [Fintype V] (v : D.Pattern G Y C w δ) (q : D.total ≤ z)
    (paid : z ≤ D.total+ask δ z T*D.defect Y w l) : Offer D G Y w l δ z T 0 := by
  refine ⟨v.toValid,Or.inl rfl,q,?_,by simpa using paid⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  unfold speed
  linarith only [a,Savings.half v]


lemma finish [Fintype V] (h : System G X w l δ a) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+0))
    (v : Zone δ A (∑ i ∈ X,w i*surplus G X w z i) m T z) (bound : 70*δ ≤ 1) (am : (a:ℝ) ≤ m)
    (r : Chart G Y w (price G X Y w l z (ask δ z T) 0 0 t) t g δ 0.49998 P D)
    (s : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Offer D' G Y w l δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have nd := v.nd.le
  have pz := v.pz
  have uz := v.range
  let γ := ask δ z T
  have ng : 0 ≤ γ := nonneg_of_mul_nonneg_right
    ((show 0 ≤ δ*(2+T) by have := v.nt; positivity).trans
      (ask_high nd sd v.nt pz.le uz)) (sub_pos.mpr sd)
  have pw := h.pos.mono sub
  rcases le_total z D.total with m|m
  · obtain ⟨E,b,q,_⟩ := r.pat.thin sd.le pz m
    exact ⟨E,0,cheap b q.le (q.symm.le.trans (le_add_of_nonneg_right
      (mul_nonneg ng (b.defect_nn fun i hi => h.len _ (sub hi)))))⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ 0 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,cheap r.pat m (by simpa using ok)⟩
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  have y : Survey G X Y w l t δ c k (1+0) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,nd,sd.le⟩
  have pr : Plan G X Y w l t g δ z γ 0 0 c k 0 T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,s,pz.le,ng,le_rfl,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  obtain ⟨sm,paid⟩ := quote v bound h.cap am pr var rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,m,?_,by simpa only [one_mul] using paid⟩
  have u := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat s (by linarith : δ ≤ 0.06) m (by linarith : z ≤ 0.224)
    (by linarith only [u,pz])
  have en := tight sav (by linarith only [u])
  unfold speed
  linarith only [en,sq_nonneg D.total]


theorem arrange [Fintype W] (h : System G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (v : Offer D G Y w l δ z T d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d z D.total ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  have t : 0 ≤ D.margin Y w (surplus G X w z) :=
    v.valid.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  refine ⟨R,e,?_⟩
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,t,v.gain]


def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.625*lengthCost X w l ≤ 1

lemma from_system (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ld : 0.00625 ≤ δ) (ud : δ ≤ 0.025) (ba : 2 ≤ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2*δ)
    (range : Safe G X w l a) (pz : 0 < z) :
    Zone δ (energy G X w a) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  refine ⟨ld,ud,(show (2 : ℝ) ≤ a by exact_mod_cast ba).trans ge,
    len_nonneg h.pos.nn h.len,h.energy_nn (by omega),range,pz,?_,?_,?_⟩
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · unfold energy
    linarith only [up,e]
  · linarith only [e,h.test]


section
open Multiply
variable [Fintype V] {n : ℕ} [NeZero n]

lemma obtain_offer (hs : System (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ a)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+0))
    (v : Zone δ A (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z)
    (bound : 70*δ ≤ 1) (am : (a:ℝ) ≤ m) (big : 200 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Offer D (extend G n) (Multiply.copies Y n) (divide w n) (same l n) δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let γ := ask δ z T
  have ng : 0 ≤ γ := nonneg_of_mul_nonneg_right
    ((show 0 ≤ δ*(2+T) by have := v.nt; have := v.nd; positivity).trans
      (ask_high v.nd.le sd v.nt v.pz.le v.range)) (sub_pos.mpr sd)
  let L := price (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) z γ 0 0
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    simpa only [L,price,zero_mul,add_zero] using mul_nonneg ng (sub_nonneg.mpr (hs.len _ (sub' hi)))
  obtain ⟨t,g,P,D,r,s,c⟩ := Multiply.acquire G pw n L (continuous_price ..) pl
    (uniform_price w l z γ 0 0) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact finish hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide v bound am r s
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,v.pd,v.range,mul_le_mul_of_nonneg_left u v.nd.le]))

end

end Coast

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace March
open Bits
variable {δ z A T H m q d h k s x y f A' T' Δ : ℝ}

def α (δ : ℝ) := 1.042+2.78*δ
def β (δ : ℝ) := 0.708+0.67*δ
def ε (δ : ℝ) := 1.397+36.94*δ
def τ (δ : ℝ) := 0.896+16.72*δ

def phi (δ A T : ℝ) := A*(α δ+β δ*A)+T*(2.0716+ε δ*A+τ δ*T)

def spend (δ z T : ℝ) := (0.32*z+1.16*δ)*z+0.017*δ+0.429*Fold.ask δ z T*T

def den (δ z : ℝ) := (1-δ)*(1-0.4*z)
def askN (z T : ℝ) := (2+T)*(1+z)
def spentN (δ z T : ℝ) :=
  den δ z*((0.32*z+1.16*δ)*z+0.017*δ)+0.429*δ*askN z T*T

def gain (δ V T z h : ℝ) :=
  h*(δ*(α δ+ε δ*T)+2*β δ*V)-(δ*(2.0716+2*τ δ*T)+ε δ*V)+δ*z*(h*(ε δ-β δ*h)-τ δ)

def basis0 (δ z T V : ℝ) :=
  (den δ z-spentN δ z T)*gain δ V T z (2-2.06*z)-spentN δ z T
def basis1 (δ z T V : ℝ) := gain δ V T z (2-2.5*z)
def basis2 (δ z T V : ℝ) :=
  (den δ z-spentN δ z T)*(δ*(2.0716+τ δ*T)+τ δ*V)-δ*askN z T

def height (δ z T x y : ℝ) :=
  x*(z*z-δ*(2*δ+(0-1+2.31*T)*z))+y*δ*(2*z-2*δ)
def guard (δ z T : ℝ) := δ*(1+2*δ-z-(1.625-2.31*z)*T)-z*z

def newA (δ z q : ℝ) := 1-δ+δ*δ-2*q-z*z+3.5*q*q
def open0 (δ z : ℝ) := 1.74399-phi δ (newA δ z (z+0.744*δ)) (z+0.744*δ)
def open1 (δ z : ℝ) := 1-newA δ z (z+0.744*δ)-1.625*(z+0.744*δ)
def cv (x : ℕ) : ℝ := x*0.00001


def term0 (swing line cost : ℕ) (B : Block 3) : Bool :=
  let b := 240
  let a0 := Pack.const 1
  let a1 := Pack.aff b 28 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 28 1 1)
  let a4 := a3.minus a1
  let a5 := Pack.const 2
  let a6 := Pack.aff b 4 (B 1).1 (B 1).2
  let a7 := a5.times a6
  let a8 := a0.times (Pack.const 500000)
  let a9 := a8.times (Pack.aff b 4 1 1)
  let a10 := a9.minus a7
  let a11 := a4.times a10
  let a12 := Pack.const 8
  let a13 := a12.times a6
  let a14 := Pack.const 29
  let a15 := a14.times a1
  let a16 := a13.times (Pack.aff b 28 1 1)
  let a17 := a15.times (Pack.aff b 4 1 1)
  let a18 := a16.plus a17
  let a19 := a18.times a6
  let a20 := Pack.const 17
  let a21 := a20.times a1
  let a22 := a21.times (Pack.const 2500)
  let a23 := a22.times (Pack.aff b 4 1 1)
  let a24 := a23.times (Pack.aff b 4 1 1)
  let a25 := a19.plus a24
  let a26 := a11.times a25
  let a27 := Pack.const 429
  let a28 := a27.times a1
  let a29 := Pack.const 2
  let a30 := Pack.aff b 1 (B 2).1 (B 2).2
  let a31 := a29.times (Pack.const 100000)
  let a32 := a31.times (Pack.aff b 1 1 1)
  let a33 := a32.plus a30
  let a34 := a2.times (Pack.aff b 4 1 1)
  let a35 := a34.plus a6
  let a36 := a33.times a35
  let a37 := a28.times a36
  let a38 := a37.times a30
  let a39 := a26.times (Pack.const 8)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.times (Pack.aff b 1 1 1)
  let a42 := a38.times (Pack.aff b 28 1 1)
  let a43 := a42.times (Pack.aff b 4 1 1)
  let a44 := a43.times (Pack.aff b 4 1 1)
  let a45 := a41.plus a44
  let a46 := a11.times (Pack.const 2000000000000)
  let a47 := a46.times (Pack.aff b 28 1 1)
  let a48 := a47.times (Pack.aff b 4 1 1)
  let a49 := a48.times (Pack.aff b 4 1 1)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.minus a45
  let a53 := Pack.const 103
  let a54 := a53.times a6
  let a55 := a29.times (Pack.const 5000000)
  let a56 := a55.times (Pack.aff b 4 1 1)
  let a57 := a56.minus a54
  let a58 := Pack.const 521
  let a59 := Pack.const 139
  let a60 := a59.times a1
  let a61 := a58.times (Pack.const 10000)
  let a62 := a61.times (Pack.aff b 28 1 1)
  let a63 := a62.plus a60
  let a64 := Pack.const 1397
  let a65 := Pack.const 1847
  let a66 := a65.times a1
  let a67 := a64.times (Pack.const 5000)
  let a68 := a67.times (Pack.aff b 28 1 1)
  let a69 := a68.plus a66
  let a70 := a69.times a30
  let a71 := a63.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 1 1 1)
  let a73 := a72.plus a70
  let a74 := a1.times a73
  let a75 := Pack.const 177
  let a76 := Pack.const 67
  let a77 := a76.times a1
  let a78 := a75.times (Pack.const 40000)
  let a79 := a78.times (Pack.aff b 28 1 1)
  let a80 := a79.plus a77
  let a81 := a29.times a80
  let a82 := Pack.const swing
  let a83 := Pack.const 1
  let a84 := a82.times a83
  let a85 := a6.times a6
  let a86 := a29.times a1
  let a87 := Pack.const 0
  let a88 := a87.minus a0
  let a89 := Pack.const 231
  let a90 := a89.times a30
  let a91 := a88.times (Pack.const 10000000)
  let a92 := a91.times (Pack.aff b 1 1 1)
  let a93 := a92.plus a90
  let a94 := a93.times a6
  let a95 := a86.times (Pack.const 10000000)
  let a96 := a95.times (Pack.aff b 4 1 1)
  let a97 := a96.times (Pack.aff b 1 1 1)
  let a98 := a94.times (Pack.aff b 28 1 1)
  let a99 := a97.plus a98
  let a100 := a1.times a99
  let a101 := a85.times (Pack.const 10000000)
  let a102 := a101.times (Pack.aff b 28 1 1)
  let a103 := a102.times (Pack.aff b 28 1 1)
  let a104 := a103.times (Pack.aff b 1 1 1)
  let a105 := a100.times (Pack.aff b 4 1 1)
  let a106 := a104.minus a105
  let a107 := a84.times a106
  let a108 := Pack.const line
  let a109 := a108.times a83
  let a110 := a109.times a1
  let a111 := a29.times a6
  let a112 := a111.times (Pack.aff b 28 1 1)
  let a113 := a86.times (Pack.aff b 4 1 1)
  let a114 := a112.minus a113
  let a115 := a110.times a114
  let a116 := a115.times (Pack.const 10000000)
  let a117 := a116.times (Pack.aff b 4 1 1)
  let a118 := a117.times (Pack.aff b 1 1 1)
  let a119 := a107.plus a118
  let a120 := a81.times a119
  let a121 := a74.times (Pack.const 2000000000000)
  let a122 := a121.times (Pack.aff b 28 1 1)
  let a123 := a122.times (Pack.aff b 4 1 1)
  let a124 := a123.times (Pack.aff b 4 1 1)
  let a125 := a124.plus a120
  let a126 := a57.times a125
  let a127 := Pack.const 5179
  let a128 := Pack.const 112
  let a129 := Pack.const 418
  let a130 := a129.times a1
  let a131 := a128.times (Pack.const 20000)
  let a132 := a131.times (Pack.aff b 28 1 1)
  let a133 := a132.plus a130
  let a134 := a29.times a133
  let a135 := a134.times a30
  let a136 := a127.times (Pack.const 100000000)
  let a137 := a136.times (Pack.aff b 28 1 1)
  let a138 := a137.times (Pack.aff b 1 1 1)
  let a139 := a138.plus a135
  let a140 := a1.times a139
  let a141 := a69.times a119
  let a142 := a140.times (Pack.const 2000000000000)
  let a143 := a142.times (Pack.aff b 28 1 1)
  let a144 := a143.times (Pack.aff b 4 1 1)
  let a145 := a144.times (Pack.aff b 4 1 1)
  let a146 := a145.plus a141
  let a147 := a146.times (Pack.const 10000000)
  let a148 := a147.times (Pack.aff b 4 1 1)
  let a149 := a126.minus a148
  let a150 := a1.times a6
  let a151 := a80.times a57
  let a152 := a69.times (Pack.const 10000000)
  let a153 := a152.times (Pack.aff b 4 1 1)
  let a154 := a153.minus a151
  let a155 := a57.times a154
  let a156 := a133.times (Pack.const 100000000000000)
  let a157 := a156.times (Pack.aff b 4 1 1)
  let a158 := a157.times (Pack.aff b 4 1 1)
  let a159 := a155.minus a158
  let a160 := a150.times a159
  let a161 := a160.times (Pack.const 200000)
  let a162 := a161.times (Pack.aff b 28 1 1)
  let a163 := a162.times (Pack.aff b 1 1 1)
  let a164 := a149.plus a163
  let a165 := a52.times a164
  let a166 := a45.times (Pack.const 500000000000000000000000000000000000)
  let a167 := a166.times (Pack.aff b 28 1 1)
  let a168 := a167.times (Pack.aff b 28 1 1)
  let a169 := a168.times (Pack.aff b 28 1 1)
  let a170 := a169.times (Pack.aff b 4 1 1)
  let a171 := a170.times (Pack.aff b 4 1 1)
  let a172 := a171.times (Pack.aff b 4 1 1)
  let a173 := a172.times (Pack.aff b 1 1 1)
  let a174 := a165.minus a173
  let a175 := Pack.const cost
  let a176 := a175.times a83
  let a177 := a3.plus a86
  let a178 := a177.times (Pack.aff b 4 1 1)
  let a179 := a6.times (Pack.aff b 28 1 1)
  let a180 := a178.minus a179
  let a181 := Pack.const 13
  let a182 := a89.times a6
  let a183 := a181.times (Pack.const 1250000)
  let a184 := a183.times (Pack.aff b 4 1 1)
  let a185 := a184.minus a182
  let a186 := a185.times a30
  let a187 := a180.times (Pack.const 10000000)
  let a188 := a187.times (Pack.aff b 1 1 1)
  let a189 := a186.times (Pack.aff b 28 1 1)
  let a190 := a188.minus a189
  let a191 := a1.times a190
  let a192 := a191.times (Pack.aff b 4 1 1)
  let a193 := a192.minus a104
  let a194 := a176.times a193
  let a195 := a194.times (Pack.const 5000000000000000000000000000000000000)
  let a196 := a195.times (Pack.aff b 28 1 1)
  let a197 := a196.times (Pack.aff b 28 1 1)
  let a198 := a197.times (Pack.aff b 28 1 1)
  let a199 := a198.times (Pack.aff b 4 1 1)
  let a200 := a199.times (Pack.aff b 4 1 1)
  let a201 := a200.times (Pack.aff b 4 1 1)
  let a202 := a201.times (Pack.aff b 4 1 1)
  let a203 := a202.times (Pack.aff b 1 1 1)
  let a204 := a203.times (Pack.aff b 1 1 1)
  let a205 := a174.minus a204
  Pack.pass b 168 a205

lemma term0_ok (swing line cost : ℕ) : Proves 3 100000 (term0 swing line cost) (fun u => 0 ≤ basis0 (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv swing) (cv line)) - cv cost * guard (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![28,4,1]
  let b := 240
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 0
  have p2 := p0.scale 100000
  have p3 := p2.lift 0
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p6 := hr 1
  have p7 := p5.mul p6
  have p8 := p0.scale 500000
  have p9 := p8.lift 1
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := p4.mul p10
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p13 := p12.mul p6
  have p14 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p15 := p14.mul p1
  have p16 := p13.lift 0
  have p17 := p15.lift 1
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p18.mul p6
  have p20 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p21 := p20.mul p1
  have p22 := p21.scale 2500
  have p23 := p22.lift 1
  have p24 := p23.lift 1
  have p25 := p19.add p24 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p28 := p27.mul p1
  have p29 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p30 := hr 2
  have p31 := p29.scale 100000
  have p32 := p31.lift 2
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p2.lift 1
  have p35 := p34.add p6 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := p28.mul p36
  have p38 := p37.mul p30
  have p39 := p26.scale 8
  have p40 := p39.lift 2
  have p41 := p40.lift 2
  have p42 := p38.lift 0
  have p43 := p42.lift 1
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p11.scale 2000000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.lift 2
  have p52 := p51.sub p45 (by decide +kernel)
  have p53 := Cert.atom (x:=t) (s:=s) (b:=b) 103 50 2.06 (by norm_num)
  have p54 := p53.mul p6
  have p55 := p29.scale 5000000
  have p56 := p55.lift 1
  have p57 := p56.sub p54 (by decide +kernel)
  have p58 := Cert.atom (x:=t) (s:=s) (b:=b) 521 500 1.042 (by norm_num)
  have p59 := Cert.atom (x:=t) (s:=s) (b:=b) 139 50 2.78 (by norm_num)
  have p60 := p59.mul p1
  have p61 := p58.scale 10000
  have p62 := p61.lift 0
  have p63 := p62.add p60 (by decide +kernel)
  have p64 := Cert.atom (x:=t) (s:=s) (b:=b) 1397 1000 1.397 (by norm_num)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 1847 50 36.94 (by norm_num)
  have p66 := p65.mul p1
  have p67 := p64.scale 5000
  have p68 := p67.lift 0
  have p69 := p68.add p66 (by decide +kernel)
  have p70 := p69.mul p30
  have p71 := p63.scale 100000
  have p72 := p71.lift 2
  have p73 := p72.add p70 (by decide +kernel)
  have p74 := p1.mul p73
  have p75 := Cert.atom (x:=t) (s:=s) (b:=b) 177 250 0.708 (by norm_num)
  have p76 := Cert.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p77 := p76.mul p1
  have p78 := p75.scale 40000
  have p79 := p78.lift 0
  have p80 := p79.add p77 (by decide +kernel)
  have p81 := p29.mul p80
  have p82 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p83 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p84 := p82.mul p83
  have p85 := p6.mul p6
  have p86 := p29.mul p1
  have p87 := Cert.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p88 := p87.sub p0 (by decide +kernel)
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p90 := p89.mul p30
  have p91 := p88.scale 10000000
  have p92 := p91.lift 2
  have p93 := p92.add p90 (by decide +kernel)
  have p94 := p93.mul p6
  have p95 := p86.scale 10000000
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p94.lift 0
  have p99 := p97.add p98 (by decide +kernel)
  have p100 := p1.mul p99
  have p101 := p85.scale 10000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 2
  have p105 := p100.lift 1
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := p84.mul p106
  have p108 := Cert.atom (x:=t) (s:=s) (b:=b) line 1 (↑line) (by simp)
  have p109 := p108.mul p83
  have p110 := p109.mul p1
  have p111 := p29.mul p6
  have p112 := p111.lift 0
  have p113 := p86.lift 1
  have p114 := p112.sub p113 (by decide +kernel)
  have p115 := p110.mul p114
  have p116 := p115.scale 10000000
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p107.add p118 (by decide +kernel)
  have p120 := p81.mul p119
  have p121 := p74.scale 2000000000000
  have p122 := p121.lift 0
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.add p120 (by decide +kernel)
  have p126 := p57.mul p125
  have p127 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p128 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p129 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p130 := p129.mul p1
  have p131 := p128.scale 20000
  have p132 := p131.lift 0
  have p133 := p132.add p130 (by decide +kernel)
  have p134 := p29.mul p133
  have p135 := p134.mul p30
  have p136 := p127.scale 100000000
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p138.add p135 (by decide +kernel)
  have p140 := p1.mul p139
  have p141 := p69.mul p119
  have p142 := p140.scale 2000000000000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.scale 10000000
  have p148 := p147.lift 1
  have p149 := p126.sub p148 (by decide +kernel)
  have p150 := p1.mul p6
  have p151 := p80.mul p57
  have p152 := p69.scale 10000000
  have p153 := p152.lift 1
  have p154 := p153.sub p151 (by decide +kernel)
  have p155 := p57.mul p154
  have p156 := p133.scale 100000000000000
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p155.sub p158 (by decide +kernel)
  have p160 := p150.mul p159
  have p161 := p160.scale 200000
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p149.add p163 (by decide +kernel)
  have p165 := p52.mul p164
  have p166 := p45.scale 500000000000000000000000000000000000
  have p167 := p166.lift 0
  have p168 := p167.lift 0
  have p169 := p168.lift 0
  have p170 := p169.lift 1
  have p171 := p170.lift 1
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p165.sub p173 (by decide +kernel)
  have p175 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p176 := p175.mul p83
  have p177 := p3.add p86 (by decide +kernel)
  have p178 := p177.lift 1
  have p179 := p6.lift 0
  have p180 := p178.sub p179 (by decide +kernel)
  have p181 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p182 := p89.mul p6
  have p183 := p181.scale 1250000
  have p184 := p183.lift 1
  have p185 := p184.sub p182 (by decide +kernel)
  have p186 := p185.mul p30
  have p187 := p180.scale 10000000
  have p188 := p187.lift 2
  have p189 := p186.lift 0
  have p190 := p188.sub p189 (by decide +kernel)
  have p191 := p1.mul p190
  have p192 := p191.lift 1
  have p193 := p192.sub p104 (by decide +kernel)
  have p194 := p176.mul p193
  have p195 := p194.scale 5000000000000000000000000000000000000
  have p196 := p195.lift 0
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 1
  have p202 := p201.lift 1
  have p203 := p202.lift 2
  have p204 := p203.lift 2
  have p205 := p174.sub p204 (by decide +kernel)
  refine p205.yes (m:=168) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=28) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term1 (swing line cost : ℕ) (B : Block 3) : Bool :=
  let b := 142
  let a0 := Pack.const 2
  let a1 := Pack.const 5
  let a2 := Pack.aff b 2 (B 1).1 (B 1).2
  let a3 := a1.times a2
  let a4 := a0.times (Pack.const 200000)
  let a5 := a4.times (Pack.aff b 2 1 1)
  let a6 := a5.minus a3
  let a7 := Pack.aff b 8 (B 0).1 (B 0).2
  let a8 := Pack.const 521
  let a9 := Pack.const 139
  let a10 := a9.times a7
  let a11 := a8.times (Pack.const 10000)
  let a12 := a11.times (Pack.aff b 8 1 1)
  let a13 := a12.plus a10
  let a14 := Pack.const 1397
  let a15 := Pack.const 1847
  let a16 := a15.times a7
  let a17 := a14.times (Pack.const 5000)
  let a18 := a17.times (Pack.aff b 8 1 1)
  let a19 := a18.plus a16
  let a20 := Pack.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times a20
  let a22 := a13.times (Pack.const 100000)
  let a23 := a22.times (Pack.aff b 1 1 1)
  let a24 := a23.plus a21
  let a25 := a7.times a24
  let a26 := Pack.const 177
  let a27 := Pack.const 67
  let a28 := a27.times a7
  let a29 := a26.times (Pack.const 40000)
  let a30 := a29.times (Pack.aff b 8 1 1)
  let a31 := a30.plus a28
  let a32 := a0.times a31
  let a33 := Pack.const swing
  let a34 := Pack.const 1
  let a35 := a33.times a34
  let a36 := a2.times a2
  let a37 := a0.times a7
  let a38 := Pack.const 0
  let a39 := Pack.const 1
  let a40 := a38.minus a39
  let a41 := Pack.const 231
  let a42 := a41.times a20
  let a43 := a40.times (Pack.const 10000000)
  let a44 := a43.times (Pack.aff b 1 1 1)
  let a45 := a44.plus a42
  let a46 := a45.times a2
  let a47 := a37.times (Pack.const 10000000)
  let a48 := a47.times (Pack.aff b 2 1 1)
  let a49 := a48.times (Pack.aff b 1 1 1)
  let a50 := a46.times (Pack.aff b 8 1 1)
  let a51 := a49.plus a50
  let a52 := a7.times a51
  let a53 := a36.times (Pack.const 10000000)
  let a54 := a53.times (Pack.aff b 8 1 1)
  let a55 := a54.times (Pack.aff b 8 1 1)
  let a56 := a55.times (Pack.aff b 1 1 1)
  let a57 := a52.times (Pack.aff b 2 1 1)
  let a58 := a56.minus a57
  let a59 := a35.times a58
  let a60 := Pack.const line
  let a61 := a60.times a34
  let a62 := a61.times a7
  let a63 := a0.times a2
  let a64 := a63.times (Pack.aff b 8 1 1)
  let a65 := a37.times (Pack.aff b 2 1 1)
  let a66 := a64.minus a65
  let a67 := a62.times a66
  let a68 := a67.times (Pack.const 10000000)
  let a69 := a68.times (Pack.aff b 2 1 1)
  let a70 := a69.times (Pack.aff b 1 1 1)
  let a71 := a59.plus a70
  let a72 := a32.times a71
  let a73 := a25.times (Pack.const 2000000000000)
  let a74 := a73.times (Pack.aff b 8 1 1)
  let a75 := a74.times (Pack.aff b 2 1 1)
  let a76 := a75.times (Pack.aff b 2 1 1)
  let a77 := a76.plus a72
  let a78 := a6.times a77
  let a79 := Pack.const 5179
  let a80 := Pack.const 112
  let a81 := Pack.const 418
  let a82 := a81.times a7
  let a83 := a80.times (Pack.const 20000)
  let a84 := a83.times (Pack.aff b 8 1 1)
  let a85 := a84.plus a82
  let a86 := a0.times a85
  let a87 := a86.times a20
  let a88 := a79.times (Pack.const 100000000)
  let a89 := a88.times (Pack.aff b 8 1 1)
  let a90 := a89.times (Pack.aff b 1 1 1)
  let a91 := a90.plus a87
  let a92 := a7.times a91
  let a93 := a19.times a71
  let a94 := a92.times (Pack.const 2000000000000)
  let a95 := a94.times (Pack.aff b 8 1 1)
  let a96 := a95.times (Pack.aff b 2 1 1)
  let a97 := a96.times (Pack.aff b 2 1 1)
  let a98 := a97.plus a93
  let a99 := a98.times (Pack.const 400000)
  let a100 := a99.times (Pack.aff b 2 1 1)
  let a101 := a78.minus a100
  let a102 := a7.times a2
  let a103 := a31.times a6
  let a104 := a19.times (Pack.const 400000)
  let a105 := a104.times (Pack.aff b 2 1 1)
  let a106 := a105.minus a103
  let a107 := a6.times a106
  let a108 := a85.times (Pack.const 160000000000)
  let a109 := a108.times (Pack.aff b 2 1 1)
  let a110 := a109.times (Pack.aff b 2 1 1)
  let a111 := a107.minus a110
  let a112 := a102.times a111
  let a113 := a112.times (Pack.const 5000000)
  let a114 := a113.times (Pack.aff b 8 1 1)
  let a115 := a114.times (Pack.aff b 1 1 1)
  let a116 := a101.plus a115
  let a117 := Pack.const cost
  let a118 := a117.times a34
  let a119 := a39.times (Pack.const 100000)
  let a120 := a119.times (Pack.aff b 8 1 1)
  let a121 := a120.plus a37
  let a122 := a121.times (Pack.aff b 2 1 1)
  let a123 := a2.times (Pack.aff b 8 1 1)
  let a124 := a122.minus a123
  let a125 := Pack.const 13
  let a126 := a41.times a2
  let a127 := a125.times (Pack.const 1250000)
  let a128 := a127.times (Pack.aff b 2 1 1)
  let a129 := a128.minus a126
  let a130 := a129.times a20
  let a131 := a124.times (Pack.const 10000000)
  let a132 := a131.times (Pack.aff b 1 1 1)
  let a133 := a130.times (Pack.aff b 8 1 1)
  let a134 := a132.minus a133
  let a135 := a7.times a134
  let a136 := a135.times (Pack.aff b 2 1 1)
  let a137 := a136.minus a56
  let a138 := a118.times a137
  let a139 := a138.times (Pack.const 2000000000000)
  let a140 := a139.times (Pack.aff b 8 1 1)
  let a141 := a140.times (Pack.aff b 2 1 1)
  let a142 := a116.minus a141
  Pack.pass b 32 a142

lemma term1_ok (swing line cost : ℕ) : Proves 3 100000 (term1 swing line cost) (fun u => 0 ≤ basis1 (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv swing) (cv line)) - cv cost * guard (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![8,2,1]
  let b := 142
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p2 := hr 1
  have p3 := p1.mul p2
  have p4 := p0.scale 200000
  have p5 := p4.lift 1
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := hr 0
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) 521 500 1.042 (by norm_num)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 139 50 2.78 (by norm_num)
  have p10 := p9.mul p7
  have p11 := p8.scale 10000
  have p12 := p11.lift 0
  have p13 := p12.add p10 (by decide +kernel)
  have p14 := Cert.atom (x:=t) (s:=s) (b:=b) 1397 1000 1.397 (by norm_num)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 1847 50 36.94 (by norm_num)
  have p16 := p15.mul p7
  have p17 := p14.scale 5000
  have p18 := p17.lift 0
  have p19 := p18.add p16 (by decide +kernel)
  have p20 := hr 2
  have p21 := p19.mul p20
  have p22 := p13.scale 100000
  have p23 := p22.lift 2
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := p7.mul p24
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) 177 250 0.708 (by norm_num)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p28 := p27.mul p7
  have p29 := p26.scale 40000
  have p30 := p29.lift 0
  have p31 := p30.add p28 (by decide +kernel)
  have p32 := p0.mul p31
  have p33 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p34 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p35 := p33.mul p34
  have p36 := p2.mul p2
  have p37 := p0.mul p7
  have p38 := Cert.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p40 := p38.sub p39 (by decide +kernel)
  have p41 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p42 := p41.mul p20
  have p43 := p40.scale 10000000
  have p44 := p43.lift 2
  have p45 := p44.add p42 (by decide +kernel)
  have p46 := p45.mul p2
  have p47 := p37.scale 10000000
  have p48 := p47.lift 1
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p49.add p50 (by decide +kernel)
  have p52 := p7.mul p51
  have p53 := p36.scale 10000000
  have p54 := p53.lift 0
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p52.lift 1
  have p58 := p56.sub p57 (by decide +kernel)
  have p59 := p35.mul p58
  have p60 := Cert.atom (x:=t) (s:=s) (b:=b) line 1 (↑line) (by simp)
  have p61 := p60.mul p34
  have p62 := p61.mul p7
  have p63 := p0.mul p2
  have p64 := p63.lift 0
  have p65 := p37.lift 1
  have p66 := p64.sub p65 (by decide +kernel)
  have p67 := p62.mul p66
  have p68 := p67.scale 10000000
  have p69 := p68.lift 1
  have p70 := p69.lift 2
  have p71 := p59.add p70 (by decide +kernel)
  have p72 := p32.mul p71
  have p73 := p25.scale 2000000000000
  have p74 := p73.lift 0
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.add p72 (by decide +kernel)
  have p78 := p6.mul p77
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p80 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p81 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p82 := p81.mul p7
  have p83 := p80.scale 20000
  have p84 := p83.lift 0
  have p85 := p84.add p82 (by decide +kernel)
  have p86 := p0.mul p85
  have p87 := p86.mul p20
  have p88 := p79.scale 100000000
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.add p87 (by decide +kernel)
  have p92 := p7.mul p91
  have p93 := p19.mul p71
  have p94 := p92.scale 2000000000000
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 1
  have p98 := p97.add p93 (by decide +kernel)
  have p99 := p98.scale 400000
  have p100 := p99.lift 1
  have p101 := p78.sub p100 (by decide +kernel)
  have p102 := p7.mul p2
  have p103 := p31.mul p6
  have p104 := p19.scale 400000
  have p105 := p104.lift 1
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p6.mul p106
  have p108 := p85.scale 160000000000
  have p109 := p108.lift 1
  have p110 := p109.lift 1
  have p111 := p107.sub p110 (by decide +kernel)
  have p112 := p102.mul p111
  have p113 := p112.scale 5000000
  have p114 := p113.lift 0
  have p115 := p114.lift 2
  have p116 := p101.add p115 (by decide +kernel)
  have p117 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p118 := p117.mul p34
  have p119 := p39.scale 100000
  have p120 := p119.lift 0
  have p121 := p120.add p37 (by decide +kernel)
  have p122 := p121.lift 1
  have p123 := p2.lift 0
  have p124 := p122.sub p123 (by decide +kernel)
  have p125 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p126 := p41.mul p2
  have p127 := p125.scale 1250000
  have p128 := p127.lift 1
  have p129 := p128.sub p126 (by decide +kernel)
  have p130 := p129.mul p20
  have p131 := p124.scale 10000000
  have p132 := p131.lift 2
  have p133 := p130.lift 0
  have p134 := p132.sub p133 (by decide +kernel)
  have p135 := p7.mul p134
  have p136 := p135.lift 1
  have p137 := p136.sub p56 (by decide +kernel)
  have p138 := p118.mul p137
  have p139 := p138.scale 2000000000000
  have p140 := p139.lift 0
  have p141 := p140.lift 1
  have p142 := p116.sub p141 (by decide +kernel)
  refine p142.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term2 (swing line cost : ℕ) (B : Block 3) : Bool :=
  let b := 213
  let a0 := Pack.const 1
  let a1 := Pack.aff b 24 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 24 1 1)
  let a4 := a3.minus a1
  let a5 := Pack.const 2
  let a6 := Pack.aff b 4 (B 1).1 (B 1).2
  let a7 := a5.times a6
  let a8 := a0.times (Pack.const 500000)
  let a9 := a8.times (Pack.aff b 4 1 1)
  let a10 := a9.minus a7
  let a11 := a4.times a10
  let a12 := Pack.const 8
  let a13 := a12.times a6
  let a14 := Pack.const 29
  let a15 := a14.times a1
  let a16 := a13.times (Pack.aff b 24 1 1)
  let a17 := a15.times (Pack.aff b 4 1 1)
  let a18 := a16.plus a17
  let a19 := a18.times a6
  let a20 := Pack.const 17
  let a21 := a20.times a1
  let a22 := a21.times (Pack.const 2500)
  let a23 := a22.times (Pack.aff b 4 1 1)
  let a24 := a23.times (Pack.aff b 4 1 1)
  let a25 := a19.plus a24
  let a26 := a11.times a25
  let a27 := Pack.const 429
  let a28 := a27.times a1
  let a29 := Pack.const 2
  let a30 := Pack.aff b 1 (B 2).1 (B 2).2
  let a31 := a29.times (Pack.const 100000)
  let a32 := a31.times (Pack.aff b 1 1 1)
  let a33 := a32.plus a30
  let a34 := a2.times (Pack.aff b 4 1 1)
  let a35 := a34.plus a6
  let a36 := a33.times a35
  let a37 := a28.times a36
  let a38 := a37.times a30
  let a39 := a26.times (Pack.const 8)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.times (Pack.aff b 1 1 1)
  let a42 := a38.times (Pack.aff b 24 1 1)
  let a43 := a42.times (Pack.aff b 4 1 1)
  let a44 := a43.times (Pack.aff b 4 1 1)
  let a45 := a41.plus a44
  let a46 := a11.times (Pack.const 2000000000000)
  let a47 := a46.times (Pack.aff b 24 1 1)
  let a48 := a47.times (Pack.aff b 4 1 1)
  let a49 := a48.times (Pack.aff b 4 1 1)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.minus a45
  let a53 := Pack.const 5179
  let a54 := Pack.const 112
  let a55 := Pack.const 418
  let a56 := a55.times a1
  let a57 := a54.times (Pack.const 20000)
  let a58 := a57.times (Pack.aff b 24 1 1)
  let a59 := a58.plus a56
  let a60 := a59.times a30
  let a61 := a53.times (Pack.const 100000000)
  let a62 := a61.times (Pack.aff b 24 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a63.plus a60
  let a65 := a1.times a64
  let a66 := Pack.const swing
  let a67 := Pack.const 1
  let a68 := a66.times a67
  let a69 := a6.times a6
  let a70 := a29.times a1
  let a71 := Pack.const 0
  let a72 := a71.minus a0
  let a73 := Pack.const 231
  let a74 := a73.times a30
  let a75 := a72.times (Pack.const 10000000)
  let a76 := a75.times (Pack.aff b 1 1 1)
  let a77 := a76.plus a74
  let a78 := a77.times a6
  let a79 := a70.times (Pack.const 10000000)
  let a80 := a79.times (Pack.aff b 4 1 1)
  let a81 := a80.times (Pack.aff b 1 1 1)
  let a82 := a78.times (Pack.aff b 24 1 1)
  let a83 := a81.plus a82
  let a84 := a1.times a83
  let a85 := a69.times (Pack.const 10000000)
  let a86 := a85.times (Pack.aff b 24 1 1)
  let a87 := a86.times (Pack.aff b 24 1 1)
  let a88 := a87.times (Pack.aff b 1 1 1)
  let a89 := a84.times (Pack.aff b 4 1 1)
  let a90 := a88.minus a89
  let a91 := a68.times a90
  let a92 := Pack.const line
  let a93 := a92.times a67
  let a94 := a93.times a1
  let a95 := a29.times a6
  let a96 := a95.times (Pack.aff b 24 1 1)
  let a97 := a70.times (Pack.aff b 4 1 1)
  let a98 := a96.minus a97
  let a99 := a94.times a98
  let a100 := a99.times (Pack.const 10000000)
  let a101 := a100.times (Pack.aff b 4 1 1)
  let a102 := a101.times (Pack.aff b 1 1 1)
  let a103 := a91.plus a102
  let a104 := a59.times a103
  let a105 := a65.times (Pack.const 1000000000000)
  let a106 := a105.times (Pack.aff b 24 1 1)
  let a107 := a106.times (Pack.aff b 4 1 1)
  let a108 := a107.times (Pack.aff b 4 1 1)
  let a109 := a108.plus a104
  let a110 := a52.times a109
  let a111 := a1.times a36
  let a112 := a111.times (Pack.const 2500000000000000000000000000000000000)
  let a113 := a112.times (Pack.aff b 24 1 1)
  let a114 := a113.times (Pack.aff b 24 1 1)
  let a115 := a114.times (Pack.aff b 24 1 1)
  let a116 := a115.times (Pack.aff b 24 1 1)
  let a117 := a116.times (Pack.aff b 4 1 1)
  let a118 := a117.times (Pack.aff b 4 1 1)
  let a119 := a118.times (Pack.aff b 4 1 1)
  let a120 := a119.times (Pack.aff b 4 1 1)
  let a121 := a120.times (Pack.aff b 1 1 1)
  let a122 := a121.times (Pack.aff b 1 1 1)
  let a123 := a110.minus a122
  let a124 := Pack.const cost
  let a125 := a124.times a67
  let a126 := a3.plus a70
  let a127 := a126.times (Pack.aff b 4 1 1)
  let a128 := a6.times (Pack.aff b 24 1 1)
  let a129 := a127.minus a128
  let a130 := Pack.const 13
  let a131 := a73.times a6
  let a132 := a130.times (Pack.const 1250000)
  let a133 := a132.times (Pack.aff b 4 1 1)
  let a134 := a133.minus a131
  let a135 := a134.times a30
  let a136 := a129.times (Pack.const 10000000)
  let a137 := a136.times (Pack.aff b 1 1 1)
  let a138 := a135.times (Pack.aff b 24 1 1)
  let a139 := a137.minus a138
  let a140 := a1.times a139
  let a141 := a140.times (Pack.aff b 4 1 1)
  let a142 := a141.minus a88
  let a143 := a125.times a142
  let a144 := a143.times (Pack.const 250000000000000000000000000000)
  let a145 := a144.times (Pack.aff b 24 1 1)
  let a146 := a145.times (Pack.aff b 24 1 1)
  let a147 := a146.times (Pack.aff b 24 1 1)
  let a148 := a147.times (Pack.aff b 4 1 1)
  let a149 := a148.times (Pack.aff b 4 1 1)
  let a150 := a149.times (Pack.aff b 4 1 1)
  let a151 := a150.times (Pack.aff b 1 1 1)
  let a152 := a151.times (Pack.aff b 1 1 1)
  let a153 := a123.minus a152
  Pack.pass b 144 a153

lemma term2_ok (swing line cost : ℕ) : Proves 3 100000 (term2 swing line cost) (fun u => 0 ≤ basis2 (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv swing) (cv line)) - cv cost * guard (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![24,4,1]
  let b := 213
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 0
  have p2 := p0.scale 100000
  have p3 := p2.lift 0
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p6 := hr 1
  have p7 := p5.mul p6
  have p8 := p0.scale 500000
  have p9 := p8.lift 1
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := p4.mul p10
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p13 := p12.mul p6
  have p14 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p15 := p14.mul p1
  have p16 := p13.lift 0
  have p17 := p15.lift 1
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p18.mul p6
  have p20 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p21 := p20.mul p1
  have p22 := p21.scale 2500
  have p23 := p22.lift 1
  have p24 := p23.lift 1
  have p25 := p19.add p24 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p28 := p27.mul p1
  have p29 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p30 := hr 2
  have p31 := p29.scale 100000
  have p32 := p31.lift 2
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p2.lift 1
  have p35 := p34.add p6 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := p28.mul p36
  have p38 := p37.mul p30
  have p39 := p26.scale 8
  have p40 := p39.lift 2
  have p41 := p40.lift 2
  have p42 := p38.lift 0
  have p43 := p42.lift 1
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p11.scale 2000000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.lift 2
  have p52 := p51.sub p45 (by decide +kernel)
  have p53 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p56 := p55.mul p1
  have p57 := p54.scale 20000
  have p58 := p57.lift 0
  have p59 := p58.add p56 (by decide +kernel)
  have p60 := p59.mul p30
  have p61 := p53.scale 100000000
  have p62 := p61.lift 0
  have p63 := p62.lift 2
  have p64 := p63.add p60 (by decide +kernel)
  have p65 := p1.mul p64
  have p66 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p67 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p68 := p66.mul p67
  have p69 := p6.mul p6
  have p70 := p29.mul p1
  have p71 := Cert.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p72 := p71.sub p0 (by decide +kernel)
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p74 := p73.mul p30
  have p75 := p72.scale 10000000
  have p76 := p75.lift 2
  have p77 := p76.add p74 (by decide +kernel)
  have p78 := p77.mul p6
  have p79 := p70.scale 10000000
  have p80 := p79.lift 1
  have p81 := p80.lift 2
  have p82 := p78.lift 0
  have p83 := p81.add p82 (by decide +kernel)
  have p84 := p1.mul p83
  have p85 := p69.scale 10000000
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 2
  have p89 := p84.lift 1
  have p90 := p88.sub p89 (by decide +kernel)
  have p91 := p68.mul p90
  have p92 := Cert.atom (x:=t) (s:=s) (b:=b) line 1 (↑line) (by simp)
  have p93 := p92.mul p67
  have p94 := p93.mul p1
  have p95 := p29.mul p6
  have p96 := p95.lift 0
  have p97 := p70.lift 1
  have p98 := p96.sub p97 (by decide +kernel)
  have p99 := p94.mul p98
  have p100 := p99.scale 10000000
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p91.add p102 (by decide +kernel)
  have p104 := p59.mul p103
  have p105 := p65.scale 1000000000000
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.add p104 (by decide +kernel)
  have p110 := p52.mul p109
  have p111 := p1.mul p36
  have p112 := p111.scale 2500000000000000000000000000000000000
  have p113 := p112.lift 0
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 0
  have p117 := p116.lift 1
  have p118 := p117.lift 1
  have p119 := p118.lift 1
  have p120 := p119.lift 1
  have p121 := p120.lift 2
  have p122 := p121.lift 2
  have p123 := p110.sub p122 (by decide +kernel)
  have p124 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p125 := p124.mul p67
  have p126 := p3.add p70 (by decide +kernel)
  have p127 := p126.lift 1
  have p128 := p6.lift 0
  have p129 := p127.sub p128 (by decide +kernel)
  have p130 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p131 := p73.mul p6
  have p132 := p130.scale 1250000
  have p133 := p132.lift 1
  have p134 := p133.sub p131 (by decide +kernel)
  have p135 := p134.mul p30
  have p136 := p129.scale 10000000
  have p137 := p136.lift 2
  have p138 := p135.lift 0
  have p139 := p137.sub p138 (by decide +kernel)
  have p140 := p1.mul p139
  have p141 := p140.lift 1
  have p142 := p141.sub p88 (by decide +kernel)
  have p143 := p125.mul p142
  have p144 := p143.scale 250000000000000000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 0
  have p147 := p146.lift 0
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p123.sub p152 (by decide +kernel)
  refine p153.yes (m:=144) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term3 (swing cost : ℕ) (B : Block 3) : Bool :=
  let b := 150
  let a0 := Pack.const 174399
  let a1 := Pack.const 1
  let a2 := Pack.aff b 5 (B 0).1 (B 0).2
  let a3 := a1.times (Pack.const 100000)
  let a4 := a3.times (Pack.aff b 5 1 1)
  let a5 := a4.minus a2
  let a6 := a2.times a2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 5 1 1)
  let a9 := a8.plus a6
  let a10 := Pack.const 2
  let a11 := Pack.aff b 1 (B 1).1 (B 1).2
  let a12 := Pack.const 93
  let a13 := a12.times a2
  let a14 := a11.times (Pack.const 125)
  let a15 := a14.times (Pack.aff b 5 1 1)
  let a16 := a13.times (Pack.aff b 1 1 1)
  let a17 := a15.plus a16
  let a18 := a10.times a17
  let a19 := a9.times (Pack.aff b 1 1 1)
  let a20 := a18.times (Pack.const 800)
  let a21 := a20.times (Pack.aff b 5 1 1)
  let a22 := a19.minus a21
  let a23 := a11.times a11
  let a24 := a22.times (Pack.aff b 1 1 1)
  let a25 := a23.times (Pack.aff b 5 1 1)
  let a26 := a25.times (Pack.aff b 5 1 1)
  let a27 := a24.minus a26
  let a28 := Pack.const 7
  let a29 := a28.times a17
  let a30 := a29.times a17
  let a31 := a27.times (Pack.const 31250)
  let a32 := a31.plus a30
  let a33 := Pack.const 521
  let a34 := Pack.const 139
  let a35 := a34.times a2
  let a36 := a33.times (Pack.const 10000)
  let a37 := a36.times (Pack.aff b 5 1 1)
  let a38 := a37.plus a35
  let a39 := Pack.const 177
  let a40 := Pack.const 67
  let a41 := a40.times a2
  let a42 := a39.times (Pack.const 40000)
  let a43 := a42.times (Pack.aff b 5 1 1)
  let a44 := a43.plus a41
  let a45 := a44.times a32
  let a46 := a38.times (Pack.const 625000000000000)
  let a47 := a46.times (Pack.aff b 5 1 1)
  let a48 := a47.times (Pack.aff b 5 1 1)
  let a49 := a48.times (Pack.aff b 1 1 1)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.plus a45
  let a52 := a32.times a51
  let a53 := Pack.const 5179
  let a54 := Pack.const 1397
  let a55 := Pack.const 1847
  let a56 := a55.times a2
  let a57 := a54.times (Pack.const 5000)
  let a58 := a57.times (Pack.aff b 5 1 1)
  let a59 := a58.plus a56
  let a60 := a59.times a32
  let a61 := a53.times (Pack.const 625000000000000000)
  let a62 := a61.times (Pack.aff b 5 1 1)
  let a63 := a62.times (Pack.aff b 5 1 1)
  let a64 := a63.times (Pack.aff b 5 1 1)
  let a65 := a64.times (Pack.aff b 1 1 1)
  let a66 := a65.times (Pack.aff b 1 1 1)
  let a67 := a66.plus a60
  let a68 := Pack.const 112
  let a69 := Pack.const 418
  let a70 := a69.times a2
  let a71 := a68.times (Pack.const 20000)
  let a72 := a71.times (Pack.aff b 5 1 1)
  let a73 := a72.plus a70
  let a74 := a73.times a17
  let a75 := a74.times (Pack.const 50000000)
  let a76 := a75.times (Pack.aff b 5 1 1)
  let a77 := a76.times (Pack.aff b 1 1 1)
  let a78 := a67.plus a77
  let a79 := a17.times a78
  let a80 := a79.times (Pack.const 50000000)
  let a81 := a80.times (Pack.aff b 5 1 1)
  let a82 := a81.times (Pack.aff b 1 1 1)
  let a83 := a52.plus a82
  let a84 := a0.times (Pack.const 9765625000000000000000000000000)
  let a85 := a84.times (Pack.aff b 5 1 1)
  let a86 := a85.times (Pack.aff b 5 1 1)
  let a87 := a86.times (Pack.aff b 5 1 1)
  let a88 := a87.times (Pack.aff b 5 1 1)
  let a89 := a88.times (Pack.aff b 5 1 1)
  let a90 := a89.times (Pack.aff b 1 1 1)
  let a91 := a90.times (Pack.aff b 1 1 1)
  let a92 := a91.times (Pack.aff b 1 1 1)
  let a93 := a92.times (Pack.aff b 1 1 1)
  let a94 := a93.minus a83
  let a95 := Pack.const swing
  let a96 := Pack.const 1
  let a97 := a95.times a96
  let a98 := a11.times (Pack.aff b 5 1 1)
  let a99 := a2.times (Pack.aff b 1 1 1)
  let a100 := a98.minus a99
  let a101 := a97.times a100
  let a102 := a101.times (Pack.const 97656250000000000000000000)
  let a103 := a102.times (Pack.aff b 5 1 1)
  let a104 := a103.times (Pack.aff b 5 1 1)
  let a105 := a104.times (Pack.aff b 5 1 1)
  let a106 := a105.times (Pack.aff b 5 1 1)
  let a107 := a106.times (Pack.aff b 1 1 1)
  let a108 := a107.times (Pack.aff b 1 1 1)
  let a109 := a108.times (Pack.aff b 1 1 1)
  let a110 := a94.minus a109
  let a111 := Pack.const cost
  let a112 := a111.times a96
  let a113 := a2.times (Pack.const 100000)
  let a114 := a113.times (Pack.aff b 1 1 1)
  let a115 := a114.times (Pack.aff b 1 1 1)
  let a116 := a115.minus a25
  let a117 := Pack.const 3
  let a118 := a117.times a2
  let a119 := a118.times a11
  let a120 := a119.times (Pack.aff b 1 1 1)
  let a121 := a116.minus a120
  let a122 := a112.times a121
  let a123 := a122.times (Pack.const 976562500000000000000)
  let a124 := a123.times (Pack.aff b 5 1 1)
  let a125 := a124.times (Pack.aff b 5 1 1)
  let a126 := a125.times (Pack.aff b 5 1 1)
  let a127 := a126.times (Pack.aff b 5 1 1)
  let a128 := a127.times (Pack.aff b 1 1 1)
  let a129 := a128.times (Pack.aff b 1 1 1)
  let a130 := a110.minus a129
  Pack.pass b 30 a130

lemma term3_ok (swing cost : ℕ) : Proves 3 100000 (term3 swing cost) (fun u => 0 ≤ open0 (u 0) (u 1) - cv swing * (u 1-u 0) - cv cost * (u 0-u 1*u 1-3*u 0*u 1)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![5,1,1]
  let b := 150
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 174399 100000 1.74399 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := hr 0
  have p3 := p1.scale 100000
  have p4 := p3.lift 0
  have p5 := p4.sub p2 (by decide +kernel)
  have p6 := p2.mul p2
  have p7 := p5.scale 100000
  have p8 := p7.lift 0
  have p9 := p8.add p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p11 := hr 1
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 93 125 0.744 (by norm_num)
  have p13 := p12.mul p2
  have p14 := p11.scale 125
  have p15 := p14.lift 0
  have p16 := p13.lift 1
  have p17 := p15.add p16 (by decide +kernel)
  have p18 := p10.mul p17
  have p19 := p9.lift 1
  have p20 := p18.scale 800
  have p21 := p20.lift 0
  have p22 := p19.sub p21 (by decide +kernel)
  have p23 := p11.mul p11
  have p24 := p22.lift 1
  have p25 := p23.lift 0
  have p26 := p25.lift 0
  have p27 := p24.sub p26 (by decide +kernel)
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := p28.mul p17
  have p30 := p29.mul p17
  have p31 := p27.scale 31250
  have p32 := p31.add p30 (by decide +kernel)
  have p33 := Cert.atom (x:=t) (s:=s) (b:=b) 521 500 1.042 (by norm_num)
  have p34 := Cert.atom (x:=t) (s:=s) (b:=b) 139 50 2.78 (by norm_num)
  have p35 := p34.mul p2
  have p36 := p33.scale 10000
  have p37 := p36.lift 0
  have p38 := p37.add p35 (by decide +kernel)
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 177 250 0.708 (by norm_num)
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p41 := p40.mul p2
  have p42 := p39.scale 40000
  have p43 := p42.lift 0
  have p44 := p43.add p41 (by decide +kernel)
  have p45 := p44.mul p32
  have p46 := p38.scale 625000000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 1
  have p51 := p50.add p45 (by decide +kernel)
  have p52 := p32.mul p51
  have p53 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 1397 1000 1.397 (by norm_num)
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) 1847 50 36.94 (by norm_num)
  have p56 := p55.mul p2
  have p57 := p54.scale 5000
  have p58 := p57.lift 0
  have p59 := p58.add p56 (by decide +kernel)
  have p60 := p59.mul p32
  have p61 := p53.scale 625000000000000000
  have p62 := p61.lift 0
  have p63 := p62.lift 0
  have p64 := p63.lift 0
  have p65 := p64.lift 1
  have p66 := p65.lift 1
  have p67 := p66.add p60 (by decide +kernel)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p69 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p70 := p69.mul p2
  have p71 := p68.scale 20000
  have p72 := p71.lift 0
  have p73 := p72.add p70 (by decide +kernel)
  have p74 := p73.mul p17
  have p75 := p74.scale 50000000
  have p76 := p75.lift 0
  have p77 := p76.lift 1
  have p78 := p67.add p77 (by decide +kernel)
  have p79 := p17.mul p78
  have p80 := p79.scale 50000000
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p52.add p82 (by decide +kernel)
  have p84 := p0.scale 9765625000000000000000000000000
  have p85 := p84.lift 0
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.sub p83 (by decide +kernel)
  have p95 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p96 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p97 := p95.mul p96
  have p98 := p11.lift 0
  have p99 := p2.lift 1
  have p100 := p98.sub p99 (by decide +kernel)
  have p101 := p97.mul p100
  have p102 := p101.scale 97656250000000000000000000
  have p103 := p102.lift 0
  have p104 := p103.lift 0
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.lift 1
  have p110 := p94.sub p109 (by decide +kernel)
  have p111 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p112 := p111.mul p96
  have p113 := p2.scale 100000
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.sub p25 (by decide +kernel)
  have p117 := Cert.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p118 := p117.mul p2
  have p119 := p118.mul p11
  have p120 := p119.lift 1
  have p121 := p116.sub p120 (by decide +kernel)
  have p122 := p112.mul p121
  have p123 := p122.scale 976562500000000000000
  have p124 := p123.lift 0
  have p125 := p124.lift 0
  have p126 := p125.lift 0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 1
  have p130 := p110.sub p129 (by decide +kernel)
  refine p130.yes (m:=30) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term4 (swing cost : ℕ) (B : Block 3) : Bool :=
  let b := 68
  let a0 := Pack.const 1
  let a1 := Pack.aff b 3 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 3 1 1)
  let a4 := a3.minus a1
  let a5 := a1.times a1
  let a6 := a4.times (Pack.const 100000)
  let a7 := a6.times (Pack.aff b 3 1 1)
  let a8 := a7.plus a5
  let a9 := Pack.const 2
  let a10 := Pack.aff b 1 (B 1).1 (B 1).2
  let a11 := Pack.const 93
  let a12 := a11.times a1
  let a13 := a10.times (Pack.const 125)
  let a14 := a13.times (Pack.aff b 3 1 1)
  let a15 := a12.times (Pack.aff b 1 1 1)
  let a16 := a14.plus a15
  let a17 := a9.times a16
  let a18 := a8.times (Pack.aff b 1 1 1)
  let a19 := a17.times (Pack.const 800)
  let a20 := a19.times (Pack.aff b 3 1 1)
  let a21 := a18.minus a20
  let a22 := a10.times a10
  let a23 := a21.times (Pack.aff b 1 1 1)
  let a24 := a22.times (Pack.aff b 3 1 1)
  let a25 := a24.times (Pack.aff b 3 1 1)
  let a26 := a23.minus a25
  let a27 := Pack.const 7
  let a28 := a27.times a16
  let a29 := a28.times a16
  let a30 := a26.times (Pack.const 31250)
  let a31 := a30.plus a29
  let a32 := a0.times (Pack.const 312500000000000)
  let a33 := a32.times (Pack.aff b 3 1 1)
  let a34 := a33.times (Pack.aff b 3 1 1)
  let a35 := a34.times (Pack.aff b 1 1 1)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a31
  let a38 := Pack.const 13
  let a39 := a38.times a16
  let a40 := a39.times (Pack.const 3125000)
  let a41 := a40.times (Pack.aff b 3 1 1)
  let a42 := a41.times (Pack.aff b 1 1 1)
  let a43 := a37.minus a42
  let a44 := Pack.const swing
  let a45 := Pack.const 1
  let a46 := a44.times a45
  let a47 := a10.times (Pack.aff b 3 1 1)
  let a48 := a1.times (Pack.aff b 1 1 1)
  let a49 := a47.minus a48
  let a50 := a46.times a49
  let a51 := a50.times (Pack.const 31250)
  let a52 := a51.times (Pack.aff b 3 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a43.minus a53
  let a55 := Pack.const cost
  let a56 := a55.times a45
  let a57 := a1.times (Pack.const 100000)
  let a58 := a57.times (Pack.aff b 1 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a59.minus a24
  let a61 := Pack.const 3
  let a62 := a61.times a1
  let a63 := a62.times a10
  let a64 := a63.times (Pack.aff b 1 1 1)
  let a65 := a60.minus a64
  let a66 := a56.times a65
  let a67 := a54.times (Pack.const 16)
  let a68 := a66.times (Pack.const 5)
  let a69 := a68.times (Pack.aff b 3 1 1)
  let a70 := a67.minus a69
  Pack.pass b 9 a70

lemma term4_ok (swing cost : ℕ) : Proves 3 100000 (term4 swing cost) (fun u => 0 ≤ open1 (u 0) (u 1) - cv swing * (u 1-u 0) - cv cost * (u 0-u 1*u 1-3*u 0*u 1)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![3,1,1]
  let b := 68
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 0
  have p2 := p0.scale 100000
  have p3 := p2.lift 0
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p1.mul p1
  have p6 := p4.scale 100000
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p10 := hr 1
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 93 125 0.744 (by norm_num)
  have p12 := p11.mul p1
  have p13 := p10.scale 125
  have p14 := p13.lift 0
  have p15 := p12.lift 1
  have p16 := p14.add p15 (by decide +kernel)
  have p17 := p9.mul p16
  have p18 := p8.lift 1
  have p19 := p17.scale 800
  have p20 := p19.lift 0
  have p21 := p18.sub p20 (by decide +kernel)
  have p22 := p10.mul p10
  have p23 := p21.lift 1
  have p24 := p22.lift 0
  have p25 := p24.lift 0
  have p26 := p23.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p28 := p27.mul p16
  have p29 := p28.mul p16
  have p30 := p26.scale 31250
  have p31 := p30.add p29 (by decide +kernel)
  have p32 := p0.scale 312500000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 0
  have p35 := p34.lift 1
  have p36 := p35.lift 1
  have p37 := p36.sub p31 (by decide +kernel)
  have p38 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p39 := p38.mul p16
  have p40 := p39.scale 3125000
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p37.sub p42 (by decide +kernel)
  have p44 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p45 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p46 := p44.mul p45
  have p47 := p10.lift 0
  have p48 := p1.lift 1
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p46.mul p49
  have p51 := p50.scale 31250
  have p52 := p51.lift 0
  have p53 := p52.lift 1
  have p54 := p43.sub p53 (by decide +kernel)
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p56 := p55.mul p45
  have p57 := p1.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.lift 1
  have p60 := p59.sub p24 (by decide +kernel)
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p62 := p61.mul p1
  have p63 := p62.mul p10
  have p64 := p63.lift 1
  have p65 := p60.sub p64 (by decide +kernel)
  have p66 := p56.mul p65
  have p67 := p54.scale 16
  have p68 := p66.scale 5
  have p69 := p68.lift 0
  have p70 := p67.sub p69 (by decide +kernel)
  refine p70.yes (m:=9) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def region : Block 3 := ![(625,1429),(0,11500),(0,62000)]
def domain : Block 3 := ![(625,1429),(0,11500),(0,0)]

def check (b : ℕ → ℕ → ℕ → Block 3 → Bool) (f : ℕ → ℕ × ℕ × ℕ) (B : Block 3) (j : ℕ) :=
  decide ((f j).1+(f j).2.1 ≤ 100000) && b (f j).1 (f j).2.1 (f j).2.2 B
def start (b : ℕ → ℕ → Block 3 → Bool) (f : ℕ → ℕ × ℕ × ℕ) (B : Block 3) (j : ℕ) :=
  b (f j).1 (f j).2.2 B

def table0 : ℕ → ℕ × ℕ × ℕ
  | 0 => (100000,0,0)
  | 1 => (100000,0,7234)
  | 2 => (100000,0,5131)
  | 3 => (100000,0,8897)
  | 4 => (100000,0,8211)
  | 5 => (100000,0,10221)
  | 6 => (100000,0,12261)
  | 7 => (100000,0,14329)
  | 8 => (100000,0,15577)
  | 9 => (0,100000,10111)
  | 10 => (100000,0,18345)
  | 11 => (100000,0,19050)
  | 12 => (100000,0,18294)
  | 13 => (100000,0,15534)
  | 14 => (100000,0,20604)
  | 15 => (100000,0,500000)
  | _ => (100000,0,28741)

def ledger0 : Tree 3 :=
  (.fork 2 31000
    (.fork 1 5750
      (.fork 1 2875 (.fork 1 1437 (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork 1 8625
        (.fork 2 15500 (.leaf 0) (.leaf 1))
        (.fork 2 15500
          (.fork 1 10062 (.leaf 0) (.fork 2 7750 (.leaf 2) (.leaf 3)))
          (.fork 1 10062
            (.fork 2 23250 (.fork 2 19375 (.leaf 4) (.leaf 5)) (.fork 2 27125 (.leaf 6) (.leaf 7)))
            (.leaf 8)))))
    (.fork 1 5750
      (.fork 1 2875
        (.fork 2 46500
          (.leaf 0)
          (.fork 1 1437 (.leaf 9) (.fork 2 54250 (.leaf 0) (.fork 1 2156 (.leaf 10) (.leaf 11)))))
        (.fork 2 46500 (.leaf 0) (.leaf 12)))
      (.fork 2 46500 (.fork 1 8625 (.fork 2 38750 (.leaf 13) (.leaf 14)) (.leaf 15)) (.leaf 16))))

theorem pass0 : ledger0.run (check term0 table0) region = true := by decide +kernel

def table1 : ℕ → ℕ × ℕ × ℕ
  | 0 => (11401,88599,0)
  | _ => (100000,0,0)

def ledger1 : Tree 3 :=
  (.fork 1 5750 (.leaf 0) (.leaf 1))

theorem pass1 : ledger1.run (check term1 table1) region = true := by decide +kernel

def table2 : ℕ → ℕ × ℕ × ℕ
  | 0 => (57417,42583,0)
  | 1 => (59811,40189,47)
  | 2 => (100000,0,0)
  | 3 => (66248,33752,0)
  | 4 => (55398,44602,2654)
  | 5 => (100000,0,7421)
  | _ => (100000,0,10883)

def ledger2 : Tree 3 :=
  (.fork 1 5750
    (.fork 1 2875
      (.fork 1 1437 (.leaf 0) (.leaf 1))
      (.fork 2 31000 (.leaf 2) (.fork 1 4312 (.fork 2 46500 (.leaf 3) (.leaf 4)) (.leaf 5))))
    (.leaf 6))

theorem pass2 : ledger2.run (check term2 table2) region = true := by decide +kernel

def table3 : ℕ → ℕ × ℕ × ℕ
  | 0 => (107855,0,0)
  | 1 => (0,0,0)
  | _ => (0,0,100434)

def ledger3 : Tree 3 :=
  (.fork 1 5750 (.fork 1 2875 (.fork 1 1437 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 2))

theorem pass3 : ledger3.run (start term3 table3) domain = true := by decide +kernel

def table4 : ℕ → ℕ × ℕ × ℕ
  | _ => (5495,0,0)

def ledger4 : Tree 3 :=
  (.leaf 0)

theorem pass4 : ledger4.run (start term4 table4) domain = true := by decide +kernel


lemma cv_n (i : ℕ) : 0 ≤ cv i := by unfold cv; positivity

lemma verify (b : ℕ → ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a s i : ℕ, Proves 3 100000 (b a s i)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv a) (cv s)) -
        cv i*guard (u 0) (u 1) (u 2))) (m : ℕ → ℕ × ℕ × ℕ)
    (t : Tree 3) (ok : t.run (check b m) region = true)
    (ix : Inside 100000 region ![δ,z,T]) (pos : 0 ≤ guard δ z T) :
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ 0 ≤ j δ z T (height δ z T x y) := by
  refine Tree.good (P:=fun u => 0 ≤ guard (u 0) (u 1) (u 2) →
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧
      0 ≤ j (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) x y)) ?_ t ix ok pos
  intro u B a h c g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  refine ⟨cv (m a).1,cv (m a).2.1,cv_n _,cv_n _,?_,?_⟩
  · have n := Nat.cast_le (α:=ℝ) |>.mpr c.1
    unfold cv
    push_cast at n
    linarith
  · exact (mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ _ h c.2))


lemma opening_cert (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ)
    (r : ∀ a i : ℕ, Proves 3 100000 (b a i)
      (fun u => 0 ≤ j (u 0) (u 1) - cv a*((u 1)-(u 0)) - cv i*(u 0-u 1*u 1-3*u 0*u 1)))
    (m : ℕ → ℕ × ℕ × ℕ) (t : Tree 3) (ok : t.run (start b m) domain = true)
    (ix : Inside 100000 domain ![δ,z,0]) (lo : δ ≤ z) (hi : z^2+3*δ*z ≤ δ) :
    0 ≤ j δ z := by
  refine Tree.good (P:=fun u => u 0 ≤ u 1 → (u 1)^2+3*u 0*u 1 ≤ u 0 → 0 ≤ j (u 0) (u 1))
    ?_ t ix ok lo hi
  intro u B a h c g k
  have p := r (m a).1 (m a).2.2 _ _ h c
  linarith only [p,mul_nonneg (cv_n (m a).1) (sub_nonneg.mpr g),
    mul_nonneg (cv_n (m a).2.2) (sub_nonneg.mpr k)]

lemma op (ld : 0.00625 ≤ δ) (ud : 70*δ ≤ 1) (lo : δ ≤ z)
    (hi : z^2+3*δ*z ≤ δ) (uz : z ≤ 0.115) :
    0 ≤ open0 δ z ∧ 0 ≤ open1 δ z := by
  have i : Inside 100000 domain ![δ,z,0] := by
    intro i
    fin_cases i <;> norm_num [domain] <;> constructor <;> linarith
  exact ⟨opening_cert term3 open0 term3_ok _ _ pass3 i lo hi,
    opening_cert term4 open1 term4_ok _ _ pass4 i lo hi⟩

end March

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace March
open Bits
variable {δ z A T H m q d h k s x y f A' T' Δ : ℝ}

open Fold
structure Price (δ : ℝ) : Prop where
  lb : 0.00625 ≤ δ
  ub : 70*δ ≤ 1

namespace Price
variable (p : Price δ)
include p
lemma nd : 0 < δ := by linarith only [p.lb]
lemma top : δ ≤ 0.01429 := by linarith only [p.ub]
lemma sd : δ < 1 := by linarith only [p.ub]
lemma al : 1 ≤ α δ := by unfold α; linarith only [p.lb]
lemma b0 : 0.7 ≤ β δ := by unfold β; linarith only [p.lb]
lemma b1 : β δ ≤ 0.72 := by unfold β; linarith only [p.top]
lemma e0 : 0 ≤ ε δ := by unfold ε; linarith only [p.lb]
lemma e1 : ε δ ≤ 1.93 := by unfold ε; linarith only [p.top]
lemma t0 : 1 ≤ τ δ := by unfold τ; linarith only [p.lb]
lemma et : τ δ ≤ ε δ := by unfold τ ε; linarith only [p.lb]

lemma nn (na : 0 ≤ A) (nt : 0 ≤ T) : 0 ≤ phi δ A T := by
  unfold phi α β ε τ
  have := p.nd
  positivity

lemma mono (na : 0 ≤ A') (nt : 0 ≤ T') (le : A' ≤ A) (lt : T' ≤ T) :
    phi δ A' T' ≤ phi δ A T := by
  have h : 0 ≤ β δ := by linarith only [p.b0]
  have s : 0 ≤ τ δ := by linarith only [p.t0]
  unfold phi
  exact add_le_add
    (mul_le_mul le (by gcongr) (by linarith only [p.al,mul_nonneg h na]) (na.trans le))
    (mul_le_mul lt (by have := p.e0; gcongr) (by linarith only [mul_nonneg p.e0 na,mul_nonneg s nt])
      (nt.trans lt))

lemma cap (na : 0 ≤ A) (nt : 0 ≤ T) (u : A+1.625*T ≤ 1) : phi δ A T ≤ 1.98 := by
  have a : α δ ≤ 1.09 := by unfold α; linarith only [p.top]
  have t : τ δ ≤ 1.14 := by unfold τ; linarith only [p.top]
  have xa : α δ+β δ*A ≤ 1.09+0.72*A := add_le_add a (mul_le_mul_of_nonneg_right p.b1 na)
  have xt : 2.0716+ε δ*A+τ δ*T ≤ 2.0716+1.93*A+1.14*T :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right p.e1 na))
      (mul_le_mul_of_nonneg_right t nt)
  unfold phi
  linarith only [u,mul_le_mul_of_nonneg_left u na,mul_le_mul_of_nonneg_left u nt,
    mul_le_mul_of_nonneg_left xa na,mul_le_mul_of_nonneg_left xt nt,
    na,nt,mul_nonneg na nt,sq_nonneg T,sq_nonneg A]

end Price


lemma Price.rise (p : Price δ) (lz : 0 ≤ z) (uz : z ≤ 0.115)
    (up : k ≤ 2.5) (r : x ≤ y) :
    gain δ x T z (2-k*z) ≤ gain δ y T z (2-k*z) := by
  have j : 1.7 ≤ 2-k*z := by linarith only [mul_le_mul up uz lz (by norm_num)]
  have f : 0 ≤ (2-k*z)*2*β δ-ε δ := by
    linarith only [mul_le_mul j p.b0 (by norm_num) (by linarith only [j] : 0 ≤ 2-k*z),p.e1]
  unfold gain
  linarith only [mul_nonneg f (sub_nonneg.mpr r)]

def benefit (δ A T z h : ℝ) :=
  h*(α δ+ε δ*T+2*β δ*A)-(2.0716+2*τ δ*T+ε δ*A)+z*(h*(ε δ-β δ*h)-τ δ)

lemma from_gain : gain δ (δ*A) T z h = δ*benefit δ A T z h := by
  unfold gain benefit
  ring

lemma Price.diff (p : Price δ) (na : 0 ≤ A) (nt : 0 ≤ T) (nq : 0 ≤ q) (uq : q ≤ z)
    (uz : z ≤ 0.115) (ne : 2 ≤ k) (up : k ≤ 2.5) :
    benefit δ A T z (2-k*z) ≤ benefit δ A T q (2-k*q) := by
  have zp := nq.trans uq
  have lz : 1.7 ≤ 2-k*z := by linarith only [mul_le_mul up uz zp (by norm_num)]
  have lq : 1.7 ≤ 2-k*q := by linarith only [mul_le_mul up (uq.trans uz) nq (by norm_num)]
  have hz : 2-k*z ≤ 2 := by linarith only [mul_nonneg (by linarith : 0 ≤ k) zp]
  have hq : 2-k*q ≤ 2 := by linarith only [mul_nonneg (by linarith : 0 ≤ k) nq]
  have b : ε δ-β δ*(2-k*z) ≤ 0.75 := by
    linarith only [p.e1,mul_le_mul p.b0 lz (by norm_num) (by linarith only [p.b0] : 0 ≤ β δ)]
  have rhs : (2-k*z)*(ε δ-β δ*(2-k*z))-τ δ ≤ 0.5 := by
    linarith only [p.t0,mul_le_mul_of_nonneg_left b
      (show 0 ≤ 2-k*z by linarith only [lz]),hz]
  have r : q*k*(β δ*((2-k*z)+(2-k*q))-ε δ) ≤ 0.84 := by
    have y : q*k ≤ 0.115*2.5 := mul_le_mul (uq.trans uz) up (by linarith) (by norm_num)
    have h : β δ*((2-k*z)+(2-k*q))-ε δ ≤ 2.88 := by
      linarith only [p.e0,mul_le_mul p.b1 (add_le_add hz hq)
        (by linarith only [lq,lz]) (by norm_num)]
    linarith only [y,mul_le_mul_of_nonneg_left h (mul_nonneg nq (by linarith : 0 ≤ k))]
  have a : 1 ≤ α δ+ε δ*T+2*β δ*A := by
    linarith only [p.al,mul_nonneg p.e0 nt,mul_nonneg (by linarith only [p.b0] : 0 ≤ β δ) na]
  have w : 0 ≤ k*(α δ+ε δ*T+2*β δ*A)-
      ((2-k*z)*(ε δ-β δ*(2-k*z))-τ δ)-
      q*k*(β δ*((2-k*z)+(2-k*q))-ε δ) := by
    linarith only [rhs,r,mul_le_mul ne a zero_le_one (by linarith : 0 ≤ k)]
  unfold benefit
  linarith only [mul_nonneg (sub_nonneg.mpr uq) w]

section
variable (p : Price δ) (r : Coast.Zone δ A H m T z)
include p r

lemma dn : 0 < den δ z :=
  mul_pos (sub_pos.mpr p.sd) (by linarith only [r.range])

lemma ask_eq : den δ z*ask δ z T = δ*askN z T := by
  change den δ z*(δ*(2+T)*(1+z)/den δ z) = _
  rw [mul_div_cancel₀ _ (dn p r).ne']
  unfold askN
  ring

lemma spent : spentN δ z T = den δ z*spend δ z T := by
  unfold spentN spend
  linarith only [congrArg (fun x => x*T) (ask_eq p r)]

omit p in
lemma sf : spend δ z T < 1 := by
  unfold spend
  linarith only [r.room,r.ud,r.nd,mul_le_mul_of_nonneg_left r.range r.nd.le,sq_nonneg z]

lemma ready : 0 < den δ z-spentN δ z T := by
  rw [spent p r]
  exact sub_pos.mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left (sf r) (dn p r))

lemma sf0 : 0 ≤ spend δ z T := by
  have pt : 0 < ask δ z T := by
    have n := r.nt
    have j := r.pz
    have e := p.nd
    exact div_pos (by positivity) (dn p r)
  have nt := r.nt
  have z1 := r.pz
  have pd := p.nd
  unfold spend
  positivity

lemma inside : Inside 100000 region ![δ,z,T] := by
  have u := r.sharp p.ub
  have g := p.top
  have f := p.lb
  have j := r.ut
  have a := r.pz
  have i := r.nt
  intro i
  fin_cases i <;> norm_num [region] <;> constructor <;> linarith

omit p in
lemma guarded : 0 ≤ guard δ z T := sub_nonneg.mpr r.weak

omit p in
lemma level (nx : 0 ≤ x) (ny : 0 ≤ y) (xy : x+y ≤ 1) :
    height δ z T x y ≤ δ*A := by
  have u : 2*z ≤ A+2*δ := by
    linarith only [r.av,r.nh,mul_le_mul_of_nonneg_right r.bm r.pz.le]
  unfold height
  linarith only [mul_le_mul_of_nonneg_left r.curve nx,
    mul_le_mul_of_nonneg_left u (mul_nonneg ny r.nd.le),
    mul_le_mul_of_nonneg_right xy (mul_nonneg r.nd.le r.na)]

end

section
variable (p : Price δ) (r : Coast.Zone δ A H m T z)
include p r

lemma tax (nq : 0 ≤ q) (uq : q ≤ z) :
    spend δ z T ≤ δ*(1-spend δ z T)*benefit δ A T q (2-2.06*q) := by
  obtain ⟨x,y,a,b,c,w⟩ := verify term0 basis0 term0_ok _ _ pass0 (inside p r) (guarded r)
  have e := p.rise (T:=T) (k:=2.06) r.pz.le (r.sharp p.ub) (by norm_num) (level r a b c)
  rw [from_gain] at e
  have y := p.diff r.na r.nt nq uq (r.sharp p.ub) (k:=2.06) (by norm_num) (by norm_num)
  unfold basis0 at w
  have l := (e.trans (mul_le_mul_of_nonneg_left y r.nd.le))
  have h := mul_le_mul_of_nonneg_left l (ready p r).le
  rw [spent p r] at w h
  apply le_of_mul_le_mul_left _ (dn p r)
  linarith only [w,h]

lemma free (nq : 0 ≤ q) (uq : q ≤ z) : 0 ≤ δ*benefit δ A T q (2-2.5*q) := by
  obtain ⟨x,y,a,b,c,w⟩ := verify term1 basis1 term1_ok _ _ pass1 (inside p r) (guarded r)
  have e := p.rise (T:=T) (k:=2.5) r.pz.le (r.sharp p.ub) le_rfl (level r a b c)
  rw [from_gain] at e
  exact (w.trans e).trans (mul_le_mul_of_nonneg_left
    (p.diff r.na r.nt nq uq (r.sharp p.ub) (by norm_num) le_rfl) p.nd.le)

def carry (δ A T : ℝ) := 2.0716+τ δ*T+τ δ*A

lemma paid : ask δ z T ≤ δ*(1-spend δ z T)*carry δ A T := by
  obtain ⟨x,y,a,b,c,w⟩ := verify term2 basis2 term2_ok _ _ pass2 (inside p r) (guarded r)
  unfold basis2 at w
  have n : 0 ≤ τ δ := by linarith only [p.t0]
  have v := mul_le_mul_of_nonneg_left (level r a b c) (mul_nonneg (ready p r).le n)
  rw [spent p r] at w v
  apply le_of_mul_le_mul_left _ (dn p r)
  rw [ask_eq p r]
  unfold carry
  linarith only [w,v]

def speed (d q : ℝ) := 2-(2.5-0.44*d)*q

lemma kept (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) :
    d*spend δ z T ≤ δ*(1-d*spend δ z T)*benefit δ A T q (speed d q) := by
  rcases b with rfl|rfl
  · simpa [speed] using free p r nq uq
  · simpa [speed,show (2.5:ℝ)-0.44=2.06 by norm_num] using tax p r nq uq

lemma charged (b : d=0 ∨ d=1) :
    ask δ z T ≤ δ*(1-d*spend δ z T)*carry δ A T := by
  rcases b with rfl|rfl
  · have k : 0 ≤ carry δ A T := by
      have u : 0 ≤ τ δ := by linarith only [p.t0]
      unfold carry
      linarith only [mul_nonneg u r.na,mul_nonneg u r.nt]
    linarith only [paid p r,mul_nonneg (mul_nonneg p.nd.le (sf0 p r)) k]
  simpa using paid p r

end

lemma payment (p : Price δ) (na : 0 ≤ A') (nt : 0 ≤ T') (nq : 0 ≤ q) (nd : 0 ≤ Δ)
    (ud : Δ ≤ T) (uh : h ≤ 2) (u : A'+h*q ≤ A) (v : T' = T+q-Δ) :
    q*benefit δ A T q h + Δ*carry δ A T ≤ phi δ A T-phi δ A' T' := by
  have g : A' ≤ A-h*q := by linarith
  have e := p.mono na nt g v.le
  have i : 0 ≤ τ δ := by linarith only [p.t0]
  have j : 0 ≤ A-h*q := na.trans g
  have k : 0 ≤ τ δ*(T-Δ+2*q)+ε δ*(A-h*q)-τ δ*A := by
    linarith only [mul_le_mul_of_nonneg_right p.et j, mul_nonneg i (sub_nonneg.mpr ud),
      mul_le_mul_of_nonneg_right uh (mul_nonneg i nq)]
  unfold benefit carry
  unfold phi at *
  linarith only [e,mul_nonneg nd k]

lemma rate (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) (uz : z ≤ 0.15) :
    1.625 ≤ speed d q ∧ speed d q ≤ 2 ∧ speed d q*q ≤ Coast.speed d z q := by
  have w := pow_le_pow_left₀ nq uq 2
  unfold speed Coast.speed
  rcases b with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> linarith only [nq,uq,uz,w]

theorem move (p : Price δ) (r : Coast.Zone δ A H m T z) (b : d=0 ∨ d=1)
    (na : 0 ≤ A') (nt : 0 ≤ T') (nq : 0 ≤ q) (uq : q ≤ z)
    (nd : 0 ≤ Δ) (ud : Δ ≤ T) (u : A'+Coast.speed d z q ≤ A)
    (v : T' = T+q-Δ) (k : z ≤ q+ask δ z T*Δ+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ A T-phi δ A' T') := by
  have s : 0 < 1-d*spend δ z T := by
    rcases b with rfl|rfl <;> linarith only [sf r]
  apply le_of_mul_le_mul_left _ s
  have w := rate b nq uq r.range
  have y := payment p na nt nq nd ud w.2.1 ((add_le_add_right w.2.2 A').trans u) v
  have e : loss δ z T (ask δ z T) = z*spend δ z T := rfl
  rw [e] at k
  linarith only [k,mul_le_mul_of_nonneg_left y (mul_nonneg p.nd.le s.le),
    mul_le_mul_of_nonneg_left (kept p r b nq uq) nq,mul_le_mul_of_nonneg_left (charged p r b) nd]

end March

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}
namespace March
open Arcs Coast
variable {z d T : ℝ}

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X, w i) ≤ (a:ℝ)+δ*phi δ (energy G X w a) (lengthCost X w l)

lemma reduce (h : System G X w l δ a) (pa : 0 < a) (p : Price δ)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.nd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact sm.trans (le_add_of_nonneg_right (mul_nonneg pd.le (p.nn (h.energy_nn pa) nn)))
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have c := p.cap (d.energy_nn pa) (len_nonneg d.pos.nn d.len) s
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (p : Price δ) :
    Target G X w l δ 1 := by
  have pd := p.nd
  have ud := p.top
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  unfold Target
  rw [Nat.cast_one]
  apply j.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pd.le)
  have gs := p.mono (A':=0) (by norm_num) nt n le_rfl
  simp only [phi,zero_mul,zero_add,mul_zero,add_zero] at gs
  refine le_trans ?_ gs
  linarith only [nt,mul_le_mul_of_nonneg_right ud nt,
    mul_le_mul_of_nonneg_right p.t0 (sq_nonneg (lengthCost X w l))]

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    System G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))

lemma go [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    {H m : ℝ} (p : Price δ) (u : Zone δ (energy G X w (a+1)) H m (lengthCost X w l) z)
    (v : Offer D G (row G X x) w l δ z (lengthCost X w l) d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := arrange h sub n mi v
  have t := v.valid.ordered_step h hx er
  have r := rate v.kind v.valid.total_nn v.small u.range
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    linarith only [u.safe,e,nd,s,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn]
  intro tail
  have m := move p u v.kind (t.energy_nn pa) (len_nonneg t.pos.nn t.len)
    v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) s e v.cost
  unfold Target at *
  rw [new_total D sub,n] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,m]


lemma skip [Fintype V] (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Price δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Next G X w l a δ := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.box box sub R,gap.update v.toReady sub,?_,?_⟩
  · unfold Safe at *
    linarith only [safe,s,sq_nonneg z,e,nd]
  intro tail
  have m := p.mono (t.energy_nn pa) (len_nonneg t.pos.nn t.len)
    (show _ ≤ energy G X w (a+1) by linarith only [s,sq_nonneg z])
    (show _ ≤ lengthCost X w l by linarith only [e,nd])
  unfold Target at *
  rw [new_total (Arcs.empty V) sub,n,empty_total] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,mul_le_mul_of_nonneg_left m p.nd.le,nz]


def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,u,back⟩ := s
  exact back (j t b g pa u)

lemma wide [Fintype V] (p : Price δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : System G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : 0 ≤ z) (uz : z ≤ 1)
    (total : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+0) := by
  apply Strong.make_wide h box mi nz uz p.nd (p:=0) le_rfl le_rfl (by simp) (by simpa)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  have s : Safe G U w l b := by
    unfold Safe at *
    linarith only [safe,e,len]
  have v := ih b ba t d (gap.mono sub) pb s
  have m := p.mono (t.energy_nn pb) (len_nonneg t.pos.nn t.len) e len
  unfold Target at v bad
  linarith only [v,lt_of_not_ge bad,mul_le_mul_of_nonneg_left m p.nd.le]


open Multiply

lemma positive [Fintype V] (p : Price δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 0 < a)
    (h : System G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l (a+1))
    (gt : ((a+1:ℕ):ℝ) < ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2*δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (pz : 0 < z) :
    Target G X w l δ (a+1) := by
  let N := 200
  have : NeZero N := ⟨by decide⟩
  suffices Target (extend G N) (copies X N) (divide w N) (same l N) δ (a+1) by
    simpa only [Target,Multiply.total,energy_eq,length_eq] using this
  have g := system h p.sd.le N
  have b := Multiply.box box N
  have t := Multiply.gap gap N
  have s : Safe (extend G N) (copies X N) (divide w N) (same l N) (a+1) := by
    simpa only [Safe,energy_eq,length_eq] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ copies X N,divide w N i := by
    simpa only [Multiply.total] using gt.le
  have l₂ : (∑ i ∈ copies X N,divide w N i) ≤ ((a+1:ℕ):ℝ)+2*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ i ∈ copies X N, 1+z ≤ load (extend G N) (copies X N) (divide w N) i := by
    intro i hi
    rw [fold_load, fold_divide]
    exact mi _ (member.mp hi)
  have v := from_system g mi' p.lb (by linarith only [p.top]) (by omega) l₁ l₂ s pz
  by_contra bad
  have full := wide p ih g b t s mi' pz.le (by linarith only [v.range]) l₁ bad
  obtain ⟨D,d,r⟩ := obtain_offer g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v p.ub l₁ le_rfl
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  rw [show copies (row G X x) N = row (extend G N) (copies X N) y from (row_eq G X y).symm] at r
  exact bad (solved (ih a (by omega)) pa (go g b t pa sub mass mi' p v r))


theorem holds (p : Price δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro V _ G X w l h box gap pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p
      have u : 0 < a := by omega
      apply reduce h pa p box ok
      intro v t b safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact solved (ih a (by omega)) u (skip t b gap safe u p hx n mi small)
      exact positive p ih u t b gap safe gt up hx n mi pz


def Credit (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ z : ℝ) :=
  D.Valid G Y w δ ∧ D.total=z+0.744*δ ∧
    D.total^2/2 ≤ D.returned G Y+gone G Y (w-D.pay)

lemma pattern [Fintype V] (v : D.Pattern G Y C w δ) (e : D.total=z+0.744*δ) :
    Credit D G Y w δ z := by
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  exact ⟨v.toValid,e,by linarith only [a,Savings.half v]⟩

lemma opening {A q : ℝ} (p : Price δ) (pz : δ ≤ z)
    (curve : z^2+3*δ*z ≤ δ) (eq : q=z+0.744*δ)
    (na : 0 ≤ A) (u : A+2*q+z^2-3.5*q^2 ≤ 1-δ+δ^2) :
    A+1.625*q ≤ 1 ∧ phi δ A q < 1.744 := by
  have uz : z ≤ 0.115 := by
    by_contra! j
    linarith only [curve,p.ub,mul_le_mul_of_nonneg_left j.le p.nd.le,
      pow_le_pow_left₀ (by norm_num) j.le 2]
  have nq : 0 ≤ q := by linarith only [p.nd,pz,eq]
  obtain ⟨s,t⟩ := op p.lb p.ub pz curve uz
  unfold open0 at s
  unfold open1 at t
  rw [← eq] at s t
  have e : A ≤ newA δ z q := by unfold newA; linarith only [u]
  exact ⟨by linarith only [e,t], by linarith only [s,p.mono na nq e le_rfl]⟩

theorem launch [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (p : Price δ)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (pz : δ ≤ z)
    (curve : z^2+3*δ*z ≤ δ) (v : Credit D G (row G X x) w δ z) : False := by
  have sub := row_sub G X x
  obtain ⟨v,eq,bonus⟩ := v
  obtain ⟨R,er,s⟩ := v.save_order
  have j : 0 ≤ D.margin (row G X x) w (surplus G X w z) :=
    v.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  have t := v.ordered_step h hx er
  obtain ⟨u,c⟩ := opening p pz curve eq (t.energy_nn pa) (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,j,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have b := holds p a t (v.box box sub R) (gap.update v.toReady sub) pa
    (by unfold Safe; rwa [line])
  unfold Target at b
  rw [line,D.new_total sub,size,n,eq,Nat.cast_add,Nat.cast_one] at b
  rw [eq] at c
  linarith only [b,mul_lt_mul_of_pos_left c p.nd]

end March

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Pool
open Arcs
variable {s q z b h : ℝ} {I : Finset V}

def join (D : Arcs V W) (E : Arcs V U) : Arcs V (W ⊕ U) where
  E := D.E.disjSum E.E
  fst := Sum.elim D.fst E.fst
  snd := Sum.elim D.snd E.snd
  wt := Sum.elim D.wt E.wt

lemma join_total (D : Arcs V W) (E : Arcs V U) :
    (join D E).total = D.total+E.total := by
  simp [total,join]

lemma join_ready (a : D.Ready G Y) (b : E.Ready G Y) : (join D E).Ready G Y := by
  constructor
  · rintro (e|e) he
    · exact a.pos _ (inl_mem_disjSum.mp he)
    · exact b.pos _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.left _ (inl_mem_disjSum.mp he)
    · exact b.left _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.right _ (inl_mem_disjSum.mp he)
    · exact b.right _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.gap _ (inl_mem_disjSum.mp he)
    · exact b.gap _ (inr_mem_disjSum.mp he)

lemma gather_join (D : Arcs V W) (E : Arcs V U) (v : W ⊕ U → ℝ) :
    gather (join D E).E (join D E).snd v =
      gather D.E D.snd (v ∘ Sum.inl)+gather E.E E.snd (v ∘ Sum.inr) := by
  ext i
  simp [join,gather]
  rfl

lemma join_load (D : Arcs V W) (E : Arcs V U) (v : W ⊕ U → ℝ) :
    (join D E).both v = D.both (v ∘ Sum.inl)+E.both (v ∘ Sum.inr) := by
  ext i
  simp [both,join,gather]
  exact add_add_add_comm _ _ _ _

lemma avoid {i : V} {f : W → V} {A : Finset W} (v : W → ℝ)
    (avoid : ∀ e ∈ A, f e ≠ i) : gather A f v i = 0 :=
  sum_eq_zero fun e he => ite_eq_right (avoid e he)

def Within (D : Arcs V W) (I : Finset V) :=
  ∀ e ∈ D.E, D.fst e ∈ I ∧ D.snd e ∈ I

lemma Within.outside {i : V} (p : Within D I) (v : W → ℝ) (hi : i ∉ I) :
    D.both v i = 0 := by
  rw [both,Pi.add_apply,avoid (f:=D.fst) (i:=i) v (fun e he t => hi (t ▸ (p e he).1)),
    avoid (f:=D.snd) (i:=i) v (fun e he t => hi (t ▸ (p e he).2)),add_zero]


lemma join_valid (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C) :
    (join D E).Valid G Y w δ := by
  refine ⟨join_ready a.toReady b.toReady,?_,?_⟩
  · intro i hi
    rw [pay,join_load,Pi.add_apply]
    by_cases u : i ∈ I
    · rw [q.outside _ (disjoint_left.mp j u),add_zero]
      exact a.le _ hi
    rw [p.outside _ u,zero_add]
    exact b.le _ hi
  intro v nv
  have fl : Nonneg D.E (v ∘ Sum.inl) := fun _ hi => nv _ (inl_mem_disjSum.mpr hi)
  have fr : Nonneg E.E (v ∘ Sum.inr) := fun _ hi => nv _ (inr_mem_disjSum.mpr hi)
  have e : normCost Y w ((join D E).both v) =
      normCost Y w (D.both (v ∘ Sum.inl)) + normCost Y w (E.both (v ∘ Sum.inr)) := by
    rw [join_load,normCost,normCost,normCost,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases u : i ∈ I
    · simp [q.outside _ (disjoint_left.mp j u)]
    simp [p.outside _ u]
  have t : normCost (join D E).E (join D E).wt v =
      normCost D.E D.wt (v ∘ Sum.inl) + normCost E.E E.wt (v ∘ Sum.inr) := by
    simp [normCost,join]
  rw [e,t,gather_join,sq_add]
  have nr := rect_nn (G:=G) (X:=Y) (Y:=Y) (fun i _ => gather_nn D.snd fl i)
    (fun i _ => gather_nn E.snd fr i)
  linarith only [a.test _ fl,b.test _ fr,nr]

lemma bonus (a : D.Ready G Y) (b : E.Ready G Y)
    (j : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    E.total*(join D E).total ≤ (join D E).returned G Y := by
  let R := join D E
  have r := join_ready a b
  have price (i : V) : 0 ≤ load G Y R.pay i := by
    exact sum_nonneg fun x _ => mul_nonneg (r.pay_nn x) (G.nn ..)
  have right (e) (he : e ∈ E.E) : R.total ≤ load G Y R.pay (E.snd e) := by
    have at_e : (∑ x ∈ Y,gather R.E R.snd R.wt x * G.hit (E.snd e) x) = R.total := by
      rw [gather_sum r.right]
      exact sum_congr rfl fun i hi => by rw [Web.on (j e he i hi),mul_one]
    rw [← at_e]
    refine sum_le_sum fun i _ => ?_
    simp only [R,pay,both,Pi.add_apply] at *
    linarith only [mul_nonneg (G.nn (E.snd e) i) (gather_nn (join D E).fst r.pos.nn i)]
  rw [returned,rect_load,gather_sum r.right]
  simp only [join,sum_disjSum,Sum.elim_inl,Sum.elim_inr]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun i hi => mul_nonneg (a.pos i hi).le (price _)
  change E.total*R.total ≤ _
  rw [total,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (right _ hi) (b.pos _ hi).le


lemma pack (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C)
    (pa : δ ≤ 1) (lb : 0 < z+0.744*δ)
    (u : z+0.744*δ ≤ D.total+E.total) (v : D.total ≤ E.total)
    (full : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    ∃ L : Arcs V (W ⊕ U), March.Credit L G Y w δ z := by
  have pt := lb.trans_le u
  let s := (z+0.744*δ)/(D.total+E.total)
  have ps : 0 < s := div_pos lb pt
  have d : s ≤ 1 := (div_le_one pt).mpr u
  have A := a.scale_of pa ps d
  have B := b.scale_of pa ps d
  have R := join_valid A B (I:=I) (C:=C) p q j
  have l : (join (D.scale s) (E.scale s)).total=z+0.744*δ := by
    rw [join_total,scale_total,scale_total,← mul_add]
    exact div_mul_cancel₀ _ pt.ne'
  refine ⟨_,R,l,?_⟩
  have k := bonus A.toReady B.toReady full
  have g : 0 ≤ gone G Y (w-(join (D.scale s) (E.scale s)).pay) :=
    sub_nonneg.mpr (sq_upper _ R.residual)
  rw [l,scale_total] at k
  have r : z+0.744*δ ≤ 2*(s*E.total) := by
    rw [join_total,scale_total,scale_total] at l
    linarith only [l,mul_le_mul_of_nonneg_left v ps.le]
  rw [l]
  linarith only [k,g,mul_le_mul_of_nonneg_right r lb.le]


def Simple (D : Arcs V W) :=
  ∀ i ∈ D.E, ∀ j ∈ D.E,
    D.fst j ∈ ({D.fst i,D.snd i} : Finset V) →
    D.snd j ∈ ({D.fst i,D.snd i} : Finset V) → i = j

lemma no_loop (r : D.Ready G Y) (e : W) (he : e ∈ D.E) : D.fst e ≠ D.snd e := by
  intro h
  exact r.gap e he (by rw [h]; exact G.diag _)

lemma load_single {v : W → ℝ} (r : D.Ready G Y) (a : Nonneg D.E v) (i : V) :
    D.both v i ≤ ∑ e ∈ D.E, v e := by
  rw [both,Pi.add_apply,gather,gather,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have u := no_loop r _ he
  have b := a e he
  split_ifs <;> first | linarith | grind

lemma once {v : W → ℝ} (r : D.Ready G Y) (u : Simple D)
    (a : Nonneg D.E v) (i : W) (hi : i ∈ D.E) :
    D.cost (D.both v) i ≤ (∑ e ∈ D.E,v e)+v i := by
  have p := no_loop r i hi
  have h (x y : V) (b : ℝ) (nb : 0 ≤ b) (w : ℝ)
      (nw : 0 ≤ w) (e : (x=D.fst i ∨ x=D.snd i) → (y=D.fst i ∨ y=D.snd i) → w=b) :
      ((if x=D.fst i then b else 0)+(if y=D.fst i then b else 0))+
      ((if x=D.snd i then b else 0)+(if y=D.snd i then b else 0)) ≤ b+w := by
    split_ifs <;> grind
  have t : v i = ∑ j ∈ D.E,if i=j then v j else 0 := by simp [hi]
  rw [cost,both,Pi.add_apply,Pi.add_apply,gather,gather,gather,gather,t]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun j hj => h _ _ _ (a _ hj) _ ?_ ?_
  · split; exact a _ hj; exact le_rfl
  · intro x y
    exact ite_eq_left (u i hi j hj (by simpa using x) (by simpa using y))

lemma energy_sum {v : W → ℝ} (r : D.Ready G Y) (u : Simple D) (a : Nonneg D.E v) :
    (∑ i ∈ Y,(D.both v i)^2) ≤ (D.E.card+1:ℝ)*(∑ e ∈ D.E,(v e)^2) := by
  simp only [pow_two]
  rw [r.integrate]
  apply le_trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (once r u a _ he) (a _ he))
  simp only [mul_add,sum_add_distrib,← sum_mul]
  have h := sq_sum_le_card_mul_sum_sq (s:=D.E) (f:=v)
  simp only [pow_two] at h
  linarith only [h]

lemma diagonal {v : W → ℝ} (r : D.Ready G Y) (a : Nonneg D.E v) :
    (∑ i ∈ D.E, v i^2) ≤ sq G Y (gather D.E D.snd v) := by
  rw [sq,rect_load,gather_sum r.right]
  refine sum_le_sum fun i hi => ?_
  rw [pow_two]
  apply mul_le_mul_of_nonneg_left _ (a _ hi)
  apply le_trans _ (single_le_sum (f:=fun k => gather D.E D.snd v k*G.hit (D.snd i) k)
    (fun _ _ => mul_nonneg (gather_nn _ a _) (G.nn ..)) (r.right _ hi))
  rw [Web.on (G.diag _),mul_one]
  apply le_trans _ (single_le_sum (f:=fun e => if D.snd e = D.snd i then v e else 0)
    (s:=D.E) (by intro j hj; split; exact a _ hj; exact le_rfl) hi)
  simp


lemma uniform {B c : ℝ} (pd : 0 < δ) (r : 1-δ=δ*B) (pb : 1 ≤ B)
    (rd : D.Ready G Y) (sim : Simple D) (hc : c = (D.E.card:ℝ)+1-1/B)
    (pc : 0 < c) (wt : ∀ i ∈ D.E, D.wt i=δ/c) :
    D.Valid G Y (fun _ => δ) δ ∧ D.total=δ*((D.E.card:ℝ)/c) := by
  have bp : 0 < B := zero_lt_one.trans_le pb
  have co : (D.E.card:ℝ) ≤ c := by linarith only [hc,(div_le_one bp).mpr pb]
  have q : D.total=δ*((D.E.card:ℝ)/c) := by
    rw [total,sum_congr rfl wt,sum_const,nsmul_eq_mul]
    ring
  refine ⟨⟨rd,fun i _ => (load_single rd rd.pos.nn i).trans
    (q.le.trans (mul_le_of_le_one_right pd.le ((div_le_one pc).mpr co))),?_⟩,q⟩
  intro v nv
  have val : normCost D.E D.wt v = (∑ i ∈ D.E, v i^2)*c/δ := by
    rw [normCost,sum_mul,sum_div]
    exact sum_congr rfl fun i hi => by rw [wt i hi]; field_simp
  rw [r,val,normCost,← sum_div]
  have simp' (x : ℝ) : δ*B*(x/δ)=B*x := by field_simp
  rw [simp',simp']
  have k := mul_le_mul_of_nonneg_left (energy_sum rd sim nv) bp.le
  have u := congrArg (fun y => B*y*(∑ i ∈ D.E,v i^2)) hc
  rw [mul_sub,mul_one_div,div_self bp.ne'] at u
  linarith only [k,u,diagonal rd nv]


lemma pair_diff (X : Finset V) (v : V → ℝ) :
    (∑ i ∈ X,∑ j ∈ X,(v i-v j)^2) =
      2*((X.card:ℝ)*(∑ i ∈ X, v i^2)-(∑ i ∈ X,v i)^2) := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

lemma pooled (F C : Finset V) (v : V → V → ℝ) {B : ℝ} (j : (C.card:ℝ) ≤ B) :
    (F.card:ℝ)*(∑ i ∈ F, (∑ x ∈ C,v i x)^2) +
      B*(∑ x ∈ C,(∑ i ∈ F,v i x)^2) ≤
    B*F.card*(∑ i ∈ F, ∑ x ∈ C, v i x^2)+(∑ i ∈ F, ∑ x ∈ C, v i x)^2 := by
  have h : (∑ i ∈ F,∑ k ∈ F,((∑ x ∈ C,v i x)-(∑ x ∈ C,v k x))^2) ≤
      B*(∑ i ∈ F, ∑ k ∈ F, ∑ x ∈ C, (v i x-v k x)^2) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => sq_sum_le_card_mul_sum_sq.trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right j (sum_nonneg fun _ _ => sq_nonneg _)
  rw [pair_diff] at h
  have q : (∑ i ∈ F, ∑ k ∈ F, ∑ x ∈ C, (v i x-v k x)^2) =
      2*((F.card:ℝ)*(∑ i ∈ F, ∑ x ∈ C,v i x^2)-(∑ x ∈ C, (∑ i ∈ F, v i x)^2)) := by
    rw [sum_comm (s:=F) (t:=C)]
    rw [mul_sum (a:=(F.card:ℝ))]
    rw [← sum_sub_distrib,mul_sum]
    simp_rw [sum_comm (s:=F) (t:=C)]
    exact sum_congr rfl fun x hx => pair_diff F (fun i => v i x)
  rw [q] at h
  linarith only [h]


def holes (G : Web V) (C : Finset V) (i : V) :=
  C.filter fun j => ¬ G.link i j

def edges (G : Web V) (F C : Finset V) :=
  (F ×ˢ C).filter fun e => ¬ G.link e.1 e.2

def unitCost (F : Finset V) (B f : ℝ) := (F.card:ℝ)+(1-F.card/B)*f

def outer (G : Web V) (F C : Finset V) (δ B : ℝ) : Arcs V (V × V) :=
  ⟨edges G F C,Prod.fst,Prod.snd,fun e => δ/unitCost F B (holes G C e.1).card⟩

def val (G : Web V) (v : V × V → ℝ) (i j : V) :=
  if G.link i j then 0 else v (i,j)

lemma edges_sum (v : V × V → ℝ) :
    (∑ e ∈ edges G F C,v e) = ∑ i ∈ F,∑ j ∈ holes G C i,v (i,j) := by
  simp only [edges,holes,sum_filter,sum_product]

lemma val_sum (v : V × V → ℝ) (i : V) :
    (∑ j ∈ C,val G v i j) = ∑ j ∈ holes G C i,v (i,j) := by
  simp [val,holes,sum_filter]

lemma val_sq (v : V × V → ℝ) (i : V) :
    (∑ j ∈ C,(val G v i j)^2) = ∑ j ∈ holes G C i,v (i,j)^2 := by
  simp [val,holes,sum_filter,ite_pow]

lemma left (G : Web V) (F C : Finset V) (v : V × V → ℝ) (i : V) :
    gather (edges G F C) Prod.fst v i =
      if i ∈ F then ∑ j ∈ holes G C i, v (i,j) else 0 := by
  rw [gather,edges_sum]
  by_cases h : i ∈ F
  · rw [ite_eq_left h,sum_eq_single_of_mem i h]
    · simp
    · intro j _ e
      simp [e]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => sum_eq_zero fun k _ => ite_eq_right
    (show (j,k).1 ≠ i from fun e => h (e ▸ hj))

lemma right (G : Web V) (F C : Finset V) (v : V × V → ℝ) (j : V) :
    gather (edges G F C) Prod.snd v j =
      if j ∈ C then ∑ i ∈ F,val G v i j else 0 := by
  rw [gather,edges_sum]
  simp [holes,val]
  by_cases h : j ∈ C
  · simp [h,ite_not]
  simp [h]


lemma edges_mem {e : V × V} (h : e ∈ edges G F C) :
    e.1 ∈ F ∧ e.2 ∈ C ∧ ¬ G.link e.1 e.2 := by
  simpa [edges,and_assoc] using h

lemma outer_within {B : ℝ} :
    Within (outer G F C δ B) (F ∪ C) :=
  fun _ he => ⟨mem_union_left _ (edges_mem he).1,mem_union_right _ (edges_mem he).2.1⟩

structure Batch (G : Web V) (Y F C : Finset V) (δ B : ℝ) : Prop where
  cl : Full G C
  sf : F ⊆ Y
  sc : C ⊆ Y
  dis : Disjoint F C
  pd : 0 < δ
  rate : 1-δ=δ*B
  nz : 0 < (F.card:ℝ)
  uf : (F.card:ℝ) ≤ B
  uc : (C.card:ℝ) ≤ B

namespace Batch
variable {B : ℝ} (m : Batch G Y F C δ B)
include m
lemma pos : 0 < B := m.nz.trans_le m.uf

lemma reduce : (F.card:ℝ)/B ≤ 1 := (div_le_one m.pos).mpr m.uf

lemma unit (n : ℕ) : (F.card:ℝ) ≤ unitCost F B n :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr m.reduce) (by positivity))

lemma cost (i : V) : ((holes G C i).card:ℝ) ≤ unitCost F B (holes G C i).card := by
  have b : ((holes G C i).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans m.uc
  unfold unitCost
  have r := mul_le_mul_of_nonneg_left b (div_nonneg m.nz.le m.pos.le)
  rw [div_mul_cancel₀ _ m.pos.ne'] at r
  linarith only [r]

lemma ready : (outer G F C δ B).Ready G Y := by
  refine ⟨fun _ _ => div_pos m.pd (m.nz.trans_le (m.unit _)),?_,?_,?_⟩
  · exact fun _ he => m.sf (edges_mem he).1
  · exact fun _ he => m.sc (edges_mem he).2.1
  · exact fun _ he => (edges_mem he).2.2

lemma le (i : V) : (outer G F C δ B).pay i ≤ δ := by
  rw [pay,both,Pi.add_apply]
  simp only [outer,left,right]
  by_cases hi : i ∈ F
  · rw [ite_eq_left hi,ite_eq_right (disjoint_left.mp m.dis hi),add_zero,sum_const,nsmul_eq_mul]
    rw [← mul_div_assoc,div_le_iff₀ (m.nz.trans_le (m.unit _)),mul_comm _ δ]
    exact mul_le_mul_of_nonneg_left (m.cost i) m.pd.le
  rw [ite_eq_right hi,zero_add]
  split
  · have p : (∑ j ∈ F, δ/(F.card:ℝ))=δ := by
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ m.nz.ne']
    refine le_trans (sum_le_sum fun j hj => ?_) p.le
    unfold val
    split
    · exact div_nonneg m.pd.le m.nz.le
    · exact div_le_div_of_nonneg_left m.pd.le m.nz (m.unit _)
  exact m.pd.le


lemma norm (v : V × V → ℝ) :
    (∑ i ∈ Y,((outer G F C δ B).both v i)^2) =
     (∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) + (∑ j ∈ C,(∑ i ∈ F,val G v i j)^2) := by
  have lf : (∑ i ∈ Y, (gather (edges G F C) Prod.fst v i)^2) =
       (∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) := by
    rw [← sum_subset m.sf (f:=fun i => (gather (edges G F C) Prod.fst v i)^2)
      (by intro x _ hx; simp [left,hx])]
    exact sum_congr rfl fun i hi => by rw [left,ite_eq_left hi,val_sum]
  have rt : (∑ j ∈ Y,(gather (edges G F C) Prod.snd v j)^2) =
       (∑ j ∈ C,(∑ i ∈ F,val G v i j)^2) := by
    rw [← sum_subset m.sc (f:=fun i => (gather (edges G F C) Prod.snd v i)^2)
      (by intro x _ hx; simp [right,hx])]
    exact sum_congr rfl fun j hj => by rw [right,ite_eq_left hj]
  rw [← lf,← rt,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [outer,both,Pi.add_apply,left,right]
  by_cases h : i ∈ F
  · simp [disjoint_left.mp m.dis h]
  simp [h]

lemma form (v : V × V → ℝ) (nv : Nonneg (edges G F C) v) :
    (∑ i ∈ F,∑ j ∈ C,val G v i j)^2 ≤ sq G Y (gather (edges G F C) Prod.snd v) := by
  let f := gather (edges G F C) Prod.snd v
  have d : Nonneg (Y\C) f := fun i _ => gather_nn _ nv i
  have q : Nonneg C f := fun i _ => gather_nn _ nv i
  have r := sq_split G m.sc f
  rw [sq_full m.cl] at r
  have x : (∑ j ∈ C, f j) = ∑ i ∈ F,∑ j ∈ C,val G v i j := by
    rw [sum_comm (s:=F) (t:=C)]
    unfold f
    exact sum_congr rfl fun j hj => by rw [right,ite_eq_left hj]
  rw [← x]
  change _ ≤ sq G Y f
  linarith only [r,rect_nn G q d,rect_nn G d d,show rect G (Y\C) (Y\C) f f=sq G (Y\C) f by rfl]


lemma funds (v : V × V → ℝ) :
    B*F.card*(∑ i ∈ F,∑ j ∈ C,(val G v i j)^2) +
      (B-F.card)*(∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) ≤
    (1-δ)*normCost (outer G F C δ B).E (outer G F C δ B).wt v := by
  simp only [normCost,outer]
  rw [edges_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [val_sum,val_sq]
  let h := (holes G C i).card
  have spot : (1-δ)*(∑ j ∈ holes G C i,v (i,j)^2/(δ/unitCost F B h)) =
      (B*F.card+(B-F.card)*h)*(∑ j ∈ holes G C i,v (i,j)^2) := by
    rw [← sum_div,m.rate]
    unfold unitCost
    have := m.pd
    have := m.pos
    field_simp
  rw [spot]
  have e := mul_le_mul_of_nonneg_left
    (sq_sum_le_card_mul_sum_sq (s:=holes G C i) (f:=fun j => v (i,j))) (sub_nonneg.mpr m.uf)
  dsimp [h]
  linarith only [e]

lemma valid : (outer G F C δ B).Valid G Y (fun _ => δ) δ := by
  refine ⟨m.ready,fun i _ => m.le i,?_⟩
  intro v nv
  rw [normCost,← sum_div,m.rate,show ∀ x, δ*B*(x/δ)=B*x by
    intro x; have := m.pd; field_simp, m.norm]
  have f := m.funds v
  rw [m.rate] at f
  change _ ≤ _+sq G Y (gather (edges G F C) Prod.snd v)
  linarith only [pooled F C (val G v) m.uc,m.form v nv,f]

lemma mass (k : ℝ) (lo : ∀ i ∈ F, k ≤ ((holes G C i).card:ℝ))
    (nk : 0 ≤ k) :
    δ*(F.card*k/unitCost F B k) ≤ (outer G F C δ B).total := by
  have uk : 0 < unitCost F B k := m.nz.trans_le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr m.reduce) nk))
  have s : (∑ _i ∈ F,δ*k/unitCost F B k) = δ*(F.card*k/unitCost F B k) := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [← s,total,outer]
  dsimp only
  rw [edges_sum]
  refine sum_le_sum fun i hi => ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ uk (m.nz.trans_le (m.unit _))]
  unfold unitCost
  linarith only [mul_le_mul_of_nonneg_left (lo i hi) (mul_nonneg m.pd.le m.nz.le)]

lemma cap : (outer G F C δ B).total ≤ δ*F.card := by
  rw [total,outer]
  dsimp only
  rw [edges_sum,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (m.nz.trans_le (m.unit _))]
  linarith only [mul_le_mul_of_nonneg_left (m.cost i) m.pd.le]

end Batch

end Pool

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Pool
open Arcs Local617
variable {S I : Finset V} {z h T B : ℝ} {Z H : ℕ} {N : SimpleGraph V}

lemma card_holes (N : SimpleGraph V) (S : Finset V) (i : V) :
    (holes (fromGraph N) S i).card = deg Nᶜ S i := by
  unfold deg
  apply congrArg Finset.card
  ext j
  simp [holes,fromGraph,SimpleGraph.compl_adj]

lemma missing_count (N : SimpleGraph V) (S : Finset V) :
    (edges (fromGraph N) S S).card = mass Nᶜ S := by
  have t := edges_sum (G:=fromGraph N) (F:=S) (C:=S) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_holes] at t
  unfold mass cnt
  exact_mod_cast t

variable [Fintype V]

def before (e : V × V) := Fintype.equivFin V e.1 < Fintype.equivFin V e.2

def pins (G : Web V) (S : Finset V) :=
  (edges G S S).filter before

lemma flip {e : V × V} (h : e ∈ edges G S S) :
    e.swap ∈ edges G S S ∧ (before e.swap ↔ ¬ before e) := by
  obtain ⟨a,b,c⟩ := edges_mem h
  have d : Fintype.equivFin V e.1 ≠ Fintype.equivFin V e.2 :=
    fun he => c (by rw [(Fintype.equivFin V).injective he]; exact G.diag _)
  constructor
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,fun t => c (G.sym t)⟩
  · exact ⟨fun t => not_lt.mpr (le_of_lt t),fun t => lt_of_le_of_ne (not_lt.mp t) d.symm⟩

lemma two_pins (G : Web V) (S : Finset V) :
    2*(pins G S).card = (edges G S S).card := by
  have b : (pins G S).card = ((edges G S S).filter fun i => ¬ before i).card := by
    refine card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_
      (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
    · intro i hi
      obtain ⟨s,t⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(flip s).1, fun he => (flip s).2.mp he t⟩
    intro i hi
    obtain ⟨s,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(flip s).1,(flip s).2.mpr t⟩
  rw [two_mul, show (pins G S).card+(pins G S).card =
      (pins G S).card+((edges G S S).filter fun i => ¬ before i).card by rw [← b]]
  exact card_filter_add_card_filter_not _

def touched (G : Web V) (S : Finset V) :=
  (pins G S).image Prod.fst ∪ (pins G S).image Prod.snd

lemma count_touched : (touched G S).card ≤ 2*(pins G S).card := by
  rw [two_mul]
  exact (card_union_le ..).trans (add_le_add card_image_le card_image_le)


lemma touch {e : V × V} (h : e ∈ pins G S) :
    e.1 ∈ touched G S ∧ e.2 ∈ touched G S :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

lemma touched_sub : touched G S ⊆ S := by
  intro x hx
  rcases mem_union.mp hx with ha|ha
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (edges_mem (mem_filter.mp he).1).1
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact (edges_mem (mem_filter.mp he).1).2.1

lemma see (hx : x ∈ S \ touched G S) (hy : y ∈ S) : G.link x y := by
  by_contra c
  obtain ⟨s,n⟩ := mem_sdiff.mp hx
  have e : (x,y) ∈ edges G S S := mem_filter.mpr ⟨mem_product.mpr ⟨s,hy⟩,c⟩
  by_cases h : before (x,y)
  · exact n (touch (G:=G) (S:=S) (e:=(x,y)) (mem_filter.mpr ⟨e,h⟩)).1
  exact n (touch (G:=G) (S:=S) (e:=(x,y).swap)
      (mem_filter.mpr ⟨(flip e).1,(flip e).2.mpr h⟩)).2

def inner (G : Web V) (S : Finset V) (δ B : ℝ) : Arcs V (V × V) :=
  ⟨pins G S,Prod.fst,Prod.snd,fun _ => δ/((pins G S).card+1-1/B)⟩

lemma inner_simple : Simple (inner G S δ B) := by
  intro i hi j hj p q
  change j.1 ∈ ({i.1,i.2} : Finset V) at p
  change j.2 ∈ ({i.1,i.2} : Finset V) at q
  have u : before i := (mem_filter.mp hi).2
  have v : before j := (mem_filter.mp hj).2
  unfold before at u v
  simp only [mem_insert,mem_singleton] at p q
  rcases p with h|h <;> rcases q with k|k <;> rw [h,k] at v
  · exact (lt_irrefl _ v).elim
  · exact Prod.ext h.symm k.symm
  · exact (not_lt.mpr u.le v).elim
  · exact (lt_irrefl _ v).elim

lemma inner_good (p : 0 < δ) (s : S ⊆ Y)
    (q : 0 < (pins G S).card+(1:ℝ)-1/B) : (inner G S δ B).Ready G Y :=
  ⟨fun _ _ => div_pos p q,fun _ he => s (edges_mem (mem_filter.mp he).1).1,
    fun _ he => s (edges_mem (mem_filter.mp he).1).2.1,
    fun _ he => (edges_mem (mem_filter.mp he).1).2.2⟩

lemma shortage (M : Core N r X a) (ns : S.card = r) {i : V} (ni : i ∉ S) :
    r-1 ≤ (holes (fromGraph N) (S \ touched (fromGraph N) S) i).card +
      3*(pins (fromGraph N) S).card := by
  have t := M.pal.small_mass (insert i S)
  rw [card_insert_of_notMem ni,ns,mul_add,mul_one,mass_insert _ ni,
    ← missing_count,← two_pins] at t
  have d := deg_split Nᶜ (touched_sub (G:=fromGraph N) (S:=S)) i
  have e : deg Nᶜ (touched (fromGraph N) S) i ≤ 2*(pins (fromGraph N) S).card :=
    by rw [← card_holes]; exact (card_filter_le _ _).trans count_touched
  rw [card_holes]
  omega


def Enough (B h z u : ℝ) :=
  let k := B-3*h
  let g := h/(h+1-1/B)
  let q := z*k/(z+(1-z/B)*k)
  0 ≤ k ∧ 0 < h+1-1/B ∧ z+u ≤ g+q ∧ g ≤ q

lemma from_pins (M : Core N r X a) (sub : Y ⊆ X) (sy : S ⊆ Y)
    (ns : S.card = r) (ny : Y.card = r+Z) (nz : 0 < Z) (zz : Z ≤ r-1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (fine : Enough ((r:ℝ)-1) (pins (fromGraph N) S).card Z 0.744) :
    ∃ D : Arcs V ((V × V) ⊕ (V × V)),
      March.Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) := by
  let G := fromGraph N
  let B : ℝ := r-1
  let I := touched G S
  let C := S \ I
  let F := Y \ S
  let D := inner G S δ B
  let E := outer G F C δ B
  let H : ℝ := (pins G S).card
  have rb : 1-δ=δ*B := by dsimp [B]; linarith
  have b : 1 ≤ B := by have := M.hr; unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show 1+1 ≤ r by omega)
  have d : δ ≤ 1 := by nlinarith
  have sc : C ⊆ S := sdiff_subset
  have uc : C.card ≤ r-1 := by
    apply M.cl C ((sc.trans sy).trans sub)
    intro x hx y hy he
    exact (show x = y ∨ N.Adj x y from see (G:=G) (S:=S) hx (sc hy)).resolve_left he
  have nf : F.card = Z := by unfold F; rw [card_sdiff_of_subset sy,ny,ns]; omega
  have bch : Batch G Y F C δ B := by
    refine ⟨fun _ hi _ hj => see hi (sc hj),sdiff_subset,sc.trans sy,?_,pd,rb,?_,?_,?_⟩
    · exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (sc hj)
    · rw [nf]; exact_mod_cast nz
    · rw [nf]; unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show Z+1 ≤ r by omega)
    · unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show C.card+1 ≤ r by omega)
  obtain ⟨hk,hc,gu,gv⟩ := fine
  obtain ⟨gd,td⟩ := uniform pd rb b (inner_good pd sy hc) inner_simple rfl hc (fun _ _ => rfl)
  have gt : D.total = δ*(H/(H+1-1/B)) := td
  have ge : δ*(Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H))) ≤ E.total := by
    have sm := bch.mass (B-3*H) (by
      intro i hi
      have sh := shortage M ns (mem_sdiff.mp hi).2
      have st : r ≤ (holes G C i).card + 3*(pins G S).card + 1 := by
        change r-1 ≤ (holes G C i).card + 3*(pins G S).card at sh
        omega
      unfold B H
      rw [sub_le_iff_le_add,sub_le_iff_le_add]
      exact_mod_cast st) hk
    unfold unitCost at sm
    rw [nf] at sm
    exact sm
  have wg : Within D I := fun e he => touch he
  refine pack gd bch.valid wg outer_within ?_ d (by positivity) ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    intro i hi hj
    rcases mem_union.mp hj with h|h
    · exact (mem_sdiff.mp h).2 (touched_sub hi)
    · exact (mem_sdiff.mp h).2 hi
  · change (Z:ℝ)+0.744 ≤ H/(H+1-1/B)+Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gu
    have t := mul_le_mul_of_nonneg_left gu pd.le
    change _ ≤ D.total + E.total
    rw [gt]
    linarith only [t,ge]
  · change H/(H+1-1/B) ≤ Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gv
    exact gt.le.trans ((mul_le_mul_of_nonneg_left gv pd.le).trans ge)
  rintro e he (i|i) hi
  · have h := (edges_mem (G:=G) (F:=F) (C:=C) he).2.1
    exact see h (touched_sub (wg i (inl_mem_disjSum.mp hi)).2)
  have h := (edges_mem (G:=G) (F:=F) (C:=C) he).2.1
  exact see h (sc (edges_mem (inr_mem_disjSum.mp hi)).2.1)


lemma enough_arith {B h z u m : ℝ}
    (br : 69 ≤ B) (hh : 3 ≤ h) (hi : h ≤ 9)
    (lo : 1 ≤ z) (up : z ≤ m)
    (cost : 0 ≤ (B*h-u*(B*h+B-1))*(B*(B-3*h)+3*h*m)-3*h*m^2*(B*h+B-1)) :
    Enough B h z u := by
  have pb : 0 < B := by linarith
  have ph : 0 < h := by linarith
  have pz : 0 < z := by linarith
  have pm : 0 < m := by linarith
  have p : 0 < B*h+B-1 := by nlinarith
  have k : 42 ≤ B-3*h := by linarith
  have ok : 2898 ≤ B*(B-3*h) := by nlinarith
  have okz : 0 < B*(B-3*h)+3*h*z := by nlinarith
  have okm : 0 < B*(B-3*h)+3*h*m := by nlinarith
  have gp : 0 < h+1-1/B := by rw [sub_pos,div_lt_iff₀ pb]; linarith
  have go : h/(h+1-1/B) = B*h/(B*h+B-1) := by
    field_simp
  have eq : z*(B-3*h)/(z+(1-z/B)*(B-3*h)) =
      z*(B*(B-3*h))/(B*(B-3*h)+3*h*z) := by
    rw [show z+(1-z/B)*(B-3*h) = (B*(B-3*h)+3*h*z)/B by field_simp; ring]
    field_simp
  have zq : z-z*(B*(B-3*h))/(B*(B-3*h)+3*h*z) ≤ 3*h*m^2/(B*(B-3*h)+3*h*m) := by
    rw [sub_div' okz.ne',div_le_div_iff₀ okz okm]
    have e : 0 ≤ 3*h*(m-z)*(B*(B-3*h)*(z+m)+3*h*z*m) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr up))
        (add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    linarith only [e]
  refine ⟨by linarith,gp,?_,?_⟩ <;> rw [eq,go]
  · have cum : 3*h*m^2/(B*(B-3*h)+3*h*m) ≤ B*h/(B*h+B-1)-u := by
      rw [div_sub' p.ne',div_le_div_iff₀ okm p]
      linarith only [cost]
    linarith only [zq,cum]
  · apply le_trans (b:=0.95)
    · rw [div_le_iff₀ p]; nlinarith
    rw [le_div_iff₀ okz]
    have s : 0.95*(3*h) ≤ 0.05*(B*(B-3*h)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right s pz.le,mul_le_mul_of_nonneg_right lo
      (by linarith : 0 ≤ B*(B-3*h))]


lemma enough (br : 69 ≤ B) (hh : 3 ≤ H) (hi : H ≤ 9)
    (lo : 1 ≤ Z) (up : Z ≤ 4) (hhz : H = 3 → Z ≤ 2) :
    Enough B H Z 0.744 := by
  have d : 0 ≤ B-69 := by linarith
  have h : B = (B-69)+69 := by ring
  have f : (3:ℝ) ≤ H := by exact_mod_cast hh
  have g : (H:ℝ) ≤ 9 := by exact_mod_cast hi
  have l : (1:ℝ) ≤ Z := by exact_mod_cast lo
  by_cases hi3 : H = 3
  · apply enough_arith br f g l (show (Z:ℝ) ≤ 2 by exact_mod_cast hhz hi3)
    rw [hi3,h]
    generalize B-69=t at d ⊢
    linarith only [d,sq_nonneg t,pow_nonneg d 3]
  apply enough_arith br f g l (show (Z:ℝ) ≤ 4 by exact_mod_cast up)
  have h4 : 4 ≤ H := by omega
  rw [h]
  generalize B-69=t at d ⊢
  interval_cases H <;> norm_num <;> linarith only [d,sq_nonneg t,pow_nonneg d 3]


lemma holes_lower {g h : ℕ} (M : Core N r X a) (ss : S ⊆ X) (ns : S.card=r)
    (pg : 2 ≤ g) (pa : g+4 ≤ a) (pr : (g+1)*a < r)
    (sm : 4 ≤ g → 6*h+(g-4)*(g-3) < 4*g^2+2*(g+2))
    (lg : 12*h+g*(g-1) < 9*g^2+3*(g+2)) (hg : h < g^2)
    (hg' : 4*h ≤ 3*g^2+g+2) :
    2*(h+1) ≤ mass Nᶜ S := by
  by_contra bad
  have even := two_pins (fromGraph N) S
  rw [missing_count] at even
  have hm : mass Nᶜ S ≤ 2*h := by omega
  let t := (a+g-1)/g
  have tg : 0 < g := by omega
  have tt : t*g ≤ a+g-1 := Nat.div_mul_le_self .. 
  have atg : a ≤ t*g := by
    have hp : a+g-1 < t*g+g := Nat.lt_div_mul_add tg
    omega
  have pt : 2 ≤ t := by
    by_contra! w
    nlinarith
  have lower : g^2*t^2+(g+2)*t ≤ h*t*(t+1)+(t*g-a)*(t*g-a+1) := by
    have lt := M.obstruction ss ns t
    have e : t*g-a+a = t*g := Nat.sub_add_cancel atg
    have f : (t*g-a)*(t*g-a+1)+2*t*g*a+a = g^2*t^2+t*g+a^2 := by
      have := congrArg (· ^ 2) e
      nlinarith only [this,e,congrArg (· * a) e]
    have hr : (g+1)*a+1 ≤ r := pr
    nlinarith only [f,lt,Nat.mul_le_mul_left t hr,
      Nat.mul_le_mul_right (t+1) (Nat.mul_le_mul_right t hm)]
  by_cases he : t = 2
  · rw [he] at atg lower
    have v : 4 ≤ g := by omega
    have u := sm v
    have up : 2*g-a ≤ g-4 := by omega
    have m := Nat.mul_le_mul up (show 2*g-a+1 ≤ g-3 by omega)
    nlinarith only [u,m,lower]
  have one : t*g-a ≤ g-1 := by omega
  have up := Nat.mul_le_mul one (show t*g-a+1 ≤ g by omega)
  have eta : h+1 ≤ g^2 := hg
  have th : 3 ≤ t := by omega
  have bound : h+3*h ≤ 3*g^2+g+2 := by omega
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le th
  rw [hc] at lower up
  nlinarith only [lower,up,lg,Nat.mul_le_mul_right c bound,
    Nat.mul_le_mul_right ((c+3)*c) eta]


def holeFloor (Z : ℕ) : ℕ :=
  if Z ≤ 2 then 3 else
  if Z ≤ 3 then 4 else
  if Z ≤ 4 then 8 else
  if Z ≤ 5 then 13 else
  if Z ≤ 6 then 19 else
  if Z ≤ 7 then 26 else
  if Z ≤ 8 then 34 else
  if Z ≤ 9 then 43 else
  if Z ≤ 10 then 53 else 64

lemma floor_few (M : Core N r X a) (hr : 17 ≤ r)
    (up : Z ≤ 11) (pa : Z+3 ≤ a) (pr : Z*a < r) :
    Few N X r (holeFloor Z) := by
  intro S ss ns
  by_cases z : Z ≤ 2
  · obtain ⟨_,_,_,_,_,_,_,_,_,f,_⟩ := M.first hr
    simpa [holeFloor,z] using f S ss ns
  have lo : 3 ≤ Z := by omega
  let h := holeFloor Z-1
  let g := Z-1
  have ge : g+1=Z := by unfold g; omega
  have he : h+1=holeFloor Z := by unfold h holeFloor; split_ifs <;> omega
  rw [← he]
  apply holes_lower (g:=g) M ss ns (by omega) (by omega) (by rw [ge]; exact pr)
  all_goals unfold g h; interval_cases Z <;> decide

lemma smallFloor (lo : holeFloor Z ≤ H) (hi : H ≤ 9) :
    3 ≤ H ∧ Z ≤ 4 ∧ (H = 3 → Z ≤ 2) := by
  unfold holeFloor at lo
  split_ifs at lo <;> omega

lemma split (M : Core N r X a) (hr : 70 ≤ r) (ur : r < 160)
    (sub : Y ⊆ X) (nz : 1 ≤ Z) (ny : Y.card = r+Z)
    (zz : Z*(Z+3) < r) (za : Z*a < r) (pa : Z+3 ≤ a)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1) :
    (∃ D : Arcs V ((V × V) ⊕ (V × V)),
      March.Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ)) ∨
    Few N Y r (max 10 (holeFloor Z)) := by
  have up : Z ≤ 11 := by nlinarith
  have low := floor_few M (by omega) up pa za
  by_cases hh : Few N Y r 10
  · exact Or.inr (fun S ss ns => by
      have := low S (ss.trans sub) ns
      have := hh S ss ns
      omega)
  unfold Few at hh
  push Not at hh
  obtain ⟨S,ss,ns,sm⟩ := hh
  have le := low S (ss.trans sub) ns
  have pe := two_pins (fromGraph N) S
  rw [missing_count] at pe
  left
  apply from_pins M sub ss ns ny nz (by omega) pd rate
  have hi : (pins (fromGraph N) S).card ≤ 9 := by omega
  obtain ⟨h,u,b⟩ := smallFloor (Z:=Z) (by omega) hi
  exact enough (by rw [le_sub_iff_add_le]; exact_mod_cast hr) h hi nz u b

end Pool

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wall
open Soft Game617 Local617

variable {N : SimpleGraph V} {u v y p c s z b x e f h : ℝ} {i : V}

structure Point (x e p : ℝ) : Prop where
  nx : 0 ≤ x
  ux : x ≤ 1
  np : 0 ≤ p
  cap : e ≤ 0.75001
  direct : ∀ y : ℝ, 0 < y → (1+y*x)*(e-y*p) ≤ 1
  share : ∃ s, 0 ≤ s ∧ 0.24999*s ≤ p ∧ (∀ y : ℝ, 2 ≤ y → s ≤ x →
    (1-x+2*s+y*(x-s)*(1+s))*(e-y*p+0.24999*y*s) ≤ 1-x+2*s)

lemma share_bound (ps : 0 ≤ s) (ux : x ≤ 1) (sx : s ≤ x)
    (pb : 0 < b) (py : 2 ≤ y) (lo : b*(x-s) ≤ f)
    (hi : f ≤ b*(1+s)) (up : h+0.24999*b*s ≤ b*p)
    (mn : f ≤ denom (b*(1+s)) (b/y) f * (1-e+h/(b/y))) :
    (1-x+2*s+y*(x-s)*(1+s))*(e-y*p+0.24999*y*s) ≤ 1-x+2*s := by
  have ny : 0 < y := by linarith
  have ns : 0 < 1+s := by linarith
  have pc : 0 < b*(1+s) := by positivity
  have nf : 0 ≤ f := (mul_nonneg pb.le (sub_nonneg.mpr sx)).trans lo
  let D := 1-x+2*s+y*(x-s)*(1+s)
  have t : 0 < D := by
    have : x-s ≠ 0 ∨ x=s := ne_or_eq (x-s) 0 |>.imp_right sub_eq_zero.mp
    rcases this with u|u
    · have := mul_pos (mul_pos ny (lt_of_le_of_ne (sub_nonneg.mpr sx) (Ne.symm u))) ns
      unfold D; linarith
    rw [show D = 1+s by unfold D; rw [u]; ring]
    exact ns
  let M := b*(1+s)-f+y*f*(1+s)
  have pm : 0 < M := by
    by_cases z : f = 0
    · simpa [M,z] using pc
    have := mul_pos (mul_pos ny (lt_of_le_of_ne nf (Ne.symm z))) ns
    unfold M; linarith
  have a : M*(e-y*h/b) ≤ b*(1+s)-f := by
    unfold denom at mn
    field_simp at mn
    unfold M
    field_simp
    linarith only [mn]
  have a' : D*(e-y*h/b) ≤ 1-x+2*s := by
    apply le_of_mul_le_mul_left _ pm
    have w := mul_nonneg (sub_nonneg.mpr lo) (show (0:ℝ) ≤ y*(1+s)^2 by positivity)
    have eq : (b*(1+s)-f)*D ≤ M*(1-x+2*s) := by
      unfold D M
      linarith only [w]
    linarith only [eq,mul_le_mul_of_nonneg_right a t.le]
  have w : e-y*p+0.24999*y*s ≤ e-y*h/b := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left up ny.le]
  exact (mul_le_mul_of_nonneg_left w t.le).trans a'


structure Start (G : Web V) (Y J : Finset V) (t g : V → ℝ) (δ p h : ℝ) (D : Arcs V W) : Prop where
  pd : 0 < δ
  ud : δ < 1
  book : Book G Y (part Y t) J (fun _ => δ) (fun _ => 0) g δ 0.49998 ((1-δ)*p) D
  chart : Chart G Y (fun _ => δ) (fun _ => 0) t g δ 0.49998 h D
  pay : h+(∑ i ∈ part Y t, δ*(1-t i)*g i) = (1-δ)*p

lemma start [Fintype V] (G : Web V) (Y : Finset V) (pd : 0 < δ) (ud : δ < 1) :
    ∃ J t g p h, ∃ D : Arcs V (V×V), Start G Y J t g δ p h D := by
  let w : V → ℝ := fun _ => δ
  let l : V → ℝ := fun _ => 0
  have a (i : V) : 0 < Desk.stocked Y w i := by unfold Desk.stocked; split; exact pd; norm_num
  have u (i : V) : 0 ≤ Desk.stocked Y l i := by unfold Desk.stocked; split; exact le_rfl; norm_num
  have s := sub_pos.mpr ud
  obtain ⟨d,c,t,Q,H⟩ := (Projected.testing s (Desk.stocked Y w)).play (Desk.market G Y) a u 0.49998
  have K : Desk.Play G Y (part Y t) (Y.filter (fun i => t i=1)) w l s 0.49998 d c t Q :=
    ⟨H,by norm_num,rfl,rfl⟩
  let M := Projected.budget (Desk.stocked Y w) c (part Y t) Q
  refine ⟨Y.filter (fun i => t i=1),t,_,M/(1-δ),_,_,pd,ud,?_,record K (fun _ _ => pd),?_⟩
  · rw [mul_div_cancel₀ _ s.ne']
    exact K.book
  rw [mul_div_cancel₀ _ s.ne']
  have eq := Projected.portion_eq s (Desk.stocked Y w) t c (part Y t) Q
  refine Eq.trans ?_ eq
  refine congrArg (Projected.portion s (Desk.stocked Y w) t c (part Y t) Q + ·) (sum_congr rfl ?_)
  intro i hi
  rw [Desk.stocked_here (part_sub Y t hi)]

namespace Start
variable (m : Start G Y J t g δ p h D)
include m

lemma paid : 0 ≤ h ∧ 0.24999*(∑ i ∈ part Y t,δ*(1-t i)) ≤ (1-δ)*p-h := by
  have a : 0 ≤ h := le_trans (sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg m.pd.le (m.chart.cut.nn i)) (m.chart.positive _ (part_sub Y t hi)))
    m.chart.allocated
  refine ⟨a,?_⟩
  rw [← m.pay,mul_sum,add_sub_cancel_left]
  apply sum_le_sum
  intro i hi
  rcases eq_or_lt_of_le (m.chart.cut.ub i) with k|k
  · simp [k]
  have l := m.chart.large i (mem_filter.mpr ⟨part_sub Y t hi,k⟩)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg m.pd.le (sub_nonneg.mpr k.le))

lemma direct (hi : i ∈ Y) (eq : (1-δ)*x = δ*(missed G (part Y t) i).card)
    (py : 0 < y) :
    (1+y*x)*(1-g i-y*p) ≤ 1 := by
  have pb := sub_pos.mpr m.ud
  have z := m.book.rough i hi (missed G (part Y t) i) (filter_subset ..)
    (fun _ hj => (mem_filter.mp hj).2) ((1-δ)/y) (by positivity)
  simp only [sub_zero,mul_one,sum_const,nsmul_eq_mul] at z
  rw [mul_comm (↑(missed G (part Y t) i).card : ℝ),← eq] at z
  have e : (1-δ)*p/((1-δ)/y) = y*p := by field_simp
  rw [e] at z
  field_simp at z
  linarith only [z]


lemma point (hi : i ∈ Y\part Y t) (eq : (1-δ)*x = δ*(missed G (part Y t) i).card)
    (size : δ*(part Y t).card ≤ 1-δ) : Point x (1-g i) p := by
  let R := fun j => δ*(1-t j)
  let S := ∑ j ∈ part Y t, R j
  let s := S/(1-δ)
  have pb := sub_pos.mpr m.ud
  have r (j : V) : 0 ≤ R j := mul_nonneg m.pd.le (sub_nonneg.mpr (m.chart.cut.ub j))
  have ns : 0 ≤ S := sum_nonneg fun i _ => r i
  have ps : 0 ≤ s := div_nonneg ns pb.le
  have es : (1-δ)*s=S := mul_div_cancel₀ _ pb.ne'
  have sp : 0.24999*s ≤ p := by
    have q : 0.24999*S ≤ (1-δ)*p-h := m.paid.2
    apply le_of_mul_le_mul_left _ pb
    linarith only [q,es,m.paid.1]
  have sx : missed G (part Y t) i ⊆ part Y t := filter_subset ..
  have sz := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sx)) m.pd.le
  have ux : x ≤ 1 := by
    apply le_of_mul_le_mul_left _ pb
    linarith only [sz,eq,size]
  have nx : 0 ≤ x := nonneg_of_mul_nonneg_right (eq.ge.trans' (mul_nonneg m.pd.le
    (Nat.cast_nonneg _))) pb
  refine ⟨nx,ux,by linarith,?_,fun y => m.direct (mem_sdiff.mp hi).1 eq,
    s,ps,sp,?_⟩
  · obtain ⟨u,v⟩ := mem_sdiff.mp hi
    have l := m.book.large i (mem_sdiff.mpr ⟨u,fun j => v (m.book.sub' j)⟩)
    linarith
  intro y py sy
  let F := main (fun _ => δ) t
  have q (j : V) : F j ≤ δ := mul_le_of_le_one_right m.pd.le (m.chart.cut.ub j)
  have sumc (A : Finset V) : (∑ j ∈ A, F j) ≤ δ*A.card := by
    refine le_trans (sum_le_sum (s:=A) fun j _ => q j) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have u : 1-δ ≤ (1-δ)*(1+s) := by nlinarith
  have v : 1-δ+variance Y (fun _ => δ) t ≤ (1-δ)*(1+s) := by
    have l : variance Y (fun _ => δ) t ≤ S := by
      refine sum_le_sum fun i _ => ?_
      change δ*t i*(1-t i) ≤ R i
      exact mul_le_mul_of_nonneg_right (q i) (sub_nonneg.mpr (m.chart.cut.ub i))
    linarith
  have ny : 0 < y := by linarith
  have k := m.chart.sharp i (mem_sdiff.mp hi).1 ((1-δ)/y) ((1-δ)*(1+s))
    (by positivity) ((div_le_self pb.le (by linarith : 1 ≤ y)).trans u)
    (((sumc (part Y t)).trans size).trans u) v
  let A := missed G (part Y t) i
  simp only [sub_zero,mul_one] at k
  refine share_bound (f:=holes G (part Y t) F i) (b:=1-δ) (h:=h)
    ps ux sy pb py ?_ ((sumc A).trans (sz.trans (size.trans u))) ?_ ?_
  · have b : (∑ j ∈ A,F j)+(∑ j ∈ A,R j) = δ*A.card := by
      rw [← sum_add_distrib]
      have e (i : V) : F i+R i=δ := main_add (fun _ => δ) t _
      simp only [e,sum_const,nsmul_eq_mul,mul_comm]
    have t : (∑ j ∈ A,R j) ≤ S := sum_le_sum_of_subset_of_nonneg sx (fun i _ _ => r i)
    change (1-δ)*x = δ*A.card at eq
    change (1-δ)*(x-s) ≤ ∑ j ∈ A, F j
    linarith only [b,t,es,eq]
  · have q : 0.24999*S ≤ (1-δ)*p-h := m.paid.2
    linarith only [q,es]
  rw [sub_sub_cancel]
  exact k

end Start


namespace Point
variable (m : Point x e p)
include m

lemma clip (py : 0 < y) (up : y*x ≤ 1) :
    e-y*p ≤ 0.75001-0.25001*y*x := by
  have a := mul_le_mul_of_nonneg_left m.cap (sub_nonneg.mpr up)
  rcases eq_or_lt_of_le m.nx with he|he
  · rw [← he]
    linarith only [m.cap,mul_nonneg py.le m.np]
  have b := m.direct (1/x) (by positivity)
  rw [div_mul_cancel₀ _ he.ne'] at b
  field_simp at b
  linarith only [a,mul_le_mul_of_nonneg_left b py.le,mul_nonneg py.le he.le]

lemma fine (py : 2 ≤ y) (lo : 1-0.24999*y*x ≤ u)
    (hi : 1-x ≤ (1+(y-1)*x)*u) :
    e-y*p ≤ u := by
  have ny : 0 < y := by linarith
  have nx := m.nx
  have ux := m.ux
  have A : 0 < 1+(y-1)*x := by nlinarith
  have nu : 0 ≤ u := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr ux).trans hi) A
  obtain ⟨s,ps,sp,k⟩ := m.share
  rcases le_total x s with a|a
  · linarith only [lo,m.cap,mul_le_mul_of_nonneg_left sp ny.le,mul_le_mul_of_nonneg_left a ny.le]
  have B : 0 < 1-x+2*s+y*(x-s)*(1+s) := by
    have d : 1+(y-1)*x-(y-2)*s ≤ 1-x+2*s+y*(x-s)*(1+s) := by
      linarith only [mul_nonneg (mul_nonneg ny.le (sub_nonneg.mpr a)) ps]
    linarith only [d,mul_nonneg (show 0 ≤ y-2 by linarith) (sub_nonneg.mpr a),nx]
  have w : 1-x+2*s ≤ (1-x+2*s+y*(x-s)*(1+s))*(u+0.24999*y*s) := by
    have z : 1-x+2*s ≤ (1+(y-1)*x-(y-2)*s)*(u+0.24999*y*s) := by
      rcases eq_or_lt_of_le nx with f|f
      · have hs : s=0 := by linarith
        rw [← f,hs]; rw [← f] at hi
        linarith only [hi]
      apply le_of_mul_le_mul_left _ f
      have r := mul_le_mul_of_nonneg_left lo (show 0 ≤ s*(1+x) by positivity)
      have k := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr a)
      have v := mul_nonneg (mul_nonneg (mul_nonneg ny.le
        (show 0 ≤ y-2 by linarith)) (mul_nonneg ps nx)) (sub_nonneg.mpr a)
      linarith only [r,k,v]
    have d : 1+(y-1)*x-(y-2)*s ≤ 1-x+2*s+y*(x-s)*(1+s) := by
      linarith only [mul_nonneg (mul_nonneg ny.le (sub_nonneg.mpr a)) ps]
    exact z.trans (mul_le_mul_of_nonneg_right d (by positivity))
  apply le_of_mul_le_mul_left _ B
  linarith only [w,k y py a]

end Point


structure End (c y b x : ℝ) : Prop where
  low : y*x ≤ 1 → 0.75001-0.25001*y*x ≤ b-c*x
  mid : 1 ≤ y*x → y*x ≤ 3 → 1 ≤ (1+y*x)*(b-c*x)
  high : 3 ≤ y*x → 1-0.24999*y*x ≤ b-c*x ∧ 1-x ≤ (1+(y-1)*x)*(b-c*x)

structure Line (c y b u v : ℝ) : Prop where
  pc : 0 ≤ c
  py : 0 < y
  lo : End c y b u
  hi : End c y b v
  one : u ≤ 1/y → 1/y ≤ v → End c y b (1/y)
  three : u ≤ 3/y → 3/y ≤ v → End c y b (3/y)

lemma curve {a z : ℝ} (pc : 0 ≤ c) (py : 0 ≤ y)
    (lo : u ≤ x) (hi : x ≤ v)
    (one : a+z*u ≤ (1+y*u)*(b-c*u)) (two : a+z*v ≤ (1+y*v)*(b-c*v)) :
    a+z*x ≤ (1+y*x)*(b-c*x) := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|e
  · rwa [le_antisymm hi (e.ge.trans lo)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr lo), mul_nonneg (mul_nonneg pc py)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (sub_nonneg.mpr e.le))]

lemma straight {a z : ℝ} (lo : u ≤ x) (hi : x ≤ v)
    (one : a-z*u ≤ b-c*u) (two : a-z*v ≤ b-c*v) :
    a-z*x ≤ b-c*x := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|e
  · rwa [le_antisymm hi (e.ge.trans lo)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr lo)]

lemma Line.apply (l : Line c y b u v) (m : Point x e p) (lo : u ≤ x) (hi : x ≤ v) :
    e+c*x ≤ b+y*p := by
  have py := l.py
  suffices e-y*p ≤ b-c*x by linarith
  have fx : x ≤ 1/y → ∃ s, x ≤ s ∧ End c y b s ∧ y*s ≤ 1 := by
    intro a
    rcases le_total v (1/y) with h|h
    · exact ⟨v,hi,l.hi,(le_div_iff₀' py).mp h⟩
    exact ⟨1/y,a,l.one (lo.trans a) h,(mul_div_cancel₀ _ py.ne').le⟩
  rcases le_total (y*x) 1 with a|a
  · have f := (le_div_iff₀' py).mpr a
    obtain ⟨s,ls,os,ys⟩ := fx f
    apply le_trans (m.clip py a)
    exact straight (z:=0.25001*y) lo ls (l.lo.low ((le_div_iff₀' py).mp (lo.trans f))) (os.low ys)
  rcases le_total (y*x) 3 with d|d
  · have ex : ∃ s, s ≤ x ∧ End c y b s ∧ 1 ≤ y*s := by
      rcases le_total (1/y) u with j|j
      · exact ⟨u,lo,l.lo,(div_le_iff₀' py).mp j⟩
      have q := (div_le_iff₀' py).mpr a
      exact ⟨1/y,q,l.one j (q.trans hi),(mul_div_cancel₀ _ py.ne').ge⟩
    have ey : ∃ s, x ≤ s ∧ End c y b s ∧ y*s ≤ 3 := by
      rcases le_total v (3/y) with j|j
      · exact ⟨v,hi,l.hi,(le_div_iff₀' py).mp j⟩
      have q := (le_div_iff₀' py).mpr d
      exact ⟨3/y,q,l.three (lo.trans q) j,(mul_div_cancel₀ _ py.ne').le⟩
    obtain ⟨s,ls,os,ys⟩ := ex
    obtain ⟨t,lt,ot,yt⟩ := ey
    have h := curve (a:=1) (z:=0) (b:=b) l.pc py.le ls lt
      (by simpa using os.mid ys ((mul_le_mul_of_nonneg_left ls py.le).trans d))
      (by simpa using ot.mid (a.trans (mul_le_mul_of_nonneg_left lt py.le)) yt)
    simp only [zero_mul,add_zero] at h
    exact le_of_mul_le_mul_left ((m.direct y py).trans h) (by have := m.nx; positivity)
  have ex : ∃ s, s ≤ x ∧ End c y b s ∧ 3 ≤ y*s := by
    rcases le_total (3/y) u with j|j
    · exact ⟨u,lo,l.lo,(div_le_iff₀' py).mp j⟩
    have q := (div_le_iff₀' py).mpr d
    exact ⟨3/y,q,l.three j (q.trans hi),(mul_div_cancel₀ _ py.ne').ge⟩
  obtain ⟨s,ls,os,ys⟩ := ex
  have j := l.hi.high (d.trans (mul_le_mul_of_nonneg_left hi py.le))
  have i := os.high ys
  have py' : 2 ≤ y := by nlinarith [m.ux]
  refine m.fine py' (straight (z:=0.24999*y) ls hi i.1 j.1) ?_
  have h := curve (a:=1) (z:=-1) (b:=b) l.pc (show 0 ≤ y-1 by linarith)
    ls hi (by linarith only [i.2]) (by linarith only [j.2])
  linarith only [h]

end Wall

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wall
open Local617

variable {y c M n d a z j l u h Z H U L A : ℕ} {x e p : ℝ}

def unit (n : ℕ) : ℝ := (n:ℝ)/100000

def trial (c y M n d : ℕ) : Bool :=
  decide (100000*d < y*n ∨ 75001*100000*d+100000*c*n ≤ 100000*M*d+25001*y*n) &&
  decide (y*n < 100000*d ∨ 300000*d < y*n ∨
    100000^2*d^2+(100000*d+y*n)*c*n ≤ (100000*d+y*n)*M*d) &&
  decide (y*n < 300000*d ∨
    (100000^2*d+100000*c*n ≤ 100000*M*d+24999*y*n ∧
    100000^2*d^2+(100000*d+y*n)*c*n+100000*n*M*d ≤
      100000^2*n*d+(100000*d+y*n)*M*d+100000*n*c*n))

lemma trial_ok (ok : trial c y M n d) (pd : 0 < d) :
    End (unit c) (unit y) (unit M) ((n:ℝ)/d) := by
  unfold trial at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,g⟩ := ok
  have k : (0:ℝ) < d := by exact_mod_cast pd
  unfold unit
  constructor
  · intro f
    field_simp at f ⊢
    rcases a with a|a
    · rify at a
      linarith only [a,f]
    rify at a
    linarith only [a]
  · intro f h
    field_simp at f h ⊢
    rcases b with b|b|b <;> rify at b <;> linarith only [f,h,b]
  intro f
  field_simp at f
  rcases g with g|⟨g,w⟩
  · rify at g
    linarith only [g,f]
  rify at g w
  constructor <;> field_simp <;> linarith only [g,w]


def wire (c y M l u : ℕ) : Bool :=
  decide (0 < y) && trial c y M l 100000 && trial c y M u 100000 &&
  (decide (100000^2 < y*l ∨ y*u < 100000^2) || trial c y M 100000 y) &&
  (decide (3*100000^2 < y*l ∨ y*u < 3*100000^2) || trial c y M 300000 y)

lemma wire_ok (ok : wire c y M l u) :
    Line (unit c) (unit y) (unit M) (unit l) (unit u) := by
  simp only [wire,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨py,a⟩,b⟩,r⟩,s⟩ := ok
  have p : (0:ℝ) < y := by exact_mod_cast py
  refine ⟨by unfold unit; positivity,by unfold unit; positivity,
    by simpa [unit] using trial_ok a (by decide),
    by simpa [unit] using trial_ok b (by decide),?_,?_⟩
  · intro h g
    unfold unit at h g
    field_simp at h g
    rcases r with (r|r)|r
    · rify at r; linarith
    · rify at r; linarith
    rw [show 1/unit y = (↑(100000:ℕ):ℝ)/y by unfold unit; push_cast; field_simp]
    exact trial_ok r py
  intro h g
  unfold unit at h g
  field_simp at h g
  rcases s with (s|s)|s
  · rify at s; linarith
  · rify at s; linarith
  rw [show 3/unit y = (↑(300000:ℕ):ℝ)/y by unfold unit; push_cast; field_simp; ring]
  exact trial_ok s py


variable {S R : Finset V} {B : ℝ} {F E : V → ℝ}

structure Board (X : Finset V) (F E : V → ℝ) (p B : ℝ) (Z d H : ℕ) : Prop where
  pos : 0 < B
  zd : 1 ≤ d
  np : 0 ≤ p
  size : X.card = Z+d
  step : ∀ i ∈ X, Point (F i) (E i) p
  room : ∀ i ∈ X, B*F i+d ≤ B+1
  cap : ∀ S ⊆ X, 2*B*((S.card:ℝ)-d-∑ i ∈ S, F i) ≤ (S.card:ℝ)*(S.card-1)
  few : ∀ S ⊆ X, S.card=d →
    2*(H:ℝ) ≤ 2*B*(∑ i ∈ S, F i)+(d:ℝ)*(d-1)

def floorTest (L U d H j l : ℕ) : Bool :=
  decide (l=0 ∨
    2*L*j*l+100000*(2*L*d+j*j) ≤ 200000*L*j+100000*j ∨
    (d ≤ j ∧ 2*U*d*l+100000*d*d ≤ 200000*H+100000*d))

def topTest (U d u : ℕ) : Bool := decide (100000*(U+1) ≤ U*u+100000*d)

namespace Board
variable (brd : Board X F E p B Z d H)
include brd

lemma upper (hu : B ≤ U) (ok : topTest U d u) {i : V} (hi : i ∈ X) :
    F i ≤ unit u := by
  have a : 100000*(U+1) ≤ U*u+100000*d := of_decide_eq_true ok
  rify at a
  apply le_of_mul_le_mul_left _ (brd.pos.trans_le hu)
  unfold unit
  have w := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (brd.step i hi).ux)
  linarith only [a,brd.room i hi,w]

lemma slope (hl : (L:ℝ) ≤ B) (pl : 0 < L) (ss : S ⊆ X) :
    2*(L:ℝ)*((S.card:ℝ)-d-∑ i ∈ S, F i) ≤ (S.card:ℝ)*(S.card-1) := by
  have k : (0:ℝ) ≤ (S.card:ℝ)*(S.card-1) := by
    rcases Nat.eq_zero_or_pos S.card with e|e
    · simp [e]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast e))
  rcases le_total ((S.card:ℝ)-d-∑ i ∈ S,F i) 0 with t|t
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans k
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl] : 2*(L:ℝ) ≤ 2*B) t).trans
    (brd.cap S ss)

lemma lower (hl : (L:ℝ) ≤ B) (hu : B ≤ U) (pl : 0 < L)
    (ss : S ⊆ X) (nj : S.card=j) (pj : 0 < j) (nx : 0 ≤ x)
    (ub : ∀ i ∈ S, F i ≤ x) (ok : floorTest L U d H j l) : unit l ≤ x := by
  have pL : (0:ℝ) < L := by exact_mod_cast pl
  have pU := brd.pos.trans_le hu
  have pJ : (0:ℝ) < j := by exact_mod_cast pj
  have pD : (0:ℝ) < d := by exact_mod_cast brd.zd
  unfold unit
  simp only [floorTest,decide_eq_true_eq] at ok
  rcases ok with h|h|⟨q,h⟩
  · simpa [h] using nx
  · have s := brd.slope hl pl ss
    have m := sum_le_sum ub
    rw [sum_const,nsmul_eq_mul,nj] at m
    rw [nj] at s
    rify at h
    apply le_of_mul_le_mul_left _ (mul_pos pL pJ)
    linarith only [h,s,mul_le_mul_of_nonneg_left m pL.le]
  obtain ⟨R,sr,nr⟩ := S.exists_subset_card_eq (by omega : d ≤ S.card)
  have s := brd.few R (sr.trans ss) nr
  have m := sum_le_sum (s:=R) fun i hi => ub i (sr hi)
  rw [sum_const,nsmul_eq_mul,nr] at m
  have n := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg pD.le nx)
  rify at h
  apply le_of_mul_le_mul_left _ (mul_pos pU pD)
  linarith only [h,s,n,mul_le_mul_of_nonneg_left m brd.pos.le]

end Board

structure Ticket where
  l : ℕ
  y : ℕ
  M : ℕ

def countPay : List Ticket → ℕ
  | [] => 0
  | w::ws => w.y+countPay ws
def countCost : List Ticket → ℕ
  | [] => 0
  | w::ws => w.M+countCost ws

def tests (L U d H c u : ℕ) (j : ℕ) : List Ticket → Bool
  | [] => true
  | w::ws => floorTest L U d H j w.l && wire c w.y w.M w.l u && tests L U d H c u (j+1) ws

lemma unit_add (a b : ℕ) : unit (a+b) = unit a + unit b := by
  unfold unit
  rw [Nat.cast_add,add_div]

lemma Board.run (brd : Board X F E p B Z d H) (hl : (L:ℝ) ≤ B) (hu : B ≤ U)
    (pl : 0 < L) (up : topTest U d u) (ws : List Ticket)
    (ok : tests L U d H c u (S.card+1) ws)
    (len : R.card=ws.length) (ds : Disjoint S R) (eq : S∪R=X)
    (prior : ∀ i ∈ S, ∀ j ∈ R, F i ≤ F j) :
    (∑ i ∈ R, (E i+unit c*F i)) ≤ unit (countCost ws)+unit (countPay ws)*p := by
  induction ws generalizing S R with
  | nil =>
    have e : R=∅ := card_eq_zero.mp len
    simp [e,unit,countCost,countPay]
  | cons w ws ih =>
    simp only [tests,Bool.and_eq_true] at ok
    have r : R.Nonempty := card_pos.mp (by rw [len,List.length_cons]; omega)
    obtain ⟨i,hi,mn⟩ := R.exists_min_image F r
    have si : i ∉ S := fun h => disjoint_left.mp ds h hi
    have hx : i ∈ X := eq ▸ mem_union_right S hi
    have st : insert i S ⊆ X := insert_subset hx (eq ▸ subset_union_left)
    have s := brd.step i hx
    have fl := brd.lower hl hu pl st (card_insert_of_notMem si) (by omega) s.nx (by
      intro k hk
      rcases mem_insert.mp hk with e|h
      · rw [e]
      exact prior k h i hi) ok.1.1
    have gt := (wire_ok ok.1.2).apply s fl (brd.upper hu up hx)
    have z := ih (S:=insert i S) (R:=R.erase i)
      (by rw [card_insert_of_notMem si]; exact ok.2)
      (by rw [List.length_cons] at len; have := card_erase_add_one hi; omega)
      (by rw [disjoint_insert_left]; exact ⟨notMem_erase _ _,ds.mono_right (erase_subset ..)⟩)
      (by rw [insert_union,← union_insert,insert_erase hi,eq])
      (by
        intro k hk j hj
        have h := (mem_erase.mp hj).2
        rcases mem_insert.mp hk with e|v
        · exact e ▸ mn j h
        exact prior k v j h)
    rw [← add_sum_erase _ _ hi,countPay,countCost,unit_add,unit_add]
    linarith only [z,gt]


def checks (L U Z d H A c u : ℕ) (ws : List Ticket) : Bool :=
  decide (0 < L ∧ ws.length=Z+d ∧ countPay ws ≤ 100000*L ∧
    2*L*(countCost ws+A)+c*((Z+d)*(Z+d)) <
      2*L*(100000*d+c*Z)+c*(Z+d)) &&
    topTest U d u && tests L U d H c u 1 ws

lemma Board.close (brd : Board X F E p B Z d H) (hl : (L:ℝ) ≤ B) (hu : B ≤ U)
    {ws : List Ticket} (ok : checks L U Z d H A c u ws) :
    (∑ i ∈ X,E i)+unit A < d+B*p := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pl,le,py,main⟩,up⟩,ok⟩ := ok
  have t := brd.run hl hu pl up ws (S:=∅) (R:=X) ok (brd.size.trans le.symm)
    (by simp) (empty_union X) (by simp)
  rw [sum_add_distrib,← mul_sum] at t
  have s := brd.slope hl pl (show X ⊆ X from by rfl)
  rw [brd.size,Nat.cast_add] at s
  have pc : 0 ≤ unit c := by unfold unit; positivity
  have ep : unit (countPay ws) ≤ B := by
    apply le_trans _ hl
    unfold unit
    rify at py
    linarith only [py]
  have k : (∑ i ∈ X,E i)+unit c*(∑ i ∈ X,F i) ≤ unit (countCost ws)+B*p :=
    t.trans (add_le_add_right (mul_le_mul_of_nonneg_right ep brd.np) _)
  have pL : (0:ℝ) < L := by exact_mod_cast pl
  apply lt_of_mul_lt_mul_left _ pL.le
  rify at main
  have cost := mul_le_mul_of_nonneg_left s pc
  have bound := mul_le_mul_of_nonneg_left k pL.le
  unfold unit at *
  linarith only [main,cost,bound]


structure Strip where
  high : ℕ
  c : ℕ
  u : ℕ
  ws : List Ticket

def spans (U Z d H A : ℕ) (L : ℕ) : List Strip → Bool
  | [] => decide (U < L)
  | v::vs => checks L v.high Z d H A v.c v.u v.ws && spans U Z d H A (v.high+1) vs

def ranges (L U Z H A d : ℕ) : List (List Strip) → Bool
  | [] => decide (75001*Z+A < 24999*d)
  | vs::vss => spans U Z d H A L vs && ranges L U Z H A (d+1) vss

lemma Board.strip {q : ℕ} (brd : Board X F E p q Z d H)
    (hl : L ≤ q) (hu : q ≤ U)
    {vs : List Strip} (ok : spans U Z d H A L vs) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vs generalizing L with
  | nil =>
    have : U < L := of_decide_eq_true ok
    omega
  | cons v vs ih =>
    rw [spans,Bool.and_eq_true] at ok
    rcases le_or_gt q v.high with w|w
    · exact brd.close (by exact_mod_cast hl) (by exact_mod_cast w) ok.1
    exact ih (L:=v.high+1) w ok.2

lemma Board.range {q : ℕ} (brd : Board X F E p q Z d H)
    (hl : L ≤ q) (hu : q ≤ U) (hd : j ≤ d)
    {vss : List (List Strip)} (ok : ranges L U Z H A j vss) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vss generalizing j with
  | nil =>
    have a : 75001*Z+A < 24999*j := of_decide_eq_true ok
    have t := sum_le_sum fun i hi => (brd.step i hi).cap
    rw [sum_const,nsmul_eq_mul,brd.size,Nat.cast_add] at t
    rify at a hd
    unfold unit
    linarith only [t,hd,a,mul_nonneg (Nat.cast_nonneg q) brd.np]
  | cons vs vss ih =>
    rw [ranges,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le hd with w|w
    · subst j
      exact brd.strip hl hu ok.1
    exact ih w ok.2

def Estimate (L U Z H A : ℕ) : Prop :=
  ∀ (V : Type) (X : Finset V) (F E : V → ℝ) (p : ℝ) (q d : ℕ),
    L ≤ q → q ≤ U → Board X F E p q Z d H →
      (∑ i ∈ X,E i)+unit A < d+q*p

lemma estimate (vss : List (List Strip)) (ok : ranges L U Z H A 1 vss) :
    Estimate L U Z H A := by
  intro V X F E p q d hl hu b
  exact b.range hl hu b.zd ok

end Wall

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wall

def railData1 : List (List Strip) :=
  [[⟨158,0x50aa,0x186a0,[⟨0x18b9,0x5bdba0,0x5231⟩,⟨0xc07b,0xd6d80,0x50ab⟩]⟩],
   [⟨158,0x63d1,0x18428,[⟨0,0x19064,0x124fa⟩,⟨0xb20,0x57e400,0x96c9⟩,⟨0x7c8c,0xfd4bc,0x636d⟩]⟩],
   [⟨158,0xd9d6,0x181af,[⟨0,0x51c98,0x124fa⟩,⟨0,0x51c98,0x124fa⟩,⟨0x5c4,0x55c120,0xd72e⟩,⟨0x592a,0x94ed0,0xd7e7⟩]⟩],
   [⟨158,0x2a8c,0x17f36,[⟨0,0xabe0,0x124fa⟩,⟨0,0xabe0,0x124fa⟩,⟨0,0xabe0,0x124fa⟩,⟨632,0x1b2920,0x11a42⟩,⟨0x42cd,0x4c10a8,0x29e6⟩]⟩],
   [⟨158,0x29cf,0x17cbd,[⟨0,0xa7f8,0x124fa⟩,⟨0,0xa7f8,0x124fa⟩,⟨0,0xa7f8,0x124fa⟩,⟨0,0xa7f8,0x124fa⟩,⟨0,0xa7f8,0x124fa⟩,⟨0x32f3,0x65edc0,0x28e7⟩]⟩]]

lemma rail1 : Estimate 69 158 1 10 0x122a0 :=
  estimate railData1 (by decide +kernel)

def railData2 : List (List Strip) :=
  [[⟨158,0x584b,0x186a0,[⟨0x18b9,0x539e40,0x58a8⟩,⟨0xc07b,0xc2178,0x584c⟩,⟨0xfec1,0x98968,0x584c⟩]⟩],
   [⟨158,0x61d2,0x18428,[⟨0,0x18894,0x124fa⟩,⟨0xb20,0x4c9960,0xa38f⟩,⟨0x7c8c,0xffbcc,0x6171⟩,⟨0xbad2,0xb2390,0x6192⟩]⟩],
   [⟨158,0x392a,0x181af,[⟨0,0xe678,0x124fa⟩,⟨0,0xe678,0x124fa⟩,⟨0x5c4,0x248b78,0x1034c⟩,⟨0x592a,0x290bd0,0x38aa⟩,⟨0x90ed,0x19dd18,0x38bd⟩]⟩],
   [⟨158,0x3178,0x17f36,[⟨0,0xc738,0x124fa⟩,⟨0,0xc738,0x124fa⟩,⟨0,0xc738,0x124fa⟩,⟨632,0xdea8,0x124ef⟩,⟨0x42cd,0x406460,0x30b6⟩,⟨0x740e,0x25b070,0x30d8⟩]⟩],
   [⟨158,0x3e87,0x17cbd,[⟨0,0xfbf4,0x124fa⟩,⟨0,0xfbf4,0x124fa⟩,⟨0,0xfbf4,0x124fa⟩,⟨0,0xfbf4,0x124fa⟩,⟨0,0xfbf4,0x124fa⟩,⟨0x32f3,0x40c608,0x3d2f⟩,⟨0x5e9f,0x238d90,0x3d63⟩]⟩],
   [⟨158,0x4ec4,0x17a44,[⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0x26d1,0x40c608,0x4c93⟩,⟨0x4dd7,0x210908,0x4cdd⟩]⟩],
   [⟨158,0x63ee,0x177cb,[⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0x1d03,0x406460,0x6081⟩,⟨0x4029,0x1de840,0x60ec⟩]⟩],
   [⟨158,0x8bdc,0x17552,[⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0,0x251c0,0x124fa⟩,⟨0x14c2,0x3bd080,0x8622⟩,⟨0x34a6,0x1adb00,0x86b1⟩]⟩]]

lemma rail2 : Estimate 69 158 2 10 0x122a0 :=
  estimate railData2 (by decide +kernel)

def railData3 : List (List Strip) :=
  [[⟨98,0x4834,0x186a0,[⟨0x27dc,0x4371a0,0x483b⟩,⟨0xc07b,0xf2eb8,0x4835⟩,⟨0xfec1,0xbdd1c,0x4835⟩,⟨0x11c7a,0xacbac,0x4835⟩]⟩,
    ⟨158,0x4535,0x186a0,[⟨0x18b9,0x6fb1c0,0x4614⟩,⟨0xc156,0xfde80,0x4536⟩,⟨0x10078,0xc524c,0x4536⟩,⟨0x11f0c,0xb2d54,0x4536⟩]⟩],
   [⟨158,0x62bc,0x18428,[⟨0,0x18c7c,0x124fa⟩,⟨0xb20,0x433708,0xb013⟩,⟨0x7c8c,0xfde80,0x625a⟩,⟨0xbad2,0xb19cc,0x6274⟩,⟨0xdf0d,0x98968,0x6282⟩]⟩],
   [⟨98,0xafe6,0x17ea8,[⟨0,0x37c94,0x124fa⟩,⟨0,0x37c94,0x124fa⟩,⟨0x94c,0x408b70,0xc6d8⟩,⟨0x592a,0xcee8c,0xad45⟩,⟨0x90ed,0xac1e8,0xad76⟩,⟨0xb528,0xa1220,0xad8a⟩]⟩,
    ⟨158,0x7a6b,0x181af,[⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0x5c4,0x677460,0xc50d⟩,⟨0x5bbc,0x13d620,0x7942⟩,⟨0x945b,0xd0214,0x7975⟩,⟨0xb972,0xacbac,0x7994⟩]⟩],
   [⟨158,0x3e82,0x17f36,[⟨0,0xfbf4,0x124fa⟩,⟨0,0xfbf4,0x124fa⟩,⟨0,0xfbf4,0x124fa⟩,⟨632,0x103c4,0x124f6⟩,⟨0x42cd,0x317040,0x3d8e⟩,⟨0x740e,0x1d1168,0x3dba⟩,⟨0x966d,0x16cfd8,0x3dd4⟩]⟩],
   [⟨158,0x4d82,0x17cbd,[⟨0,0x1368c,0x124fa⟩,⟨0,0x1368c,0x124fa⟩,⟨0,0x1368c,0x124fa⟩,⟨0,0x1368c,0x124fa⟩,⟨0,0x1368c,0x124fa⟩,⟨0x32f3,0x324718,0x4bdb⟩,⟨0x5e9f,0x1bc560,0x4c1b⟩,⟨0x7eab,0x152228,0x4c47⟩]⟩],
   [⟨158,0x5fbd,0x17a44,[⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0x26d1,0x32cfd0,0x5d18⟩,⟨0x4dd7,0x1a17b0,0x5d75⟩,⟨0x6b90,0x134d68,0x5db8⟩]⟩],
   [⟨158,0x867f,0x177cb,[⟨0,0x23474,0x124fa⟩,⟨0,0x23474,0x124fa⟩,⟨0,0x23474,0x124fa⟩,⟨0,0x23474,0x124fa⟩,⟨0,0x23474,0x124fa⟩,⟨0,0x23474,0x124fa⟩,⟨0,0x23474,0x124fa⟩,⟨0x1d03,0x2e6300,0x81e6⟩,⟨0x4029,0x1842f0,0x825c⟩,⟨0x5bb6,0x132658,0x829e⟩]⟩],
   [⟨158,0xa947,0x17552,[⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0,0x32898,0x124fa⟩,⟨0x14c2,0x2c6730,0xa267⟩,⟨0x34a6,0x1437c8,0xa324⟩,⟨0x4e3a,0xf5f8c,0xa392⟩]⟩],
   [⟨158,0xf084,0x172d9,[⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0,0x5a550,0x124fa⟩,⟨0xd96,0x205940,0xe555⟩,⟨0x2ab7,0xcaa30,0xe6d6⟩,⟨0x4284,0x975e0,0xe7ac⟩]⟩],
   [⟨158,0x6e28,0x17060,[⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0,0x1bb5c,0x124fa⟩,⟨0x734,0x1fbd0,0x124aa⟩,⟨0x21f7,0x352d48,0x688f⟩,⟨0x382d,0x20ce70,0x68fa⟩]⟩],
   [⟨158,0x90de,0x16de7,[⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨0,0x26b24,0x124fa⟩,⟨362,0x276dc,0x124ee⟩,⟨0x1a20,0x2f7470,0x888c⟩,⟨0x2ee8,0x1cc348,0x8918⟩]⟩]]

lemma rail3 : Estimate 69 158 3 10 0x122a0 :=
  estimate railData3 (by decide +kernel)

def railData4 : List (List Strip) :=
  [[⟨98,0x4e48,0x186a0,[⟨0x27dc,0x3d3010,0x4e49⟩,⟨0xc07b,0xde2b0,0x4e49⟩,⟨0xfec1,0xadf34,0x4e49⟩,⟨0x11c7a,0x9eb10,0x4e49⟩,⟨0x12d2d,0x96c1c,0x4e49⟩]⟩,
    ⟨158,0x49d5,0x186a0,[⟨0x18b9,0x685ec0,0x4a29⟩,⟨0xc156,0xec34c,0x49d6⟩,⟨0x10078,0xb8538,0x49d6⟩,⟨0x11f0c,0xa73c8,0x49d6⟩,⟨0x1309b,0x9f4d4,0x49d6⟩]⟩],
   [⟨98,0x630a,0x182a4,[⟨0,0x18c7c,0x124fa⟩,⟨0x11ef,0x3a5d68,0x9248⟩,⟨0x7c8c,0xfde80,0x626b⟩,⟨0xbad2,0xb19cc,0x6295⟩,⟨0xdf0d,0x9932c,0x62ac⟩,⟨0xf643,0x8cfdc,0x62ba⟩]⟩,
    ⟨158,0x622a,0x18428,[⟨0,0x18a88,0x124fa⟩,⟨0xb20,0x68ace0,0x870c⟩,⟨0x7e43,0xfb770,0x61c9⟩,⟨0xbd64,0xafc80,0x61e4⟩,⟨0xe27b,0x96c1c,0x61f3⟩,⟨0xfa8d,0x8b290,0x61fb⟩]⟩],
   [⟨98,0xd373,0x17ea8,[⟨0,0x4f588,0x124fa⟩,⟨0,0x4f588,0x124fa⟩,⟨0x94c,0x3b8260,0xcf5c⟩,⟨0x592a,0x9a6b4,0xd06b⟩,⟨0x90ed,0x8bc54,0xd08e⟩,⟨0xb528,0x8bc54,0xd08e⟩,⟨0xce3b,0x8bc54,0xd08e⟩]⟩,
    ⟨158,0xc147,0x181af,[⟨0,0x45f24,0x124fa⟩,⟨0,0x45f24,0x124fa⟩,⟨0x5c4,0x67c280,0xc5cf⟩,⟨0x5bbc,0xadf34,0xbf89⟩,⟨0x945b,0x96c1c,0xbfa5⟩,⟨0xb972,0x96c1c,0xbfa5⟩,⟨0xd360,0x8cfdc,0xbfb3⟩]⟩],
   [⟨158,0x4988,0x17f36,[⟨0,0x126ec,0x124fa⟩,⟨0,0x126ec,0x124fa⟩,⟨0,0x126ec,0x124fa⟩,⟨632,0x13c68,0x124f0⟩,⟨0x42cd,0x28e4c0,0x486b⟩,⟨0x740e,0x182f68,0x489d⟩,⟨0x966d,0x12ff48,0x48be⟩,⟨0xaf7f,0x108484,0x48d6⟩]⟩],
   [⟨158,0x59d9,0x17cbd,[⟨0,0x16760,0x124fa⟩,⟨0,0x16760,0x124fa⟩,⟨0,0x16760,0x124fa⟩,⟨0,0x16760,0x124fa⟩,⟨0,0x16760,0x124fa⟩,⟨0x32f3,0x29f630,0x57f2⟩,⟨0x5e9f,0x175890,0x583d⟩,⟨0x7eab,0x11c6c8,0x5872⟩,⟨0x96f7,0xf2eb8,0x5898⟩]⟩],
   [⟨158,0x7f28,0x17a44,[⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0x26d1,0x26ae58,0x7ba4⟩,⟨0x4dd7,0x16bc50,0x7bfd⟩,⟨0x6b90,0x1120c4,0x7c45⟩,⟨0x82c6,0xe6b68,0x7c7b⟩]⟩],
   [⟨158,0x9cbc,0x177cb,[⟨0,0x2c6f0,0x124fa⟩,⟨0,0x2c6f0,0x124fa⟩,⟨0,0x2c6f0,0x124fa⟩,⟨0,0x2c6f0,0x124fa⟩,⟨0,0x2c6f0,0x124fa⟩,⟨0,0x2c6f0,0x124fa⟩,⟨0,0x2c6f0,0x124fa⟩,⟨0x1d03,0x24ed20,0x976c⟩,⟨0x4029,0x137478,0x97fe⟩,⟨0x5bb6,0xf7cd8,0x984c⟩,⟨0x71bd,0xdf638,0x9876⟩]⟩],
   [⟨158,0xbd41,0x17552,[⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0,0x3f7a0,0x124fa⟩,⟨0x14c2,0x206cc8,0xc185⟩,⟨0x34a6,0x10dc68,0xb681⟩,⟨0x4e3a,0xce4c8,0xb701⟩,⟨0x6312,0xb5e28,0xb74a⟩]⟩],
   [⟨158,0x81f7,0x172d9,[⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0,0x2191c,0x124fa⟩,⟨0xd96,0x4c4b4,0x11ee1⟩,⟨0x2ab7,0x238d90,0x7c51⟩,⟨0x4284,0x192d50,0x7cab⟩,⟨0x5639,0x14e790,0x7ce7⟩]⟩],
   [⟨158,0x9883,0x17060,[⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0,0x29fe0,0x124fa⟩,⟨0x734,0x2bf20,0x1248c⟩,⟨0x21f7,0x228fa8,0x90de⟩,⟨0x382d,0x16f6e8,0x9163⟩,⟨0x4acf,0x12c4b0,0x91bc⟩]⟩],
   [⟨158,0xb70c,0x16de7,[⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨362,0x3a3a4,0x124cb⟩,⟨0x1a20,0x1a0428,0xc2c1⟩,⟨0x2ee8,0x1410b8,0xad76⟩,⟨0x4089,0xfde80,0xadfc⟩]⟩],
   [⟨158,0x1130d,0x16b6e,[⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0x1301,0x6b6c0,0x11d73⟩,⟨0x267f,0x71868,0x11354⟩,⟨0x3732,0x7aae4,0x1067f⟩]⟩],
   [⟨158,0x97b2,0x168f6,[⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0xc74,0x2af80,0x12455⟩,⟨0x1ec8,0x271000,0x8d6d⟩,⟨0x2e9f,0x1b8ac8,0x8df3⟩]⟩],
   [⟨158,0xa899,0x1667d,[⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0x65e,0x30d40,0x1248a⟩,⟨0x17a4,0x1d5f88,0xbea2⟩,⟨0x26af,0x1b5030,0x9d95⟩]⟩]]

lemma rail4 : Estimate 69 158 4 10 0x122a0 :=
  estimate railData4 (by decide +kernel)

def railData5 : List (List Strip) :=
  [[⟨98,0x4b3c,0x186a0,[⟨0x33d1,0x31be60,0x4b3e⟩,⟨0xc07b,0xe88b4,0x4b3d⟩,⟨0xfec1,0xb5464,0x4b3f⟩,⟨0x11c7a,0xa4cb8,0x4b41⟩,⟨0x12d2d,0x9d788,0x4b3d⟩,⟨0x1375e,0x98968,0x4b42⟩]⟩,
    ⟨158,0x440c,0x186a0,[⟨0x2023,0x596aa0,0x4411⟩,⟨0xc156,0x102ca0,0x440d⟩,⟨0x10078,0xc8ce4,0x440d⟩,⟨0x11f0c,0xb67ec,0x440d⟩,⟨0x1309b,0xad570,0x440d⟩,⟨0x13ba8,0xa7d8c,0x440d⟩]⟩],
   [⟨98,0x6308,0x182a4,[⟨0,0x18c7c,0x124fa⟩,⟨0x17ea,0x320c80,0x87ed⟩,⟨0x7c8c,0xfde80,0x6269⟩,⟨0xbad2,0xb19cc,0x6293⟩,⟨0xdf0d,0x98968,0x62ac⟩,⟨0xf643,0x8cfdc,0x62b8⟩,⟨0x10608,0x85aac,0x62c2⟩]⟩,
    ⟨158,0x622d,0x18428,[⟨0,0x18a88,0x124fa⟩,⟨0xed5,0x606f80,0x76a1⟩,⟨0x7e43,0xfb770,0x61cc⟩,⟨0xbd64,0xafc80,0x61e7⟩,⟨0xe27b,0x96c1c,0x61f6⟩,⟨0xfa8d,0x8b290,0x61fe⟩,⟨0x10b2e,0x83d60,0x6204⟩]⟩],
   [⟨98,0xac8d,0x17ea8,[⟨0,0x35b60,0x124fa⟩,⟨0,0x35b60,0x124fa⟩,⟨0xd49,0x2e2868,0xc669⟩,⟨0x592a,0xd5034,0xa9f7⟩,⟨0x90ed,0xb0644,0xaa28⟩,⟨0xb528,0xa25a8,0xaa41⟩,⟨0xce3b,0x93b48,0xaa5f⟩,⟨0xe053,0x8b290,0xaa74⟩]⟩,
    ⟨158,0x62c5,0x181af,[⟨0,0x18c7c,0x124fa⟩,⟨0,0x18c7c,0x124fa⟩,⟨0x83d,0x52b3e0,0xb85c⟩,⟨0x5bbc,0x150ea0,0x61e2⟩,⟨0x945b,0xd9490,0x6215⟩,⟨0xb972,0xb2d54,0x6234⟩,⟨0xd360,0x9fe98,0x6249⟩,⟨0xe654,0x96c1c,0x6255⟩]⟩],
   [⟨158,0x536f,0x17f36,[⟨0,0x14dfc,0x124fa⟩,⟨0,0x14dfc,0x124fa⟩,⟨0,0x14dfc,0x124fa⟩,⟨0x453,0x17700,0x124dc⟩,⟨0x42cd,0x232be8,0x522e⟩,⟨0x740e,0x14e790,0x5267⟩,⟨0x966d,0x1070fc,0x528d⟩,⟨0xaf7f,0xe4e1c,0x52a8⟩,⟨0xc25e,0xd159c,0x52bb⟩]⟩],
   [⟨158,0x697f,0x17cbd,[⟨0,0x1a7d4,0x124fa⟩,⟨0,0x1a7d4,0x124fa⟩,⟨0,0x1a7d4,0x124fa⟩,⟨0,0x1a7d4,0x124fa⟩,⟨379,0x1a7d4,0x124f9⟩,⟨0x32f3,0x241648,0x6742⟩,⟨0x5e9f,0x1437c8,0x6798⟩,⟨0x7eab,0xf7cd8,0x67d3⟩,⟨0x96f7,0xd3cac,0x6802⟩,⟨0xa9d6,0xbfa68,0x681e⟩]⟩],
   [⟨158,0x9262,0x17a44,[⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0x26d1,0x1dd4b8,0x934b⟩,⟨0x4dd7,0x12b128,0x8ecb⟩,⟨0x6b90,0xf869c,0x8f0f⟩,⟨0x82c6,0xdd8ec,0x8f28⟩,⟨0x9540,0xc65d4,0x8f68⟩]⟩],
   [⟨158,0xb431,0x177cb,[⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0x1d03,0x1d5f88,0xae28⟩,⟨0x4029,0xfb770,0xaed8⟩,⟨0x5bb6,0xca06c,0xaf35⟩,⟨0x71bd,0xb71b0,0xaf65⟩,⟨0x839f,0xaf2bc,0xaf7d⟩]⟩],
   [⟨158,0x90ee,0x17552,[⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0,0x27100,0x124fa⟩,⟨0x14c2,0x9b078,0x10bb9⟩,⟨0x34a6,0x18b820,0x8e3e⟩,⟨0x4e3a,0x1339e0,0x8bf1⟩,⟨0x6312,0x10b558,0x8c2d⟩,⟨0x7445,0xf6950,0x8c4c⟩]⟩],
   [⟨158,0xa14c,0x172d9,[⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0xd96,0x4e200,0x11fb7⟩,⟨0x2ab7,0x19f0a0,0x9a5b⟩,⟨0x4284,0x128a18,0x9ad7⟩,⟨0x5639,0xfadac,0x9b26⟩,⟨0x66b5,0xe4458,0x9b5d⟩]⟩],
   [⟨158,0xb91e,0x17060,[⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0x734,0x3c6cc,0x123ee⟩,⟨0x21f7,0x14c080,0xc314⟩,⟨0x382d,0x110378,0xb0ae⟩,⟨0x4acf,0xdfffc,0xb122⟩,⟨0x5a94,0xc8320,0xb18f⟩]⟩],
   [⟨158,0xff87,0x16de7,[⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨362,0x606f8,0x12481⟩,⟨0x1a20,0x65518,0x11af5⟩,⟨0x2ee8,0xa73c8,0xf354⟩,⟨0x4089,0x89f08,0xf408⟩,⟨0x4f9c,0x7f904,0xf462⟩]⟩],
   [⟨158,0xb74c,0x16b6e,[⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0,0x397ec,0x124fa⟩,⟨0x1301,0x3b72c,0x12253⟩,⟨0x267f,0x15d1f0,0xb433⟩,⟨0x3732,0x11da50,0xad21⟩,⟨0x4599,0xf2eb8,0xad8a⟩]⟩],
   [⟨158,0xade0,0x168f6,[⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0,0x33a2c,0x124fa⟩,⟨0xc74,0x343f0,0x123de⟩,⟨0x1ec8,0x13c298,0xcf0a⟩,⟨0x2e9f,0x12ff48,0xb1e4⟩,⟨0x3c62,0x1214e8,0xa4d3⟩]⟩],
   [⟨158,0xbcb7,0x1667d,[⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c2e4,0x124fa⟩,⟨0x65e,0x3cca8,0x12419⟩,⟨0x17a4,0x3f1c4,0x1211e⟩,⟨0x26af,0x16e360,0xafdb⟩,⟨0x33d8,0x123bf8,0xb01a⟩]⟩],
   [⟨158,0xaa4a,0x16404,[⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨0,0x3131c,0x124fa⟩,⟨170,0x3131c,0x124ee⟩,⟨0x10fb,0x31ed4,0x123b2⟩,⟨0x1f49,0x19b608,0xb3e6⟩,⟨0x2bdf,0x182f68,0x9fa2⟩]⟩],
   [⟨158,0x9d89,0x1618b,[⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0,0x2b174,0x124fa⟩,⟨0xab9,0x2b750,0x12487⟩,⟨0x1857,0x1bc560,0xc0dd⟩,⟨0x2464,0x1a5248,0xa484⟩]⟩],
   [⟨158,0x7d85,0x15f12,[⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0,0x1fbd0,0x124fa⟩,⟨0x4cf,0x1fbd0,0x124f5⟩,⟨0x11ca,0x21a548,0xc8a0⟩,⟨0x1d55,0x1ff798,0xa13c⟩]⟩]]

lemma rail5 : Estimate 69 158 5 13 0x122a0 :=
  estimate railData5 (by decide +kernel)

def railData6 : List (List Strip) :=
  [[⟨98,0x476e,0x186a0,[⟨0x4bbb,0x24b288,0x476f⟩,⟨0xc07b,0xf5f8c,0x476f⟩,⟨0xfec1,0xbfa68,0x4770⟩,⟨0x11c7a,0xadf34,0x4776⟩,⟨0x12d2d,0xa6040,0x476f⟩,⟨0x1375e,0xa1220,0x4772⟩,⟨0x13dd6,0x9eb10,0x476f⟩]⟩,
    ⟨158,0x3cc7,0x186a0,[⟨0x2ef9,0x4657d0,0x3cd0⟩,⟨0xc156,0x1245bc,0x3cc8⟩,⟨0x10078,0xe270c,0x3cc8⟩,⟨0x11f0c,0xcd140,0x3cc8⟩,⟨0x1309b,0xc2178,0x3ccc⟩,⟨0x13ba8,0xbc994,0x3cc8⟩,⟨0x142fb,0xb8efc,0x3cc8⟩]⟩],
   [⟨158,0x62af,0x18428,[⟨0,0x18c7c,0x124fa⟩,⟨0x1640,0x29f630,0x9dd5⟩,⟨0x7c8c,0xfde80,0x624d⟩,⟨0xbad2,0xb19cc,0x6267⟩,⟨0xdf0d,0x98968,0x6279⟩,⟨0xf643,0x8cfdc,0x627e⟩,⟨0x10608,0x85aac,0x6284⟩,⟨0x11127,0x81650,0x6288⟩]⟩],
   [⟨98,0xa9fe,0x17ea8,[⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0x1542,0x254ec8,0xb0dd⟩,⟨0x592a,0xd9e54,0xa770⟩,⟨0x90ed,0xb40dc,0xa7a0⟩,⟨0xb528,0xa2f6c,0xa7be⟩,⟨0xce3b,0x9450c,0xa7dc⟩,⟨0xe053,0x8bc54,0xa7f1⟩,⟨0xedc5,0x86470,0xa800⟩]⟩,
    ⟨158,0x6266,0x181af,[⟨0,0x18a88,0x124fa⟩,⟨0,0x18a88,0x124fa⟩,⟨0xd2f,0x49b330,0x97d8⟩,⟨0x5bbc,0x152228,0x6184⟩,⟨0x945b,0xda818,0x61b7⟩,⟨0xb972,0xb3718,0x61d6⟩,⟨0xd360,0xa085c,0x61ea⟩,⟨0xe654,0x95894,0x61f9⟩,⟨0xf4a2,0x8e364,0x6203⟩]⟩],
   [⟨158,0x5c5f,0x17f36,[⟨0,0x17318,0x124fa⟩,⟨0,0x17318,0x124fa⟩,⟨0,0x17318,0x124fa⟩,⟨0x808,0x17cdc,0x124eb⟩,⟨0x42cd,0x1f0d38,0x5afe⟩,⟨0x740e,0x127690,0x5b55⟩,⟨0x966d,0xe9c3c,0x5b68⟩,⟨0xaf7f,0xcbdb8,0x5b86⟩,⟨0xc25e,0xba284,0x5ba5⟩,⟨0xd0e6,0xaf2bc,0x5bac⟩]⟩],
   [⟨158,0x8a9f,0x17cbd,[⟨0,0x24fcc,0x124fa⟩,⟨0,0x24fcc,0x124fa⟩,⟨0,0x24fcc,0x124fa⟩,⟨0,0x24fcc,0x124fa⟩,⟨0x473,0x24fcc,0x124de⟩,⟨0x32f3,0x1b2920,0x87af⟩,⟨0x5e9f,0x11bd04,0x87fc⟩,⟨0x7eab,0xe752c,0x882f⟩,⟨0x96f7,0xc795c,0x885a⟩,⟨0xa9d6,0xb5464,0x887a⟩,⟨0xb8c3,0xa9114,0x8893⟩]⟩],
   [⟨158,0xabff,0x17a44,[⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨421,0x3519c,0x124ce⟩,⟨0x26d1,0x189110,0xa759⟩,⟨0x4dd7,0xec34c,0xa7df⟩,⟨0x6b90,0xc65d4,0xa81f⟩,⟨0x82c6,0xb8efc,0xa83c⟩,⟨0x9540,0xb3718,0xa84a⟩,⟨0xa42c,0xafc80,0xa852⟩]⟩],
   [⟨158,0xc2e3,0x177cb,[⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0x1d03,0x14c080,0xd0cf⟩,⟨0x4029,0xdcf28,0xbd2f⟩,⟨0x5bb6,0xb2390,0xbdb1⟩,⟨0x71bd,0xa25a8,0xbdcb⟩,⟨0x839f,0x9ba3c,0xbde4⟩,⟨0x9252,0x9b078,0xbde7⟩]⟩],
   [⟨158,0xa09b,0x17552,[⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0,0x2e054,0x124fa⟩,⟨0x14c2,0x2ee00,0x1238c⟩,⟨0x34a6,0x15e578,0x9ac8⟩,⟨0x4e3a,0x108e48,0x9b48⟩,⟨0x6312,0xe7ef0,0x9b64⟩,⟨0x7445,0xd7744,0x9b89⟩,⟨0x829c,0xcee8c,0x9b9e⟩]⟩],
   [⟨158,0xe0b6,0x172d9,[⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0,0x54d6c,0x124fa⟩,⟨0xd96,0x5b8d8,0x1200d⟩,⟨0x2ab7,0xe9c3c,0xd780⟩,⟨0x4284,0xab824,0xd847⟩,⟨0x5639,0x9450c,0xd8bc⟩,⟨0x66b5,0x89f08,0xd8fd⟩,⟨0x749f,0x89f08,0xd8fd⟩]⟩],
   [⟨158,0xfbcc,0x17060,[⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0,0x5e9ac,0x124fa⟩,⟨0x734,0x5fd34,0x1228d⟩,⟨0x21f7,0x67264,0x116fe⟩,⟨0x382d,0x9932c,0xf12e⟩,⟨0x4acf,0x82014,0xf1d6⟩,⟨0x5a94,0x802c8,0xf1e6⟩,⟨0x6806,0x802c8,0xf1e6⟩]⟩],
   [⟨158,0xb970,0x16de7,[⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨0,0x3b538,0x124fa⟩,⟨362,0x3b72c,0x124c9⟩,⟨0x1a20,0x3e800,0x120a9⟩,⟨0x2ee8,0xfcaf8,0xc470⟩,⟨0x4089,0xf116c,0xb315⟩,⟨0x4f9c,0xd8acc,0xb0df⟩,⟨0x5c93,0xc795c,0xb0ef⟩]⟩],
   [⟨158,0xaeef,0x16b6e,[⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0,0x347d8,0x124fa⟩,⟨0x1301,0x35b60,0x12308⟩,⟨0x267f,0xf9a24,0xd3cf⟩,⟨0x3732,0xf24f4,0xbb51⟩,⟨0x4599,0xe88b4,0xb001⟩,⟨0x5216,0xdfffc,0xaa2c⟩]⟩],
   [⟨158,0xb462,0x168f6,[⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0,0x374c4,0x124fb⟩,⟨0xc74,0x38464,0x1238c⟩,⟨0x1ec8,0x3a3a4,0x120d6⟩,⟨0x2e9f,0x1195f4,0xb9f8⟩,⟨0x3c62,0x10d2a4,0xac56⟩,⟨0x4867,0xf55c8,0xa9e3⟩]⟩],
   [⟨158,0xa85e,0x1667d,[⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0,0x30764,0x124fa⟩,⟨0x65e,0x30b4c,0x1248b⟩,⟨0x17a4,0x318f8,0x1232b⟩,⟨0x26af,0x129da0,0xc193⟩,⟨0x33d8,0x11e414,0xaf2a⟩,⟨0x3f67,0x11344c,0xa55c⟩]⟩],
   [⟨158,0x9ed6,0x16404,[⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨0,0x2bd2c,0x124fa⟩,⟨170,0x2bd2c,0x124f5⟩,⟨0x10fb,0x2c308,0x12432⟩,⟨0x1f49,0x1339e0,0xcf26⟩,⟨0x2bdf,0x12b128,0xb642⟩,⟨0x36fe,0x120b24,0xa8f4⟩]⟩],
   [⟨158,0x73e7,0x1618b,[⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0,0x1d0d8,0x124fa⟩,⟨0xab9,0x1e078,0x124dc⟩,⟨0x1857,0x187d88,0xca87⟩,⟨0x2464,0x17a6b0,0xaaa2⟩,⟨0x2f17,0x169540,0x9a47⟩]⟩],
   [⟨158,0x9ec1,0x15f12,[⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0x4cf,0x2b944,0x124c8⟩,⟨0x11ca,0x2bd2c,0x12439⟩,⟨0x1d55,0x18a498,0xbc76⟩,⟨0x27a0,0x179328,0xa843⟩]⟩],
   [⟨158,0x90f8,0x15c99,[⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0xb94,0x26f0c,0x124a8⟩,⟨0x16a5,0x1aee88,0xc97b⟩,⟨0x208d,0x1a17b0,0xad2b⟩]⟩],
   [⟨158,0xa7b4,0x15a20,[⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0,0x2eff4,0x124fa⟩,⟨0x5a9,0x2f3dc,0x124ab⟩,⟨0x1046,0x2ff94,0x123f7⟩,⟨0x19d0,0x22b6b8,0xa720⟩]⟩],
   [⟨158,0x9597,0x157a7,[⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0,0x276dc,0x124fa⟩,⟨0xa30,0x280a0,0x124b3⟩,⟨0x1360,0x2ba3e0,0xa8ef⟩]⟩]]

lemma rail6 : Estimate 69 158 6 19 0x122a0 :=
  estimate railData6 (by decide +kernel)

def railData7 : List (List Strip) :=
  [[⟨99,0x46cf,0x186a0,[⟨0x6696,0x1bc560,0x46d0⟩,⟨0xc085,0xf869c,0x46d0⟩,⟨0xfed6,0xc17b4,0x46d0⟩,⟨0x11c99,0xafc80,0x46d0⟩,⟨0x12d56,0xa73c8,0x46d2⟩,⟨0x13791,0xa25a8,0x46d6⟩,⟨0x13e14,0x9f4d4,0x46da⟩,⟨0x14244,0x9e14c,0x46d0⟩]⟩,
    ⟨158,0x398f,0x186a0,[⟨0x4047,0x372918,0x3994⟩,⟨0xc15c,0x1360f0,0x3990⟩,⟨0x10082,0xefde4,0x3990⟩,⟨0x11f1c,0xd8acc,0x3990⟩,⟨0x130b0,0xcdb04,0x3990⟩,⟨0x13bc1,0xc6f98,0x3992⟩,⟨0x1431a,0xc3500,0x3990⟩,⟨0x14820,0xc042c,0x3994⟩]⟩],
   [⟨158,0x61ea,0x18428,[⟨0,0x18894,0x124fa⟩,⟨0x1ee7,0x237a08,0x9153⟩,⟨0x7ca0,0xfe844,0x61a0⟩,⟨0xbaf1,0xb2390,0x61a3⟩,⟨0xdf36,0x9932c,0x61b1⟩,⟨0xf677,0x8cfdc,0x61ba⟩,⟨0x10646,0x85aac,0x61cb⟩,⟨0x11170,0x81650,0x61c4⟩,⟨0x1197f,0x7e57c,0x61c9⟩]⟩],
   [⟨99,0x99f9,0x17ebc,[⟨0,0x2b944,0x124fa⟩,⟨0,0x2b944,0x124fa⟩,⟨0x1e40,0x1b8ac8,0xaed6⟩,⟨0x5949,0xfb770,0x97a7⟩,⟨0x9116,0xc795c,0x97d9⟩,⟨0xb55c,0xa73c8,0x9809⟩,⟨0xce79,0x975e0,0x9829⟩,⟨0xe09c,0x8e364,0x983e⟩,⟨0xee18,0x88b80,0x984c⟩,⟨0xf853,0x84724,0x9858⟩]⟩,
    ⟨158,0x62b6,0x181af,[⟨0,0x18c7c,0x124fa⟩,⟨0,0x18c7c,0x124fa⟩,⟨0x12f4,0x42e8e8,0x81b0⟩,⟨0x5bcc,0x150ea0,0x61d4⟩,⟨0x9470,0xd9e54,0x6206⟩,⟨0xb98c,0xb2d54,0x6225⟩,⟨0xd37e,0x9fe98,0x623a⟩,⟨0xe678,0x94ed0,0x6248⟩,⟨0xf4ca,0x8d9a0,0x6253⟩,⟨0xffdc,0x88b80,0x625b⟩]⟩],
   [⟨158,0x64b1,0x17f36,[⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0xc5c,0x19834,0x124ee⟩,⟨0x42f6,0x1c2708,0x6331⟩,⟨0x7441,0x10dc68,0x6377⟩,⟨0x96ab,0xd63bc,0x63a4⟩,⟨0xafc8,0xbac48,0x63c5⟩,⟨0xc2b1,0xab824,0x63db⟩,⟨0xd143,0xa1220,0x63ed⟩,⟨0xdcad,0x99cf0,0x63fa⟩]⟩],
   [⟨158,0x9f0b,0x17cbd,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0x7e9,0x2e824,0x1246e⟩,⟨0x3327,0x162010,0x9bb8⟩,⟨0x5edd,0xe9c3c,0x9c19⟩,⟨0x7ef4,0xcdb04,0x9c38⟩,⟨0x974a,0xbf0a4,0x9c50⟩,⟨0xaa33,0xae8f8,0x9c6f⟩,⟨0xb92a,0xa3930,0x9c87⟩,⟨0xc52c,0x9c400,0x9c99⟩]⟩],
   [⟨158,0xc223,0x17a44,[⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0,0x449a8,0x124fa⟩,⟨0x488,0x45948,0x123ff⟩,⟨0x2710,0x13e9a8,0xbcf9⟩,⟨0x4e20,0xc2178,0xbda6⟩,⟨0x6be3,0xa567c,0xbddf⟩,⟨0x8323,0x9b078,0xbdff⟩,⟨0x95a7,0x9a6b4,0xbe01⟩,⟨0xa49e,0x9a6b4,0xbe01⟩,⟨0xb0da,0x9a6b4,0xbe01⟩]⟩],
   [⟨158,0xa058,0x177cb,[⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨0,0x2e248,0x124fa⟩,⟨452,0x2e248,0x124dd⟩,⟨0x1d4c,0x36cf4,0x1208f⟩,⟨0x407b,0x123234,0x9e10⟩,⟨0x5c13,0xef420,0x9bd3⟩,⟨0x7224,0xd7744,0x9c02⟩,⟨0x8411,0xcc77c,0x9c2a⟩,⟨0x92ce,0xc4888,0x9c2a⟩,⟨0x9f0a,0xb8538,0x9c4a⟩]⟩],
   [⟨158,0xc2c5,0x17552,[⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0,0x43df0,0x124fa⟩,⟨0x1514,0x48e04,0x11fc1⟩,⟨0x3503,0xf869c,0xbe81⟩,⟨0x4ea1,0xc3ec4,0xbc91⟩,⟨0x6384,0xad570,0xbcb2⟩,⟨0x74c2,0xa25a8,0xbcf7⟩,⟨0x8323,0x9cdc4,0xbd20⟩,⟨0x8f3a,0x9c400,0xbcf8⟩]⟩],
   [⟨158,0x1008f,0x172d9,[⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0,0x606f8,0x124fa⟩,⟨0xdf3,0x62e08,0x12003⟩,⟨0x2b1e,0x6ca48,0x11153⟩,⟨0x42f6,0x829d8,0xf76d⟩,⟨0x56b5,0x7dbb8,0xf793⟩,⟨0x673c,0x7dbb8,0xf793⟩,⟨0x7530,0x7dbb8,0xf793⟩,⟨0x810b,0x7dbb8,0xf793⟩]⟩],
   [⟨158,0xbd75,0x17060,[⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0,0x3e9f4,0x124fa⟩,⟨0x79c,0x3f994,0x123b6⟩,⟨0x2269,0x44d90,0x11d6a⟩,⟨0x38a9,0xcee8c,0xcab5⟩,⟨0x4b55,0xc6f98,0xbc6e⟩,⟨0x5b25,0xbfa68,0xb628⟩,⟨0x68a1,0xb40dc,0xb608⟩,⟨0x7433,0xacbac,0xb62e⟩]⟩],
   [⟨158,0xdefd,0x16de7,[⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨0,0x539e4,0x124fd⟩,⟨476,0x543a8,0x1246f⟩,⟨0x1a9d,0x57e40,0x11c37⟩,⟨0x2f6e,0x5c29c,0x11349⟩,⟨0x411a,0x61a80,0x10909⟩,⟨0x5037,0x90a74,0xde03⟩,⟨0x5d39,0x8d9a0,0xd90f⟩,⟨0x687a,0x8cfdc,0xd582⟩]⟩],
   [⟨158,0xb55c,0x16b6e,[⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0x1388,0x39fbc,0x12272⟩,⟨0x2710,0x3cab4,0x11ed8⟩,⟨0x37cd,0xe1d48,0xc22f⟩,⟨0x463f,0xd9e54,0xb692⟩,⟨0x52c6,0xd2924,0xb094⟩,⟨0x5db0,0xcc77c,0xad55⟩]⟩],
   [⟨158,0xaeda,0x168f6,[⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0xd05,0x34db4,0x123c2⟩,⟨0x1f63,0x36330,0x1219b⟩,⟨0x2f44,0xe30d0,0xccf5⟩,⟨0x3d12,0xdd8ec,0xbcd6⟩,⟨0x4921,0xd6d80,0xb449⟩,⟨0x53b4,0xd0bd8,0xaf66⟩]⟩],
   [⟨158,0xa176,0x1667d,[⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0,0x2d2a8,0x124fa⟩,⟨0x6f9,0x2d690,0x1249d⟩,⟨0x184a,0x2e248,0x1238a⟩,⟨0x275f,0xf387c,0xd310⟩,⟨0x3492,0xef420,0xbe2f⟩,⟨0x402c,0xe7ef0,0xb313⟩,⟨0x4a67,0xe1384,0xac70⟩]⟩],
   [⟨158,0x7c6f,0x16404,[⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨336,0x1f7e8,0x124f8⟩,⟨0x11ab,0x1f9dc,0x124e2⟩,⟨0x2003,0x12b128,0xcd22⟩,⟨0x2ca4,0x123234,0xb38c⟩,⟨0x37cd,0x118c30,0xa596⟩,⟨0x41b2,0x10eff0,0x9d30⟩]⟩],
   [⟨158,0xa0f2,0x1618b,[⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0xb74,0x2cec0,0x1246d⟩,⟨0x191c,0x2d690,0x123a5⟩,⟨0x2533,0x116ee4,0xca69⟩,⟨0x2ff0,0x110d3c,0xb87a⟩,⟨0x3980,0x108e48,0xae1a⟩]⟩],
   [⟨158,0x8ea0,0x15f12,[⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0x594,0x255a8,0x124e1⟩,⟨0x1299,0x25b84,0x12495⟩,⟨0x1e2f,0x13c298,0xce46⟩,⟨0x2884,0x1360f0,0xb75e⟩,⟨0x31c2,0x12c4b0,0xaa5b⟩]⟩],
   [⟨158,0x9fbb,0x15c99,[⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0xc6d,0x2bf20,0x12477⟩,⟨0x1788,0x2c308,0x123f3⟩,⟨0x217b,0x165aa8,0xbade⟩,⟨0x2a69,0x159758,0xab5c⟩]⟩],
   [⟨158,0x913c,0x15a20,[⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0,0x25f6c,0x124fa⟩,⟨0x68d,0x26160,0x124db⟩,⟨0x1134,0x26930,0x12493⟩,⟨0x1ac9,0x195460,0xc0a5⟩,⟨0x2369,0x187d88,0xac49⟩]⟩],
   [⟨158,0x7c22,0x157a7,[⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨0,0x1f400,0x124fa⟩,⟨238,0x1f400,0x124f9⟩,⟨0xb29,0x1f400,0x124f3⟩,⟨0x1463,0x1d5f88,0xc957⟩,⟨0x1cba,0x1c9c38,0xad56⟩]⟩],
   [⟨158,0x9ded,0x1552e,[⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0x55d,0x2a9a4,0x124ce⟩,⟨0xe42,0x2ad8c,0x1247c⟩,⟨0x1652,0x231860,0xb1d2⟩]⟩],
   [⟨158,0x8657,0x152b5,[⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0,0x222e0,0x124fa⟩,⟨0x85e,0x222e0,0x124ed⟩,⟨0x1029,0x2eff40,0xb153⟩]⟩],
   [⟨158,0x650e,0x1503c,[⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨689,0x1a1f8,0x124f3⟩,⟨0xa3b,0x3cf578,0xc18b⟩]⟩]]

lemma rail7 : Estimate 70 158 7 26 0x122a0 :=
  estimate railData7 (by decide +kernel)

def railData8 : List (List Strip) :=
  [[⟨158,0x40b3,0x186a0,[⟨0x540e,0x253b40,0x40b9⟩,⟨0xc117,0x111700,0x40b4⟩,⟨0xfffa,0xd3cac,0x40bb⟩,⟨0x11e4f,0xc042c,0x40b4⟩,⟨0x12f9f,0xb67ec,0x40b6⟩,⟨0x13a6c,0xb1008,0x40b7⟩,⟨0x14181,0xadf34,0x40b4⟩,⟨0x14642,0xab824,0x40b6⟩,⟨0x14977,0xaa49c,0x40b4⟩]⟩],
   [⟨158,0x5b5a,0x18428,[⟨0,0x16f30,0x124fa⟩,⟨0x28cb,0x31d1e8,0x5ada⟩,⟨0x7dc4,0x112a88,0x5b02⟩,⟨0xbca7,0xbfa68,0x5b18⟩,⟨0xe17f,0xa42f4,0x5b25⟩,⟨0xf951,0x96c1c,0x5b2e⟩,⟨0x109b3,0x8ed28,0x5b33⟩,⟨0x1156e,0x89f08,0x5b37⟩,⟨0x11e10,0x86470,0x5b3e⟩,⟨0x12486,0x83d60,0x5b41⟩]⟩],
   [⟨158,0x639c,0x181af,[⟨0,0x18e70,0x124fa⟩,⟨0,0x18e70,0x124fa⟩,⟨0x198c,0x27e6d8,0x96a6⟩,⟨0x5aff,0x152228,0x62c5⟩,⟨0x935f,0xda818,0x62e9⟩,⟨0xb837,0xb40dc,0x6307⟩,⟨0xd1e5,0xa085c,0x6326⟩,⟨0xe49a,0x95894,0x632b⟩,⟨0xf2a9,0x8e364,0x6335⟩,⟨0xfd76,0x89544,0x633d⟩,⟨0x105e5,0x85aac,0x6343⟩]⟩],
   [⟨158,0xab93,0x17f36,[⟨0,0x3519c,0x124fa⟩,⟨0,0x3519c,0x124fa⟩,⟨0,0x3519c,0x124fa⟩,⟨0x114e,0x2834f8,0xbbd7⟩,⟨0x453f,0xfa3e8,0xa915⟩,⟨0x771c,0xbb60c,0xa94d⟩,⟨0x9a18,0xafc80,0xa967⟩,⟨0xb3c6,0xa3930,0xa972⟩,⟨0xc742,0x975e0,0xa989⟩,⟨0xd666,0x900b0,0xa999⟩,⟨0xe262,0x8a8cc,0xa9a6⟩,⟨0xec00,0x86e34,0xa9af⟩]⟩],
   [⟨158,0xde92,0x17cbd,[⟨0,0x539e4,0x124fa⟩,⟨0,0x539e4,0x124fa⟩,⟨0,0x539e4,0x124fa⟩,⟨0,0x539e4,0x124fa⟩,⟨0xbdd,0x2a57d8,0xd96e⟩,⟨0x3601,0xbfa68,0xda3a⟩,⟨0x624a,0x881bc,0xdac0⟩,⟨0x82f2,0x86e34,0xdac4⟩,⟨0x9bda,0x86e34,0xdac4⟩,⟨0xaf56,0x86e34,0xdac4⟩,⟨0xbedf,0x86e34,0xdac4⟩,⟨0xcb73,0x86e34,0xdac4⟩,⟨0xd5c0,0x86470,0xdac6⟩]⟩],
   [⟨158,0x9322,0x17a44,[⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0x7d4,0x28e4c,0x124a5⟩,⟨0x2a7c,0x1d1168,0x8f2a⟩,⟨0x521e,0x11edd8,0x8f90⟩,⟨0x7073,0xf24f4,0x8fc3⟩,⟨0x8846,0xd59f8,0x8fef⟩,⟨0x9b5c,0xc042c,0x9018⟩,⟨0xaae6,0xb19cc,0x903a⟩,⟨0xb7b3,0xa7d8c,0x9054⟩,⟨0xc25c,0xa085c,0x9069⟩]⟩],
   [⟨158,0xafc7,0x177cb,[⟨0,0x36b00,0x124fa⟩,⟨0,0x36b00,0x124fa⟩,⟨0,0x36b00,0x124fa⟩,⟨0,0x36b00,0x124fa⟩,⟨0,0x36b00,0x124fa⟩,⟨0,0x36b00,0x124fa⟩,⟨0x497,0x372d0,0x12472⟩,⟨0x214a,0x1b3ca8,0xa9f8⟩,⟨0x450c,0xf869c,0xaaa8⟩,⟨0x6136,0xcb3f4,0xaaf3⟩,⟨0x77d9,0xba284,0xab1e⟩,⟨0x8a58,0xb2390,0xab35⟩,⟨0x99a7,0xafc80,0xab3c⟩,⟨0xa675,0xacbac,0xab46⟩,⟨0xb142,0xa4cb8,0xab60⟩]⟩],
   [⟨158,0xd02c,0x17552,[⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨474,0x4ebc4,0x12478⟩,⟨0x19a5,0x192d50,0xc92e⟩,⟨0x3a26,0xd5034,0xc904⟩,⟨0x5456,0xa9114,0xc98d⟩,⟨0x69cb,0x97fa4,0xc9d7⟩,⟨0x7b9b,0x927c0,0xc9f2⟩,⟨0x8a8e,0x927c0,0xc9f2⟩,⟨0x9738,0x927c0,0xc9f2⟩,⟨0xa205,0x927c0,0xc9f2⟩]⟩],
   [⟨158,0xa540,0x172d9,[⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0,0x30188,0x124fb⟩,⟨0x1316,0x31510,0x12369⟩,⟨0x30d4,0x166e30,0x9e53⟩,⟨0x493e,0x10bf1c,0x9ec6⟩,⟨0x5d8f,0xe752c,0x9f12⟩,⟨0x6ea7,0xd5034,0x9f56⟩,⟨0x7d2d,0xcb3f4,0x9f76⟩,⟨0x899b,0xc65d4,0x9f6f⟩,⟨0x944f,0xc17b4,0x9f8b⟩]⟩],
   [⟨158,0xc254,0x17060,[⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0,0x4248c,0x124fa⟩,⟨0xd51,0x44f84,0x12232⟩,⟨0x28b0,0x1410b8,0xb916⟩,⟨0x3f82,0xe6b68,0xb9be⟩,⟨0x52c1,0xc3500,0xba30⟩,⟨0x6322,0xb2390,0xba77⟩,⟨0x7131,0xa8750,0xbaa7⟩,⟨0x7d55,0xa2f6c,0xbac4⟩,⟨0x87e1,0x9fe98,0xbad5⟩]⟩],
   [⟨158,0x10853,0x16de7,[⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0,0x637cc,0x124fa⟩,⟨0x823,0x64b54,0x12217⟩,⟨0x2176,0xbc994,0xfafe⟩,⟨0x36da,0x8b290,0xfc2c⟩,⟨0x4918,0x7d1f4,0xfcae⟩,⟨0x58c7,0x7d1f4,0xfcae⟩,⟨0x665b,0x7d1f4,0xfcae⟩,⟨0x722d,0x7d1f4,0xfcae⟩,⟨0x7c85,0x7d1f4,0xfcae⟩]⟩],
   [⟨158,0xc28e,0x16b6e,[⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨0,0x414ec,0x124fa⟩,⟨874,0x41cbc,0x12462⟩,⟨0x1af3,0x46ec4,0x11ed3⟩,⟨0x2f0d,0x100f54,0xc3b0⟩,⟨0x405d,0xe88b4,0xb816⟩,⟨0x4f60,0xcb3f4,0xb8a9⟩,⟨0x5c7a,0xbb60c,0xb8c9⟩,⟨0x67f6,0xb1008,0xb91f⟩,⟨0x7214,0xaae60,0xb925⟩]⟩],
   [⟨158,0xe097,0x168f6,[⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0x1502,0x5747c,0x11e47⟩,⟨0x27f3,0x5af14,0x116bd⟩,⟨0x3866,0xacbac,0xe1aa⟩,⟨0x46c6,0xaae60,0xd4e8⟩,⟨0x5367,0x9cdc4,0xd4a6⟩,⟨0x5e8c,0x93b48,0xd4df⟩,⟨0x686b,0x8ed28,0xd4f3⟩]⟩],
   [⟨158,0xbdf9,0x1667d,[⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0,0x3d090,0x124fa⟩,⟨0xf89,0x3eddc,0x12287⟩,⟨0x216c,0x41eb0,0x11eab⟩,⟨0x3113,0xf4240,0xc4ff⟩,⟨0x3ed8,0xeb988,0xb79a⟩,⟨0x4b04,0xdf638,0xb229⟩,⟨0x55d1,0xce4c8,0xb27e⟩,⟨0x5f6f,0xc2b3c,0xb2e7⟩]⟩],
   [⟨158,0xb635,0x16404,[⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0,0x37aa0,0x124fa⟩,⟨0xa71,0x3884c,0x123cd⟩,⟨0x1b5f,0x3a1b0,0x12175⟩,⟨0x2a49,0xf1b30,0xd048⟩,⟨0x377c,0xeb988,0xbea8⟩,⟨0x4337,0xe4458,0xb516⟩,⟨0x4dae,0xdd8ec,0xaf83⟩,⟨0x570a,0xd8108,0xac0a⟩]⟩],
   [⟨158,0xa578,0x1618b,[⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0,0x2ea18,0x124fa⟩,⟨0x5ac,0x2ec0c,0x124ae⟩,⟨0x15ba,0x2f5d0,0x123a4⟩,⟨0x23f4,0x10a1d0,0xd23b⟩,⟨0x309d,0x1049ec,0xbc5a⟩,⟨0x3bec,0xfcaf8,0xb057⟩,⟨0x460e,0xf4c04,0xa94b⟩,⟨0x4f29,0xed6d4,0xa506⟩]⟩],
   [⟨158,0x80b3,0x15f12,[⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨0,0x20b70,0x124fa⟩,⟨299,0x20b70,0x124f8⟩,⟨0x106c,0x20b70,0x124e2⟩,⟨0x1e03,0x13e9a8,0xccf2⟩,⟨0x2a2b,0x1360f0,0xb2a6⟩,⟨0x3512,0x12b128,0xa41a⟩,⟨0x3ee2,0x120160,0x9b70⟩,⟨0x47bb,0x116520,0x95ea⟩]⟩],
   [⟨158,0xac98,0x15c99,[⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0xb6a,0x320c8,0x1242b⟩,⟨0x186a,0x32a8c,0x12319⟩,⟨0x2417,0x110d3c,0xd024⟩,⟨0x2e9b,0x10c8e0,0xbd85⟩,⟨0x381b,0x1053b0,0xb2c6⟩,⟨0x40b4,0xfde80,0xac10⟩]⟩],
   [⟨158,0x9833,0x15a20,[⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0x6a8,0x28a64,0x124cc⟩,⟨0x131b,0x28e4c,0x1246b⟩,⟨0x1e55,0x13af10,0xcef8⟩,⟨0x287b,0x134d68,0xb8cf⟩,⟨0x31ae,0x12c4b0,0xabb1⟩,⟨0x3a08,0x123bf8,0xa35d⟩]⟩],
   [⟨158,0xa9c1,0x157a7,[⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨0,0x2fbac,0x124fa⟩,⟨543,0x2fda0,0x124db⟩,⟨0xe0e,0x3037c,0x12424⟩,⟨0x18db,0x30f34,0x12351⟩,⟨0x22a8,0x147260,0xc186⟩,⟨0x2b91,0x13d620,0xb261⟩,⟨0x33ae,0x134d68,0xa891⟩]⟩],
   [⟨158,0xa330,0x1552e,[⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0,0x2cad8,0x124fa⟩,⟨0x93b,0x2cccc,0x1249e⟩,⟨0x13a2,0x2d0b4,0x1241f⟩,⟨0x1d19,0x14fb18,0xcd22⟩,⟨0x25bb,0x149970,0xb94f⟩,⟨0x2d9d,0x1410b8,0xad1e⟩]⟩],
   [⟨158,0x8c2f,0x152b5,[⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0,0x2402c,0x124fa⟩,⟨0x49c,0x24220,0x124ec⟩,⟨0xea1,0x247fc,0x124c2⟩,⟨0x17c7,0x1919c8,0xcbb8⟩,⟨0x2024,0x189110,0xb391⟩,⟨0x27cd,0x17cdc0,0xa523⟩]⟩],
   [⟨158,0xa125,0x1503c,[⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨0,0x2b750,0x124fa⟩,⟨42,0x2b750,0x124fa⟩,⟨0x9d4,0x2bb38,0x124a1⟩,⟨0x12ac,0x2bf20,0x12446⟩,⟨0x1ac8,0x1c3a90,0xb742⟩,⟨0x2238,0x1b3ca8,0xa67d⟩]⟩],
   [⟨158,0x99d5,0x14dc4,[⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0,0x28870,0x124fa⟩,⟨0x534,0x28a64,0x124dc⟩,⟨0xdc2,0x29a04,0x12487⟩,⟨0x159f,0x1d7310,0xc562⟩,⟨0x1cda,0x1cc348,0xaea7⟩]⟩],
   [⟨158,0x8245,0x14b4b,[⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨0,0x20d64,0x124fa⟩,⟨189,0x20d64,0x124f9⟩,⟨0x905,0x20f58,0x124f0⟩,⟨0x10a5,0x23c828,0xc8f1⟩,⟨0x17ac,0x22ddc8,0xabb3⟩]⟩],
   [⟨158,0x9fc3,0x148d2,[⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0x470,0x2a9a4,0x124db⟩,⟨0xbd6,0x2b174,0x12498⟩,⟨0x12ab,0x2e9d98,0xa66e⟩]⟩]]

lemma rail8 : Estimate 88 158 8 34 0x122a0 :=
  estimate railData8 (by decide +kernel)

def railData9 : List (List Strip) :=
  [[⟨158,0x364a,0x186a0,[⟨0x6a4f,0x243d58,0x3650⟩,⟨0xc181,0x149970,0x364e⟩,⟨0x100cc,0xfe844,0x364b⟩,⟨0x11f8b,0xe61a4,0x364b⟩,⟨0x13144,0xd9e54,0x364b⟩,⟨0x13c7a,0xd32e8,0x364b⟩,⟨0x143f8,0xcee8c,0x364b⟩,⟨0x14923,0xcbdb8,0x364b⟩,⟨0x14cc1,0xca06c,0x364b⟩,⟨0x14f49,0xc8ce4,0x364b⟩]⟩],
   [⟨158,0x4a89,0x18428,[⟨0,0x12ad4,0x124fa⟩,⟨0x33eb,0x329538,0x4a24⟩,⟨0x7e97,0x15aae0,0x4a3e⟩,⟨0xbde3,0xef420,0x4a52⟩,⟨0xe324,0xcbdb8,0x4a5d⟩,⟨0xfb5f,0xba284,0x4a6d⟩,⟨0x10c2a,0xb0644,0x4a69⟩,⟨0x1184f,0xa9ad8,0x4a6c⟩,⟨0x1215a,0xa567c,0x4a6f⟩,⟨0x12839,0xa1be4,0x4a74⟩,⟨0x12d84,0x9f4d4,0x4a76⟩]⟩],
   [⟨158,0x5eee,0x181af,[⟨0,0x17cdc,0x124fa⟩,⟨0,0x17cdc,0x124fa⟩,⟨0x20f6,0x3ad298,0x5ddc⟩,⟨0x5c3b,0x15f900,0x5e14⟩,⟨0x9504,0xe30d0,0x5e45⟩,⟨0xba45,0xba284,0x5e67⟩,⟨0xd45d,0xa6a04,0x5e76⟩,⟨0xe77b,0x9b078,0x5e84⟩,⟨0xf5f2,0x93184,0x5e8f⟩,⟨0x10129,0x8d9a0,0x5e97⟩,⟨0x10a01,0x89f08,0x5e9d⟩,⟨0x11113,0x86e34,0x5ea2⟩]⟩],
   [⟨158,0x6358,0x17f36,[⟨0,0x18e70,0x124fa⟩,⟨0,0x18e70,0x124fa⟩,⟨0,0x18e70,0x124fa⟩,⟨0x16de,0x2d9fb0,0x93d8⟩,⟨0x46e4,0x1ac778,0x61e5⟩,⟨0x792a,0x1049ec,0x622b⟩,⟨0x9c8f,0xcf850,0x6259⟩,⟨0xb6a7,0xb5464,0x627a⟩,⟨0xca8b,0xa6040,0x6292⟩,⟨0xda19,0x9ba3c,0x62a4⟩,⟨0xe67e,0x94ed0,0x62b2⟩,⟨0xf086,0x8f6ec,0x62be⟩,⟨0xf8bb,0x8bc54,0x62c7⟩]⟩],
   [⟨158,0xa4bf,0x17cbd,[⟨0,0x30f34,0x124fa⟩,⟨0,0x30f34,0x124fa⟩,⟨0,0x30f34,0x124fa⟩,⟨0,0x30f34,0x124fa⟩,⟨0x1051,0x310e98,0xad9c⟩,⟨0x380f,0x138800,0xa15f⟩,⟨0x64c1,0xd7744,0xa1ba⟩,⟨0x85d3,0xc0df0,0xa1dc⟩,⟨0x9f24,0xb5e28,0xa1ef⟩,⟨0xb309,0xa6040,0xa210⟩,⟨0xc2fb,0x9ba3c,0xa22a⟩,⟨0xcff8,0x94ed0,0xa23c⟩,⟨0xdaae,0x8f6ec,0xa24c⟩,⟨0xe39b,0x8b290,0xa25a⟩]⟩],
   [⟨158,0xcfd7,0x17a44,[⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0xb89,0x337f98,0xc9c8⟩,⟨0x2cf3,0xfc134,0xca7f⟩,⟨0x54ff,0xa567c,0xcb24⟩,⟨0x73bd,0x90a74,0xcb68⟩,⟨0x8bf9,0x900b0,0xcb6b⟩,⟨0x9f78,0x900b0,0xcb6b⟩,⟨0xaf6b,0x900b0,0xcb6b⟩,⟨0xbca2,0x900b0,0xcb6b⟩,⟨0xc7b4,0x900b0,0xcb6b⟩,⟨0xd10e,0x8bc54,0xcb7c⟩]⟩],
   [⟨158,0x891d,0x177cb,[⟨0,0x24414,0x124fa⟩,⟨0,0x24414,0x124fa⟩,⟨0,0x24414,0x124fa⟩,⟨0,0x24414,0x124fa⟩,⟨0,0x24414,0x124fa⟩,⟨0,0x24414,0x124fa⟩,⟨0x7c5,0x24608,0x124cf⟩,⟨0x242b,0x253b40,0x848d⟩,⟨0x4856,0x15aae0,0x8504⟩,⟨0x64e9,0x11b340,0x853c⟩,⟨0x7bf6,0xed6d4,0x857d⟩,⟨0x8ede,0xd1f60,0x85b2⟩,⟨0x9e96,0xc0df0,0x85da⟩,⟨0xabcd,0xb4aa0,0x85fb⟩,⟨0xb703,0xab824,0x8617⟩,⟨0xc099,0xa4cb8,0x862e⟩]⟩],
   [⟨158,0xa2b9,0x17552,[⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0x4a2,0x2f5d0,0x124a8⟩,⟨0x1cef,0x232be8,0x9c57⟩,⟨0x3dd9,0x1312d0,0x9cf6⟩,⟨0x5873,0xf1b30,0x9d59⟩,⟨0x6e50,0xd8acc,0x9d8c⟩,⟨0x8089,0xcc77c,0x9dab⟩,⟨0x8fe6,0xc6f98,0x9dba⟩,⟨0x9cf9,0xb98c0,0x9de2⟩,⟨0xa82f,0xafc80,0x9e04⟩,⟨0xb1dd,0xa8750,0x9e1f⟩]⟩],
   [⟨158,0xba36,0x172d9,[⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨0,0x3cca8,0x124fa⟩,⟨492,0x3d284,0x124b0⟩,⟨0x16c9,0x231860,0xb1b0⟩,⟨0x34f0,0x116ee4,0xb29a⟩,⟨0x4dc3,0xd6d80,0xb323⟩,⟨0x627d,0xbd358,0xb374⟩,⟨0x73ff,0xb0644,0xb3a6⟩,⟨0x82ee,0xa9ad8,0xb3c2⟩,⟨0x8fc5,0xa6a04,0xb3d0⟩,⟨0x9ae3,0xa6040,0xb3d3⟩,⟨0xa491,0xa6040,0xb3d3⟩]⟩],
   [⟨158,0xdb5c,0x17060,[⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0,0x5265c,0x124fa⟩,⟨0x116d,0x213018,0xd001⟩,⟨0x2d36,0xed6d4,0xd147⟩,⟨0x4471,0xb2390,0xd212⟩,⟨0x5818,0x9a6b4,0xd290⟩,⟨0x68e3,0x8ed28,0xd2dc⟩,⟨0x775b,0x8e364,0xd2e0⟩,⟨0x83e9,0x8e364,0xd2e0⟩,⟨0x8ede,0x8e364,0xd2e0⟩,⟨0x987b,0x8e364,0xd2e0⟩]⟩],
   [⟨158,0xa94c,0x16de7,[⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0,0x31ce0,0x124fa⟩,⟨0xca8,0x4a768,0x120cf⟩,⟨0x2665,0x1ac778,0xa015⟩,⟨0x3c32,0x12d838,0xa0b6⟩,⟨0x4ed9,0xfb770,0xa121⟩,⟨0x5ef1,0xe1d48,0xa16b⟩,⟨0x6cee,0xd3cac,0xa19a⟩,⟨0x792a,0xcaa30,0xa1cc⟩,⟨0x83eb,0xc5c10,0xa1d1⟩,⟨0x8d6b,0xc2b3c,0xa1de⟩]⟩],
   [⟨158,0xbe86,0x16b6e,[⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0,0x3e60c,0x124fa⟩,⟨0x858,0x3fd7c,0x12397⟩,⟨0x204b,0x19b608,0xb2fd⟩,⟨0x34ce,0x115b5c,0xb3d0⟩,⟨0x4687,0xe30d0,0xb461⟩,⟨0x55f4,0xc96a8,0xb4c6⟩,⟨0x6376,0xbac48,0xb50c⟩,⟨0x6f5c,0xb2390,0xb53a⟩,⟨0x79e3,0xacbac,0xb559⟩,⟨0x833d,0xa9114,0xb570⟩]⟩],
   [⟨158,0xee5f,0x168f6,[⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0,0x59b8c,0x124fa⟩,⟨0x464,0x5b8d8,0x1238a⟩,⟨0x1ac3,0x13c298,0xdebc⟩,⟨0x2e1d,0xcdb04,0xe00b⟩,⟨0x3efa,0xa6040,0xe0f0⟩,⟨0x4dc3,0x927c0,0xe18d⟩,⟨0x5acd,0x881bc,0xe1f2⟩,⟨0x665b,0x881bc,0xe1f2⟩,⟨0x70a3,0x881bc,0xe1f2⟩,⟨0x79d2,0x881bc,0xe1f2⟩]⟩],
   [⟨158,0xcfa2,0x1667d,[⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨0,0x4b12c,0x124fa⟩,⟨185,0x4b12c,0x124ce⟩,⟨0x15b3,0x606f8,0x11b14⟩,⟨0x27ff,0x12ebc0,0xc15f⟩,⟨0x380f,0xea600,0xc22b⟩,⟨0x463e,0xc96a8,0xc2c0⟩,⟨0x52d3,0xb67ec,0xc32f⟩,⟨0x5e0a,0xaae60,0xc37e⟩,⟨0x6811,0xa3930,0xc3b6⟩,⟨0x7111,0x9eb10,0xc3de⟩]⟩],
   [⟨158,0x1130c,0x16404,[⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0x1105,0x6acfc,0x11e58⟩,⟨0x225c,0x704e0,0x115a7⟩,⟨0x31af,0x8a8cc,0x10177⟩,⟨0x3f4b,0x7dbb8,0x101eb⟩,⟨0x4b70,0x7dbb8,0x101eb⟩,⟨0x564f,0x7dbb8,0x101eb⟩,⟨0x6015,0x7dbb8,0x101eb⟩,⟨0x68e3,0x7dbb8,0x101eb⟩]⟩],
   [⟨158,0xff2c,0x1618b,[⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0,0x5fd34,0x124fa⟩,⟨0xca8,0x62444,0x12082⟩,⟨0x1d20,0x65edc,0x1199a⟩,⟨0x2bc3,0x6a338,0x111f8⟩,⟨0x38d6,0x9fe98,0xed1b⟩,⟨0x448e,0x8e364,0xedf2⟩,⟨0x4f19,0x850e8,0xee53⟩,⟨0x589d,0x850e8,0xee53⟩,⟨0x6138,0x850e8,0xee53⟩]⟩],
   [⟨158,0xc076,0x15f12,[⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0,0x3d478,0x124fa⟩,⟨0x890,0x3e418,0x123bc⟩,⟨0x183b,0x40934,0x120e4⟩,⟨0x263c,0x103664,0xd253⟩,⟨0x32cd,0xfde80,0xbf14⟩,⟨0x3e1d,0xf55c8,0xb4f5⟩,⟨0x4856,0xe6b68,0xb1b1⟩,⟨0x5198,0xd63bc,0xb217⟩,⟨0x5a01,0xcb3f4,0xb235⟩]⟩],
   [⟨158,0xe096,0x15c99,[⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0,0x543a8,0x124fa⟩,⟨0x4b3,0x54d6c,0x12398⟩,⟨0x13a2,0x5747c,0x11eb7⟩,⟨0x210b,0x59b8c,0x1199d⟩,⟨0x2d21,0x5c29c,0x11454⟩,⟨0x380f,0xadf34,0xe15f⟩,⟨0x41f8,0xac1e8,0xd840⟩,⟨0x4afb,0xaa49c,0xd221⟩,⟨0x5330,0xa6040,0xcf64⟩]⟩],
   [⟨158,0xbc35,0x15a20,[⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨264,0x39dc8,0x124dc⟩,⟨0xf4a,0x3b150,0x12317⟩,⟨0x1c26,0x3cab4,0x1210d⟩,⟨0x27c9,0x11826c,0xc74a⟩,⟨0x3258,0x110378,0xb88c⟩,⟨0x3bf5,0x108484,0xafa8⟩,⟨0x44b8,0xfcaf8,0xab98⟩,⟨0x4cba,0xeafc4,0xac1c⟩]⟩],
   [⟨158,0xb151,0x157a7,[⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0,0x33644,0x124fa⟩,⟨0xb2a,0x33e14,0x12421⟩,⟨0x1782,0x34db4,0x122ec⟩,⟨0x22b8,0x127690,0xcbf9⟩,⟨0x2cee,0x120b24,0xb9e8⟩,⟨0x3640,0x11826c,0xaf3c⟩,⟨0x3ec7,0x110378,0xa869⟩,⟨0x4697,0x108e48,0xa3fb⟩]⟩],
   [⟨158,0xa2fb,0x1552e,[⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0x73b,0x2cad8,0x124b0⟩,⟨0x1318,0x2d0b4,0x12422⟩,⟨0x1de8,0x13fd30,0xcf82⟩,⟨0x27c9,0x13af10,0xb96c⟩,⟨0x30d4,0x1312d0,0xacd0⟩,⟨0x391f,0x127690,0xa4e3⟩,⟨0x40be,0x11edd8,0x9f8b⟩]⟩],
   [⟨158,0x82b9,0x152b5,[⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨0,0x2114c,0x124fa⟩,⟨888,0x2114c,0x124f6⟩,⟨0xee2,0x2191c,0x124d7⟩,⟨0x1951,0x179328,0xcba9⟩,⟨0x22e0,0x170a70,0xb207⟩,⟨0x2ba6,0x163398,0xa35f⟩,⟨0x33b8,0x157048,0x99e2⟩,⟨0x3b27,0x14c080,0x937a⟩]⟩],
   [⟨158,0xaee9,0x1503c,[⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0,0x31704,0x124fa⟩,⟨0xad9,0x31ce0,0x1244d⟩,⟨0x14ed,0x324b0,0x12391⟩,⟨0x1e2e,0x142440,0xcee9⟩,⟨0x26b3,0x13d620,0xbc11⟩,⟨0x2e8d,0x1360f0,0xb042⟩,⟨0x35cd,0x12d838,0xa8b7⟩]⟩],
   [⟨158,0x9b26,0x14dc4,[⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0x6f9,0x29234,0x124cf⟩,⟨0x10b6,0x29a04,0x1247d⟩,⟨0x19ae,0x176c18,0xcca1⟩,⟨0x21f3,0x170a70,0xb66b⟩,⟨0x2998,0x164720,0xa96f⟩,⟨0x30a9,0x15aae0,0xa068⟩]⟩],
   [⟨158,0x7ac4,0x14b4b,[⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨0,0x1ec30,0x124fa⟩,⟨830,0x1ec30,0x124f9⟩,⟨0xca8,0x1ec30,0x124f7⟩,⟨0x1559,0x1bfff8,0xc9bf⟩,⟨0x1d63,0x1b5030,0xafb3⟩,⟨0x24d3,0x1a65d0,0xa00d⟩,⟨0x2bb8,0x1967e8,0x9629⟩]⟩],
   [⟨158,0xa759,0x148d2,[⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0x8c0,0x2da78,0x124a2⟩,⟨0x112e,0x2de60,0x12443⟩,⟨0x18fd,0x1919c8,0xc90b⟩,⟨0x203b,0x18a498,0xb547⟩,⟨0x26f5,0x17f4d0,0xa8f0⟩]⟩],
   [⟨158,0x94c2,0x14659,[⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0,0x2673c,0x124fa⟩,⟨0x4f9,0x26930,0x124e7⟩,⟨0xd27,0x26f0c,0x124bd⟩,⟨0x14be,0x1d3878,0xc995⟩,⟨0x1bcc,0x1c9c38,0xb1ef⟩,⟨0x225c,0x1b9e50,0xa3c9⟩]⟩],
   [⟨158,0x71bf,0x143e0,[⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨0,0x1c714,0x124fa⟩,⟨336,0x1c714,0x124f9⟩,⟨0x941,0x1d6b4,0x124e2⟩,⟨0x10a3,0x23dbb0,0xc813⟩,⟨0x1782,0x22f150,0xab1b⟩,⟨0x1de9,0x217e38,0x9a6e⟩]⟩],
   [⟨158,0xa1ca,0x14167,[⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0,0x2ad8c,0x124fa⟩,⟨0x57a,0x2af80,0x124d5⟩,⟨0xca8,0x2b368,0x1249e⟩,⟨0x135a,0x22b6b8,0xbfaa⟩,⟨0x199a,0x21a548,0xaa5c⟩]⟩]]

lemma rail9 : Estimate 108 158 9 43 0x122a0 :=
  estimate railData9 (by decide +kernel)

def railData10 : List (List Strip) :=
  [[⟨158,0x2ed2,0x186a0,[⟨0x8308,0x22f150,0x2ed3⟩,⟨0xc1cf,0x181be0,0x2ed3⟩,⟨0x10169,0x128a18,0x2ed3⟩,⟨0x12076,0x10b558,0x2ed3⟩,⟨0x1327d,0xfcaf8,0x2ed5⟩,⟨0x13e02,0xf4c04,0x2ed3⟩,⟨0x145ce,0xef420,0x2ed3⟩,⟨0x14b47,0xeb988,0x2ed4⟩,⟨0x14f33,0xe9278,0x2ed4⟩,⟨0x1520a,0xe752c,0x2ed4⟩,⟨0x15416,0xe4458,0x2ee0⟩]⟩],
   [⟨158,0x3ebd,0x18428,[⟨0,0xfbf4,0x124fa⟩,⟨0x4047,0x325aa0,0x3e6b⟩,⟨0x7f34,0x1a3ec0,0x3e7d⟩,⟨0xbece,0x11f79c,0x3e8e⟩,⟨0xe45d,0xf4240,0x3e98⟩,⟨0xfce7,0xdf638,0x3e9d⟩,⟨0x10e00,0xd2924,0x3ea2⟩,⟨0x11a73,0xca06c,0x3ea5⟩,⟨0x123cc,0xc4888,0x3ea7⟩,⟨0x12afa,0xc042c,0x3ea9⟩,⟨0x13094,0xbd358,0x3eaa⟩,⟨0x134fe,0xbac48,0x3eab⟩]⟩],
   [⟨158,0x4eb8,0x181af,[⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0x2934,0x3bbcf8,0x4ddb⟩,⟨0x5d26,0x1b5030,0x4e01⟩,⟨0x963d,0x1178a8,0x4e2c⟩,⟨0xbbcc,0xe4e1c,0x4e42⟩,⟨0xd633,0xcb3f4,0x4e56⟩,⟨0xe99f,0xbc994,0x4e5f⟩,⟨0xf865,0xb2d54,0x4e68⟩,⟨0x103ea,0xac1e8,0x4e6f⟩,⟨0x10d11,0xa73c8,0x4e74⟩,⟨0x11471,0xa2f6c,0x4e79⟩,⟨0x11a73,0x9fe98,0x4e80⟩]⟩],
   [⟨158,0x5f5c,0x17f36,[⟨0,0x17ed0,0x124fa⟩,⟨0,0x17ed0,0x124fa⟩,⟨0,0x17ed0,0x124fa⟩,⟨0x1d0c,0x4273b8,0x5ded⟩,⟨0x481d,0x1bc560,0x5df7⟩,⟨0x7ab2,0x10eff0,0x5e3b⟩,⟨0x9e65,0xd7744,0x5e68⟩,⟨0xb8cb,0xbbfd0,0x5e88⟩,⟨0xccfe,0xab824,0x5ea6⟩,⟨0xdcda,0xa1220,0x5eb1⟩,⟨0xe98e,0x99cf0,0x5ebf⟩,⟨0xf3e3,0x9450c,0x5ecb⟩,⟨0xfc67,0x900b0,0x5ed4⟩,⟨0x1037c,0x8cfdc,0x5edb⟩]⟩],
   [⟨158,0x6410,0x17cbd,[⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0,0x19064,0x124fa⟩,⟨0x1543,0x357b68,0x8bc9⟩,⟨0x3997,0x2093d8,0x6202⟩,⟨0x6697,0x12ff48,0x6258⟩,⟨0x87f7,0xeafc4,0x6295⟩,⟨0xa197,0xc96a8,0x62c2⟩,⟨0xb5ca,0xb5e28,0x62e4⟩,⟨0xc60b,0xa9114,0x62fe⟩,⟨0xd356,0x9fe98,0x6313⟩,⟨0xde5b,0x9932c,0x6324⟩,⟨0xe795,0x9450c,0x6332⟩,⟨0xef62,0x900b0,0x633e⟩]⟩],
   [⟨158,0xa1c9,0x17a44,[⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0xfa8,0x3cbae0,0x9d01⟩,⟨0x2eca,0x174508,0x9d93⟩,⟨0x5723,0xf1b30,0x9df4⟩,⟨0x7630,0xd0214,0x9e29⟩,⟨0x8eba,0xc4888,0x9e3f⟩,⟨0xa288,0xb40dc,0x9e64⟩,⟨0xb2c9,0xa73c8,0x9e86⟩,⟨0xc04e,0x9eb10,0x9e9f⟩,⟨0xcbae,0x97fa4,0x9eb5⟩,⟨0xd557,0x93184,0x9ec6⟩,⟨0xdd9a,0x8ed28,0x9ed6⟩]⟩],
   [⟨158,0xb795,0x177cb,[⟨0,0x3bd08,0x124fa⟩,⟨0,0x3bd08,0x124fa⟩,⟨0,0x3bd08,0x124fa⟩,⟨0,0x3bd08,0x124fa⟩,⟨0,0x3bd08,0x124fa⟩,⟨0,0x3bd08,0x124fa⟩,⟨0xb4d,0x3a0f48,0xbf41⟩,⟨0x264f,0x1681b8,0xb1ac⟩,⟨0x4ac9,0xdc564,0xb259⟩,⟨0x67aa,0xb8efc,0xb2a3⟩,⟨0x7f05,0xab824,0xb2cc⟩,⟨0x923b,0xa6040,0xb2e6⟩,⟨0xa242,0xa6040,0xb2de⟩,⟨0xafc8,0xa3930,0xb2e7⟩,⟨0xbb4c,0x9c400,0xb302⟩,⟨0xc530,0x96c1c,0xb318⟩,⟨0xcdbd,0x927c0,0xb32b⟩]⟩],
   [⟨158,0x7e33,0x17552,[⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0x7b9,0x20f58,0x124dd⟩,⟨0x1f62,0x2ed830,0x7ad4⟩,⟨0x409a,0x1a8ce0,0x79a6⟩,⟨0x5b82,0x13e9a8,0x79fe⟩,⟨0x71ae,0x106738,0x7a4a⟩,⟨0x8436,0xe61a4,0x7a86⟩,⟨0x93e1,0xd0bd8,0x7ab8⟩,⟨0xa142,0xc2178,0x7ae0⟩,⟨0xacc6,0xb71b0,0x7b03⟩,⟨0xb6c3,0xae8f8,0x7b20⟩,⟨0xbf79,0xa8750,0x7b38⟩]⟩],
   [⟨158,0x9766,0x172d9,[⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0,0x29a04,0x124fa⟩,⟨0x4ab,0x29bf8,0x124ca⟩,⟨0x198a,0x2c6730,0x907b⟩,⟨0x37ff,0x170a70,0x9124⟩,⟨0x5121,0x11d08c,0x9183⟩,⟨0x6629,0xfa3e8,0x91c2⟩,⟨0x77fa,0xe9278,0x91e8⟩,⟨0x8737,0xd6d80,0x9217⟩,⟨0x945c,0xc6f98,0x9246⟩,⟨0x9fc8,0xbb60c,0x926e⟩,⟨0xa9c5,0xb2d54,0x928f⟩,⟨0xb28c,0xab824,0x92ae⟩]⟩],
   [⟨158,0xacf0,0x17060,[⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨0,0x34008,0x124fa⟩,⟨506,0x349cc,0x124c9⟩,⟨0x147c,0x2c53a8,0xa3e6⟩,⟨0x3093,0x1535b0,0xa4c7⟩,⟨0x481d,0xff208,0xa555⟩,⟨0x5c13,0xdc564,0xa5b0⟩,⟨0x6d2c,0xcb3f4,0xa5e7⟩,⟨0x7bf2,0xc17b4,0xa60b⟩,⟨0x88ce,0xbc994,0xa61f⟩,⟨0x9411,0xba284,0xa629⟩,⟨0x9dfd,0xb67ec,0xa638⟩,⟨0xa6c4,0xaf2bc,0xa65a⟩]⟩],
   [⟨158,0xc4b2,0x16de7,[⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0,0x43a08,0x124fa⟩,⟨0x1006,0x2cdc60,0xb925⟩,⟨0x2a11,0x1360f0,0xba51⟩,⟨0x402c,0xe270c,0xbb19⟩,⟨0x5322,0xc0df0,0xbb90⟩,⟨0x6388,0xb0644,0xbbde⟩,⟨0x71d4,0xa6a04,0xbc14⟩,⟨0x7e5e,0xa1be4,0xbc31⟩,⟨0x896e,0x9f4d4,0xbc40⟩,⟨0x933c,0x9f4d4,0xbc40⟩,⟨0x9bf6,0x9f4d4,0xbc40⟩]⟩],
   [⟨158,0x9749,0x16b6e,[⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0,0x29234,0x124fa⟩,⟨0xc04,0x2ad8c,0x1245b⟩,⟨0x2445,0x21b8d0,0x8e13⟩,⟨0x3917,0x176c18,0x8ea6⟩,⟨0x4b1e,0x134d68,0x8f0d⟩,⟨0x5ad9,0x1120c4,0x8f60⟩,⟨0x68aa,0xfe844,0x8f8a⟩,⟨0x74df,0xf24f4,0x8fad⟩,⟨0x7fb4,0xe30d0,0x8fdf⟩,⟨0x895c,0xd59f8,0x9011⟩,⟨0x9201,0xcaa30,0x903f⟩]⟩],
   [⟨158,0xa808,0x168f6,[⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0,0x30958,0x124fa⟩,⟨0x85e,0x35390,0x12403⟩,⟨0x1f0c,0x211c90,0x9cbf⟩,⟨0x32b4,0x162010,0x9d79⟩,⟨0x43df,0x11da50,0x9dff⟩,⟨0x52f7,0xfb770,0x9e5d⟩,⟨0x604f,0xe752c,0x9ea2⟩,⟨0x6c2c,0xda818,0x9ed5⟩,⟨0x76c2,0xd2924,0x9ef6⟩,⟨0x8040,0xcdb04,0x9f0c⟩,⟨0x88c8,0xca06c,0x9f1d⟩]⟩],
   [⟨158,0xbbc4,0x1667d,[⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0,0x3b920,0x124fa⟩,⟨0x502,0x3c2e4,0x1244c⟩,⟨0x1a4a,0x2045b8,0xadf8⟩,⟨0x2ce5,0x149970,0xaee6⟩,⟨0x3d43,0x1049ec,0xaf93⟩,⟨0x4bc0,0xe270c,0xb00f⟩,⟨0x58a4,0xcee8c,0xb069⟩,⟨0x6429,0xc2b3c,0xb0aa⟩,⟨0x6e7e,0xba284,0xb0dc⟩,⟨0x77cc,0xb5464,0xb0fb⟩,⟨0x8034,0xb19cc,0xb113⟩]⟩],
   [⟨158,0x9b73,0x16404,[⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨0,0x2a7b0,0x124fa⟩,⟨480,0x2ab98,0x124e7⟩,⟨0x15ea,0x5dfe8,0x1189a⟩,⟨0x2790,0x1967e8,0xa129⟩,⟨0x3731,0x177fa0,0x90f7⟩,⟨0x451c,0x142440,0x909f⟩,⟨0x518f,0x1214e8,0x90e5⟩,⟨0x5cbd,0x10c8e0,0x911a⟩,⟨0x66d1,0xfe844,0x914a⟩,⟨0x6fed,0xf4c04,0x916e⟩,⟨0x7831,0xee098,0x9189⟩]⟩],
   [⟨158,0x10b81,0x1618b,[⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0,0x64b54,0x124fa⟩,⟨0x11dc,0x1485e8,0xf526⟩,⟨0x22a2,0xc4888,0xf723⟩,⟨0x3194,0x9b078,0xf876⟩,⟨0x3ef5,0x86e34,0xf964⟩,⟨0x4afb,0x81650,0xf9b1⟩,⟨0x55d5,0x81650,0xf9b1⟩,⟨0x5fa7,0x81650,0xf9b1⟩,⟨0x6891,0x81650,0xf9b1⟩,⟨0x70ae,0x81650,0xf9b1⟩]⟩],
   [⟨158,0xcbc3,0x15f12,[⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0,0x45754,0x124fa⟩,⟨0xe13,0x48634,0x121e2⟩,⟨0x1e0c,0x160c88,0xc8ad⟩,⟨0x2c5b,0x129da0,0xbae7⟩,⟨0x393a,0xf6950,0xbb71⟩,⟨0x44d9,0xd9490,0xbc04⟩,⟨0x4f60,0xc6f98,0xbc79⟩,⟨0x58f1,0xbac48,0xbcde⟩,⟨0x61a8,0xb2390,0xbd37⟩,⟨0x699d,0xacbac,0xbd41⟩]⟩],
   [⟨158,0x11d74,0x15c99,[⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0,0x6b6c0,0x124fa⟩,⟨0xa84,0x6ddd0,0x120d4⟩,⟨0x19c1,0x75300,0x118e3⟩,⟨0x2778,0x93184,0x10668⟩,⟨0x33dd,0x7ef40,0x10798⟩,⟨0x3f19,0x7e57c,0x107a3⟩,⟨0x4951,0x7e57c,0x107a3⟩,⟨0x52a1,0x7e57c,0x107a3⟩,⟨0x5b25,0x7e57c,0x107a3⟩,⟨0x62f1,0x7e57c,0x107a3⟩]⟩],
   [⟨158,0x11473,0x15a20,[⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0x727,0x68fb0,0x1228b⟩,⟨0x15b7,0x6ca48,0x11c2f⟩,⟨0x22e1,0x70ea4,0x11554⟩,⟨0x2ed3,0x7704c,0x10d0b⟩,⟨0x39b1,0x877f8,0xfdcd⟩,⟨0x439b,0x81650,0xfe36⟩,⟨0x4cad,0x81650,0xfe36⟩,⟨0x54fe,0x81650,0xfe36⟩,⟨0x5ca1,0x81650,0xfe36⟩]⟩],
   [⟨158,0xb510,0x157a7,[⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0,0x35584,0x124fa⟩,⟨0x3f5,0x3596c,0x124a3⟩,⟨0x11e5,0x36cf4,0x1233a⟩,⟨0x1e8c,0x138800,0xd161⟩,⟨0x2a11,0x1312d0,0xba00⟩,⟨0x3495,0x127690,0xacf8⟩,⟨0x3e35,0x11c6c8,0xa5a5⟩,⟨0x470a,0x108e48,0xa450⟩,⟨0x4f29,0xf7cd8,0xa47b⟩,⟨0x56a3,0xeafc4,0xa4c6⟩]⟩],
   [⟨158,0xc5c6,0x1552e,[⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨0,0x3eddc,0x124fa⟩,⟨234,0x3efd0,0x124d9⟩,⟨0xe45,0x40934,0x122c3⟩,⟨0x1a71,0x42874,0x12059⟩,⟨0x258f,0x145ed8,0xbe13⟩,⟨0x2fbe,0x1360f0,0xb13a⟩,⟨0x3917,0x10eff0,0xb1df⟩,⟨0x41b0,0xf5f8c,0xb248⟩,⟨0x499e,0xe4458,0xb2b4⟩,⟨0x50ef,0xd7744,0xb316⟩]⟩],
   [⟨158,0xc011,0x152b5,[⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0,0x3ad68,0x124fa⟩,⟨0xad1,0x3bd08,0x123ab⟩,⟨0x1689,0x3d478,0x121ea⟩,⟨0x2146,0x129da0,0xcfec⟩,⟨0x2b23,0x1245bc,0xbd69⟩,⟨0x3438,0x11c6c8,0xb26c⟩,⟨0x3c98,0x11344c,0xabe5⟩,⟨0x4455,0xfd4bc,0xac5f⟩,⟨0x4b7e,0xed6d4,0xacc8⟩]⟩],
   [⟨158,0xaea6,0x1503c,[⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0,0x31510,0x124fa⟩,⟨0x783,0x318f8,0x12485⟩,⟨0x12ce,0x32898,0x123a6⟩,⟨0x1d30,0x147260,0xd03e⟩,⟨0x26c0,0x1410b8,0xbad5⟩,⟨0x2f93,0x137478,0xae4a⟩,⟨0x37bb,0x12ebc0,0xa5fc⟩,⟨0x3f49,0x124f80,0xa0fa⟩,⟨0x464b,0x11da50,0x9d38⟩]⟩],
   [⟨158,0xbfbc,0x14dc4,[⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0,0x39dc8,0x124fa⟩,⟨0x457,0x3a3a4,0x12484⟩,⟨0xf3d,0x3b150,0x1233c⟩,⟨0x1948,0x3c6cc,0x121be⟩,⟨0x228e,0x13fd30,0xc5e8⟩,⟨0x2b22,0x137478,0xb767⟩,⟨0x3314,0x12ebc0,0xae16⟩,⟨0x3a75,0x121eac,0xa95b⟩,⟨0x414f,0x10bf1c,0xa9d9⟩]⟩],
   [⟨158,0xbb10,0x14b4b,[⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨0,0x36ee8,0x124fa⟩,⟨329,0x370dc,0x124de⟩,⟨0xbcf,0x37aa0,0x123e6⟩,⟨0x1588,0x39210,0x122b0⟩,⟨0x1e88,0x13d620,0xd061⟩,⟨0x26df,0x138800,0xbe6a⟩,⟨0x2e9e,0x1312d0,0xb318⟩,⟨0x35d2,0x129da0,0xab7b⟩,⟨0x3c86,0x121eac,0xa689⟩]⟩],
   [⟨158,0xab0a,0x148d2,[⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0,0x2f1e8,0x124fa⟩,⟨0x883,0x2f3dc,0x12495⟩,⟨0x11ee,0x2f7c4,0x1241b⟩,⟨0x1aaa,0x166e30,0xcea8⟩,⟨0x22c8,0x160c88,0xba10⟩,⟨0x2a55,0x157048,0xad63⟩,⟨0x315d,0x14d408,0xa4f8⟩,⟨0x37ec,0x144b50,0x9f00⟩]⟩],
   [⟨158,0xbb23,0x14659,[⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0,0x36524,0x124fb⟩,⟨0x554,0x36b00,0x1248b⟩,⟨0xe75,0x372d0,0x123bb⟩,⟨0x16f2,0x38270,0x122c6⟩,⟨0x1ed7,0x165aa8,0xc3e8⟩,⟨0x2634,0x15d1f0,0xb52a⟩,⟨0x2d12,0x154938,0xab49⟩,⟨0x337c,0x14acf8,0xa4e2⟩]⟩],
   [⟨158,0xb422,0x143e0,[⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨0,0x32a8c,0x124fa⟩,⟨576,0x32c80,0x124d8⟩,⟨0xb1b,0x33068,0x1244b⟩,⟨0x135a,0x33644,0x123b7⟩,⟨0x1b0b,0x176c18,0xc9da⟩,⟨0x2238,0x16f6e8,0xb846⟩,⟨0x28ee,0x166e30,0xaca6⟩,⟨0x2f35,0x15d1f0,0xa4f4⟩]⟩],
   [⟨158,0xa8bd,0x14167,[⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0,0x2d884,0x124fa⟩,⟨0x7dd,0x2dc6c,0x124af⟩,⟨0xfe1,0x2de60,0x1245f⟩,⟨0x175e,0x197b70,0xcd82⟩,⟨0x1e5f,0x1919c8,0xb886⟩,⟨0x24ed,0x186a00,0xab6d⟩,⟨0x2b11,0x17ba38,0xa284⟩]⟩],
   [⟨158,0xbb75,0x13eee,[⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0x4b8,0x35d54,0x124a3⟩,⟨0xc85,0x36330,0x12409⟩,⟨0x13d0,0x36cf4,0x1235d⟩,⟨0x1aa5,0x195460,0xc3fc⟩,⟨0x210d,0x18cba8,0xb458⟩,⟨0x2710,0x182f68,0xa9dc⟩]⟩],
   [⟨158,0xae6a,0x13c75,[⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨427,0x2f9b8,0x124e8⟩,⟨0x942,0x2fbac,0x12495⟩,⟨0x105e,0x30188,0x12439⟩,⟨0x1709,0x1d4c00,0xc17d⟩,⟨0x1d4c,0x1c88b0,0xafad⟩,⟨0x232d,0x1bb1d8,0xa3fc⟩]⟩],
   [⟨158,0xa77a,0x139fc,[⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0x616,0x2cad8,0x124cd⟩,⟨0xd05,0x2d0b4,0x1248d⟩,⟨0x1388,0x1e8480,0xcbb0⟩,⟨0x19a6,0x1e0f50,0xb551⟩,⟨0x1f68,0x1d24f0,0xa785⟩]⟩]]

lemma rail10 : Estimate 130 158 10 53 0x122a0 :=
  estimate railData10 (by decide +kernel)

def railData11 : List (List Strip) :=
  [[⟨158,0x2944,0x186a0,[⟨0x9e3a,0x216ab0,0x2945⟩,⟨0xc20b,0x1b8ac8,0x2945⟩,⟨0x101e1,0x152228,0x2945⟩,⟨0x12129,0x12ff48,0x2945⟩,⟨0x1336d,0x11edd8,0x2946⟩,⟨0x13f2d,0x115198,0x2946⟩,⟨0x14736,0x10eff0,0x2946⟩,⟨0x14ceb,0x10ab94,0x2946⟩,⟨0x15113,0x107ac0,0x2946⟩,⟨0x15425,0x1053b0,0x2947⟩,⟨0x1566e,0x104028,0x2945⟩,⟨0x1581f,0xffbcc,0x2955⟩]⟩],
   [⟨158,0x3617,0x18428,[⟨0,0xd8cc,0x124fa⟩,⟨0x4de0,0x3183c8,0x35d4⟩,⟨0x7fab,0x1ed2a0,0x35df⟩,⟨0xbf81,0x150ea0,0x35ee⟩,⟨0xe54d,0x11d08c,0x35f6⟩,⟨0xfe13,0x103664,0x35fe⟩,⟨0x10f68,0xf4c04,0x35ff⟩,⟨0x11c17,0xeafc4,0x3602⟩,⟨0x125ac,0xe3a94,0x3606⟩,⟨0x12d15,0xdec74,0x3606⟩,⟨0x132eb,0xdb1dc,0x3607⟩,⟨0x13791,0xd8108,0x3608⟩,⟨0x13b4f,0xd59f8,0x360b⟩]⟩],
   [⟨158,0x4302,0x181af,[⟨0,0x10d88,0x124fa⟩,⟨0,0x10d88,0x124fa⟩,⟨0x3245,0x3ba970,0x424a⟩,⟨0x5dd9,0x20a760,0x4265⟩,⟨0x972d,0x14e790,0x4287⟩,⟨0xbcf8,0x10f9b4,0x429d⟩,⟨0xd79a,0xf116c,0x42ab⟩,⟨0xeb43,0xdf638,0x42b5⟩,⟨0xfa45,0xd32e8,0x42bd⟩,⟨0x10605,0xcaa30,0x42c4⟩,⟨0x10f68,0xc4888,0x42c8⟩,⟨0x11704,0xc042c,0x42cc⟩,⟨0x11d42,0xbc994,0x42cf⟩,⟨0x1226e,0xbac48,0x42d1⟩]⟩],
   [⟨158,0x504e,0x17f36,[⟨0,0x14244,0x124fa⟩,⟨0,0x14244,0x124fa⟩,⟨0,0x14244,0x124fa⟩,⟨0x23d9,0x434a90,0x4ef8⟩,⟨0x490d,0x21cc58,0x4f20⟩,⟨0x7bdd,0x149970,0x4f57⟩,⟨0x9fcd,0x104028,0x4f82⟩,⟨0xba6f,0xe270c,0x4f98⟩,⟨0xcede,0xce4c8,0x4fb0⟩,⟨0xdef5,0xc17b4,0x4fbc⟩,⟨0xebe5,0xb8538,0x4fc8⟩,⟨0xf677,0xb1008,0x4fd5⟩,⟨0xff36,0xac1e8,0x4fda⟩,⟨0x10687,0xa7d8c,0x4fe1⟩,⟨0x10cb3,0xa4cb8,0x4fe6⟩]⟩],
   [⟨158,0x5e9d,0x17cbd,[⟨0,0x17ae8,0x124fa⟩,⟨0,0x17ae8,0x124fa⟩,⟨0,0x17ae8,0x124fa⟩,⟨0,0x17ae8,0x124fa⟩,⟨0x1ab3,0x49b330,0x5c71⟩,⟨0x3ac3,0x225510,0x5cac⟩,⟨0x67ff,0x1410b8,0x5cfe⟩,⟨0x899b,0xf869c,0x5d37⟩,⟨0xa377,0xd4670,0x5d65⟩,⟨0xb7e5,0xbfa68,0x5d82⟩,⟨0xc862,0xb2390,0x5d9b⟩,⟨0xd5e9,0xa8750,0x5daf⟩,⟨0xe12a,0xa1220,0x5dc0⟩,⟨0xeaa0,0x9ba3c,0x5dce⟩,⟨0xf2a9,0x975e0,0x5dda⟩,⟨0xf987,0x93b48,0x5de4⟩]⟩],
   [⟨158,0x64a4,0x17a44,[⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0,0x1944c,0x124fa⟩,⟨0x1430,0x3f2be0,0x81a0⟩,⟨0x3031,0x26ae58,0x61f6⟩,⟨0x58c7,0x15aae0,0x625b⟩,⟨0x780f,0x1070fc,0x62a4⟩,⟨0x90d5,0xde2b0,0x62db⟩,⟨0xa4df,0xc65d4,0x6306⟩,⟨0xb55c,0xb67ec,0x6329⟩,⟨0xc31e,0xab824,0x6344⟩,⟨0xceba,0xa2f6c,0x635c⟩,⟨0xd89e,0x9cdc4,0x636f⟩,⟨0xe11d,0x97fa4,0x637f⟩,⟨0xe877,0x93b48,0x638e⟩]⟩],
   [⟨158,0x96d1,0x177cb,[⟨0,0x29bf8,0x124fa⟩,⟨0,0x29bf8,0x124fa⟩,⟨0,0x29bf8,0x124fa⟩,⟨0,0x29bf8,0x124fa⟩,⟨0,0x29bf8,0x124fa⟩,⟨0,0x29bf8,0x124fa⟩,⟨0xf2f,0x454660,0x9328⟩,⟨0x27f3,0x1dc130,0x91e2⟩,⟨0x4ca8,0x123bf8,0x9261⟩,⟨0x69c5,0xf2eb8,0x92a3⟩,⟨0x815c,0xde2b0,0x92c7⟩,⟨0x94cf,0xc5c10,0x92fc⟩,⟨0xa511,0xb5e28,0x9327⟩,⟨0xb2d3,0xaae60,0x9348⟩,⟨0xbe93,0xa25a8,0x9366⟩,⟨0xc8b3,0x9c400,0x937c⟩,⟨0xd17c,0x975e0,0x9390⟩,⟨0xd927,0x93184,0x93a2⟩]⟩],
   [⟨158,0xb29f,0x17552,[⟨0,0x38270,0x124fa⟩,⟨0,0x38270,0x124fa⟩,⟨0,0x38270,0x124fa⟩,⟨0,0x38270,0x124fa⟩,⟨0,0x38270,0x124fa⟩,⟨0,0x38270,0x124fa⟩,⟨0,0x38270,0x124fa⟩,⟨0xb20,0x47b760,0xac20⟩,⟨0x2141,0x1ac778,0xabd5⟩,⟨0x42b5,0xfadac,0xac77⟩,⟨0x5dd9,0xcbdb8,0xacde⟩,⟨0x7441,0xb98c0,0xad14⟩,⟨0x8705,0xb1008,0xad31⟩,⟨0x96ec,0xadf34,0xad3c⟩,⟨0xa489,0xad570,0xad3e⟩,⟨0xb049,0xa567c,0xad5d⟩,⟨0xba82,0x9eb10,0xad7a⟩,⟨0xc374,0x9932c,0xad93⟩,⟨0xcb52,0x94ed0,0xada8⟩]⟩],
   [⟨158,0xd44e,0x172d9,[⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0,0x4ff4c,0x124fa⟩,⟨0x7b1,0x4b7468,0xca11⟩,⟨0x1ba5,0x174508,0xcaeb⟩,⟨0x3a57,0xcf850,0xcbfe⟩,⟨0x53b4,0xa6040,0xcc99⟩,⟨0x68f9,0x95894,0xccee⟩,⟨0x7b05,0x91dfc,0xcd03⟩,⟨0x8a7e,0x91438,0xcd07⟩,⟨0x97df,0x91438,0xcd07⟩,⟨0xa388,0x91438,0xcd07⟩,⟨0xadc0,0x91438,0xcd07⟩,⟨0xb6c3,0x91438,0xcd07⟩,⟨0xbebf,0x91438,0xcd07⟩]⟩],
   [⟨158,0x8d6b,0x17060,[⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0x4b2,0x26160,0x124d8⟩,⟨0x16d4,0x370208,0x8605⟩,⟨0x3327,0x1b8ac8,0x86ab⟩,⟨0x4aec,0x14d408,0x8717⟩,⟨0x5f1e,0x120160,0x875b⟩,⟨0x7073,0x100f54,0x8798⟩,⟨0x7f75,0xe6b68,0x87d8⟩,⟨0x8c8d,0xd4670,0x880f⟩,⟨0x980c,0xc6f98,0x883d⟩,⟨0xa234,0xbc994,0x8865⟩,⟨0xab37,0xb4aa0,0x8887⟩,⟨0xb33f,0xadf34,0x88a6⟩]⟩],
   [⟨158,0xa195,0x16de7,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨517,0x2eff4,0x124d7⟩,⟨0x1299,0x36a060,0x9822⟩,⟨0x2ce0,0x195460,0x98f1⟩,⟨0x4337,0x12b128,0x9980⟩,⟨0x5669,0xff208,0x99de⟩,⟨0x670b,0xe7ef0,0x9a1e⟩,⟨0x7593,0xdb1dc,0x9a47⟩,⟨0x8259,0xd3cac,0x9a60⟩,⟨0x8da5,0xcb3f4,0x9a81⟩,⟨0x97af,0xc0df0,0x9aac⟩,⟨0xa0a5,0xb8538,0x9ad2⟩,⟨0xa8ad,0xb1008,0x9af7⟩]⟩],
   [⟨158,0xb557,0x16b6e,[⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0xed4,0x386198,0xa982⟩,⟨0x2750,0x17ba38,0xaa96⟩,⟨0x3c5e,0x110d3c,0xab51⟩,⟨0x4ea1,0xe4e1c,0xabcf⟩,⟨0x5e98,0xce4c8,0xac26⟩,⟨0x6ca5,0xc17b4,0xac5f⟩,⟨0x7915,0xba284,0xac83⟩,⟨0x8427,0xb5464,0xac9d⟩,⟨0x8e0b,0xb2d54,0xacab⟩,⟨0x96ec,0xb19cc,0xacb2⟩,⟨0x9eeb,0xb1008,0xacb5⟩]⟩],
   [⟨158,0xcb43,0x168f6,[⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0,0x47c70,0x124fa⟩,⟨0xb6a,0x370208,0xc42d⟩,⟨0x2253,0x160c88,0xbe09⟩,⟨0x3637,0xf6950,0xbefb⟩,⟨0x479e,0xcbdb8,0xbfa3⟩,⟨0x56f2,0xb67ec,0xc013⟩,⟨0x6486,0xa9ad8,0xc065⟩,⟨0x709f,0xa25a8,0xc099⟩,⟨0x7b71,0x9e14c,0xc0b9⟩,⟨0x852a,0x9cdc4,0xc0c3⟩,⟨0x8def,0x9cdc4,0xc0c3⟩,⟨0x95dd,0x9cdc4,0xc0c3⟩]⟩],
   [⟨158,0x98e6,0x1667d,[⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0,0x29810,0x124fa⟩,⟨0x849,0x2ab98,0x12498⟩,⟨0x1dcd,0x282170,0x8da6⟩,⟨0x30a4,0x1a8ce0,0x8e66⟩,⟨0x413e,0x154938,0x8ed9⟩,⟨0x4ff7,0x129da0,0x8f2c⟩,⟨0x5d17,0x10f9b4,0x8f72⟩,⟨0x68d7,0xffbcc,0x8fa3⟩,⟨0x7369,0xf4c04,0x8fc9⟩,⟨0x7cf3,0xe752c,0x8ffc⟩,⟨0x8597,0xda818,0x9032⟩,⟨0x8d6f,0xd0bd8,0x9060⟩]⟩],
   [⟨158,0xa7e7,0x16404,[⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0,0x30188,0x124fa⟩,⟨0x563,0x30d40,0x12499⟩,⟨0x19a9,0x280de8,0x9a78⟩,⟨0x2b8b,0x197b70,0x9b4a⟩,⟨0x3b68,0x1410b8,0x9be5⟩,⟨0x498f,0x1147d4,0x9c5a⟩,⟨0x563d,0xfadac,0x9cb0⟩,⟨0x61a8,0xea600,0x9cf2⟩,⟨0x6bf7,0xdf638,0x9d22⟩,⟨0x7550,0xd8108,0x9d46⟩,⟨0x7dcf,0xd32e8,0x9d5f⟩,⟨0x858e,0xcf850,0x9d72⟩]⟩],
   [⟨158,0xb972,0x1618b,[⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨0,0x39404,0x124fa⟩,⟨687,0x397ec,0x124ab⟩,⟨0x15d7,0x27bfc8,0xa969⟩,⟨0x26d9,0x181be0,0xaa6b⟩,⟨0x3607,0x129da0,0xab2c⟩,⟨0x43a4,0xfde80,0xabbe⟩,⟨0x4fe6,0xe4458,0xac2d⟩,⟨0x5afb,0xd4670,0xac7f⟩,⟨0x6509,0xc96a8,0xacbf⟩,⟨0x6e2f,0xc2178,0xacee⟩,⟨0x7688,0xbd358,0xad0f⟩,⟨0x7e2b,0xbb60c,0xad1c⟩]⟩],
   [⟨158,0xdd22,0x15f12,[⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨0,0x53020,0x124fa⟩,⟨36,0x53020,0x124ef⟩,⟨0x124a,0x225510,0xc8b0⟩,⟨0x227f,0x13af10,0xca22⟩,⟨0x310a,0xeea5c,0xcb32⟩,⟨0x3e25,0xca06c,0xcbfd⟩,⟨0x4a00,0xb4aa0,0xcc9a⟩,⟨0x54c3,0xa7d8c,0xcd0b⟩,⟨0x5e8f,0x9eb10,0xcd66⟩,⟨0x6782,0x9932c,0xcda2⟩,⟨0x6fb3,0x96258,0xcdc5⟩,⟨0x7737,0x96258,0xcdc5⟩]⟩],
   [⟨158,0xfd0f,0x15c99,[⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0,0x5f370,0x124fa⟩,⟨0xef7,0x1e5d70,0xe437⟩,⟨0x1e70,0x108e48,0xe621⟩,⟨0x2c63,0xc6f98,0xe787⟩,⟨0x3904,0xa6a04,0xe8a0⟩,⟨0x447c,0x94ed0,0xe968⟩,⟨0x4eef,0x89544,0xea08⟩,⟨0x587c,0x89f08,0xe9ff⟩,⟨0x613b,0x88b80,0xea11⟩,⟨0x6944,0x88b80,0xea11⟩,⟨0x70a8,0x88b80,0xea11⟩]⟩],
   [⟨158,0xbff1,0x15a20,[⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0xbd6,0x3da54,0x12352⟩,⟨0x1aa2,0x208050,0xac6c⟩,⟨0x2808,0x16f6e8,0xad63⟩,⟨0x3435,0x129da0,0xae27⟩,⟨0x3f4f,0x103664,0xaebf⟩,⟨0x4976,0xeafc4,0xaf3a⟩,⟨0x52c4,0xda818,0xaf9c⟩,⟨0x5b50,0xcee8c,0xafea⟩,⟨0x632f,0xc6f98,0xb025⟩,⟨0x6a73,0xc0df0,0xb055⟩]⟩],
   [⟨158,0xfa94,0x157a7,[⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0,0x5dfe8,0x124fa⟩,⟨0x8e0,0x5fd34,0x121f5⟩,⟨0x170c,0x163398,0xe015⟩,⟨0x23ef,0xf5f8c,0xe1ad⟩,⟨0x2faf,0xc65d4,0xe2e9⟩,⟨0x3a70,0xac1e8,0xe3e1⟩,⟨0x444c,0x9ba3c,0xe4a6⟩,⟨0x4d5d,0x91438,0xe538⟩,⟨0x55b7,0x8b290,0xe599⟩,⟨0x5d6d,0x8b290,0xe599⟩,⟨0x648f,0x8b290,0xe599⟩]⟩],
   [⟨158,0x131f6,0x1552e,[⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0,0x72bf0,0x124fa⟩,⟨0x610,0x7493c,0x1227c⟩,⟨0x13a8,0x7aae4,0x11bad⟩,⟨0x200f,0x7c830,0x11607⟩,⟨0x2b69,0x7c830,0x11607⟩,⟨0x35d4,0x7c830,0x11607⟩,⟨0x3f69,0x7c830,0x11607⟩,⟨0x483f,0x7c830,0x11607⟩,⟨0x5068,0x7c830,0x11607⟩,⟨0x57f5,0x7c830,0x11607⟩,⟨0x5ef6,0x7c830,0x11607⟩]⟩],
   [⟨158,0x11caa,0x152b5,[⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨0,0x6acfc,0x124fa⟩,⟨865,0x6b6c0,0x123c2⟩,⟨0x106f,0x6e794,0x11e66⟩,⟨0x1c63,0x7d1f4,0x1154a⟩,⟨0x275c,0xa42f4,0xff89⟩,⟨0x3176,0x8ed28,0x100ce⟩,⟨0x3ac7,0x829d8,0x101b6⟩,⟨0x4363,0x829d8,0x101b6⟩,⟨0x4b5b,0x829d8,0x101b6⟩,⟨0x52c1,0x829d8,0x101b6⟩,⟨0x599f,0x829d8,0x101b6⟩]⟩],
   [⟨158,0xdac4,0x1503c,[⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨0,0x4d83c,0x124fa⟩,⟨207,0x4e200,0x124c8⟩,⟨0xd5d,0x51c98,0x12144⟩,⟨0x18e5,0x560f4,0x11cfa⟩,⟨0x2382,0x152228,0xc0d1⟩,⟨0x2d4e,0x115b5c,0xc1cd⟩,⟨0x365d,0xf24f4,0xc292⟩,⟨0x3ec2,0xdb1dc,0xc339⟩,⟨0x468c,0xcaa30,0xc3d3⟩,⟨0x4dc9,0xbf0a4,0xc443⟩,⟨0x5486,0xb67ec,0xc495⟩]⟩],
   [⟨158,0x11323,0x14dc4,[⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0,0x67264,0x12509⟩,⟨0xa6d,0x68fb0,0x121a0⟩,⟨0x158f,0x6c084,0x11c4f⟩,⟨0x1fd6,0x6f158,0x1172f⟩,⟨0x2958,0x72bf0,0x11184⟩,⟨0x3228,0x76688,0x10bdc⟩,⟨0x3a57,0x7be6c,0x10450⟩,⟨0x41f3,0x83d60,0xfa86⟩,⟨0x4909,0x84724,0xf9d2⟩,⟨0x4fa5,0x84724,0xf9d2⟩]⟩],
   [⟨158,0xbe6f,0x14b4b,[⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0,0x38c34,0x124fa⟩,⟨0x79c,0x39404,0x12439⟩,⟨0x125e,0x3a1b0,0x12300⟩,⟨0x1c53,0x154938,0xd001⟩,⟨0x258e,0x14d408,0xbb3e⟩,⟨0x2e22,0x1437c8,0xaecb⟩,⟨0x361c,0x139b88,0xa6e5⟩,⟨0x3d8c,0x11da50,0xa766⟩,⟨0x447c,0x108e48,0xa7fc⟩,⟨0x4af7,0xfa3e8,0xa838⟩]⟩],
   [⟨158,0xcc34,0x148d2,[⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0,0x40934,0x124fa⟩,⟨0x4e5,0x412f8,0x12444⟩,⟨0xf4d,0x42874,0x1228d⟩,⟨0x18f4,0x443cc,0x12095⟩,⟨0x21ed,0x15f900,0xbf4c⟩,⟨0x2a46,0x155cc0,0xb16a⟩,⟨0x320f,0x12c4b0,0xb1cc⟩,⟨0x3953,0x10f9b4,0xb263⟩,⟨0x401e,0xfadac,0xb2ec⟩,⟨0x4679,0xeb988,0xb35c⟩]⟩],
   [⟨158,0xc501,0x14659,[⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨0,0x3bb14,0x124fa⟩,⟨584,0x3befc,0x124ba⟩,⟨0xc5a,0x3cca8,0x12384⟩,⟨0x15b8,0x3da54,0x12238⟩,⟨0x1e70,0x1535b0,0xcae0⟩,⟨0x2691,0x14c080,0xba31⟩,⟨0x2e2a,0x1437c8,0xaf86⟩,⟨0x3544,0x132658,0xaaf0⟩,⟨0x3bea,0x119fb8,0xab29⟩,⟨0x4226,0x1070fc,0xaba8⟩]⟩],
   [⟨158,0xba00,0x143e0,[⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0,0x35778,0x124fa⟩,⟨0x983,0x35f48,0x12440⟩,⟨0x1299,0x36ee8,0x1235e⟩,⟨0x1b14,0x160c88,0xd00b⟩,⟨0x2301,0x15be68,0xbc3a⟩,⟨0x2a6a,0x1535b0,0xafdf⟩,⟨0x315c,0x149970,0xa7de⟩,⟨0x37de,0x13fd30,0xa28b⟩,⟨0x3dfb,0x12ff48,0xa0cc⟩]⟩],
   [⟨158,0xa5a9,0x14167,[⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0x6c3,0x2c6f0,0x124c4⟩,⟨0xf97,0x2d2a8,0x12460⟩,⟨0x17d7,0x190640,0xcd56⟩,⟨0x1f90,0x189110,0xb729⟩,⟨0x26cd,0x17cdc0,0xa9ac⟩,⟨0x2d97,0x171df8,0xa073⟩,⟨0x33f7,0x166e30,0x9a35⟩,⟨0x39f5,0x15d1f0,0x95b7⟩]⟩],
   [⟨158,0xc146,0x13eee,[⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0,0x3884c,0x124fa⟩,⟨0x41a,0x38c34,0x1249f⟩,⟨0xcae,0x39404,0x123d3⟩,⟨0x14b7,0x3a3a4,0x122df⟩,⟨0x1c3e,0x169540,0xcaae⟩,⟨0x234f,0x163398,0xba32⟩,⟨0x29f3,0x159758,0xafcb⟩,⟨0x3031,0x150ea0,0xa863⟩,⟨0x3612,0x1437c8,0xa496⟩]⟩],
   [⟨158,0xcbb3,0x13c75,[⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨0,0x3de3c,0x124fa⟩,⟨389,0x3e030,0x124cd⟩,⟨0x9dd,0x3ebe8,0x123c8⟩,⟨0x11af,0x3f994,0x122ae⟩,⟨0x1908,0x40934,0x1217a⟩,⟨0x1fef,0x173180,0xbed7⟩,⟨0x266d,0x16a8c8,0xb2c7⟩,⟨0x2c8b,0x15e578,0xab66⟩,⟨0x324e,0x13e9a8,0xabf5⟩]⟩],
   [⟨158,0xa6d8,0x139fc,[⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0,0x2c4fc,0x124fa⟩,⟨0x721,0x2c6f0,0x124c7⟩,⟨0xec0,0x2cec0,0x1247d⟩,⟨0x15eb,0x1b2920,0xcccc⟩,⟨0x1ca9,0x1ac778,0xb6ff⟩,⟨0x2304,0x1a0428,0xa975⟩,⟨0x2901,0x1940d8,0xa039⟩,⟨0x2ea9,0x187d88,0x99d6⟩]⟩],
   [⟨158,0xbb74,0x13783,[⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0,0x34bc0,0x124fa⟩,⟨0x478,0x34fa8,0x124b2⟩,⟨0xbe6,0x35390,0x12433⟩,⟨0x12e5,0x36718,0x12382⟩,⟨0x197d,0x1ab3f0,0xc29c⟩,⟨0x1fb4,0x1a2b38,0xb287⟩,⟨0x2593,0x1967e8,0xa82f⟩,⟨0x2b1e,0x18b820,0xa0cb⟩]⟩],
   [⟨158,0xb6d4,0x1350a,[⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨0,0x326a4,0x124fa⟩,⟨482,0x32898,0x124e2⟩,⟨0x921,0x32a8c,0x12485⟩,⟨0xff6,0x32e74,0x12420⟩,⟨0x1667,0x1b3ca8,0xcb83⟩,⟨0x1c7d,0x1adb00,0xb865⟩,⟨0x223e,0x1a2b38,0xac12⟩,⟨0x27ae,0x197b70,0xa372⟩]⟩],
   [⟨158,0xa751,0x13292,[⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0,0x2c114,0x124fa⟩,⟨0x66f,0x2c308,0x124d2⟩,⟨0xd1a,0x2cec0,0x1248f⟩,⟨0x1368,0x1ed2a0,0xcb48⟩,⟨0x195d,0x1e5d70,0xb54a⟩,⟨0x1f00,0x1d7310,0xa794⟩,⟨0x2456,0x1c9c38,0x9dea⟩]⟩]]

lemma rail11 : Estimate 154 158 11 64 0x122a0 :=
  estimate railData11 (by decide +kernel)

end Wall

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wall
open Local617 Soft
variable {S : Finset V} {N : SimpleGraph V} {H Z d q A L U : ℕ} {p h : ℝ}

def index (N : SimpleGraph V) (C : Finset V) (q : ℕ) (i : V) : ℝ :=
  (deg Nᶜ C i:ℝ)/q

lemma index_sum (N : SimpleGraph V) (C S : Finset V) (pq : 0 < q) :
    (q:ℝ)*(∑ i ∈ S,index N C q i) = cnt Nᶜ S C := by
  have h : (0:ℝ) < q := by exact_mod_cast pq
  rw [mul_sum,cnt,Nat.cast_sum]
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ h.ne'

lemma board (m : Start (fromGraph N) Y J t g δ p h D) (pal : Palette N (q+1))
    (pq : 0 < q) (rate : ((q:ℝ)+1)*δ=1) (nz : 1 ≤ Z) (ny : Y.card=q+1+Z)
    (n : (part Y t).card+d=q+1) (pd : 1 ≤ d) (f : Few N Y (q+1) H) :
    Board (Y\part Y t) (index N (part Y t) q) (fun i => 1-g i) p q Z d H := by
  let C := part Y t
  have sub : C ⊆ Y := part_sub _ _
  have b : (0:ℝ) < q := by exact_mod_cast pq
  have a : (q:ℝ)*δ=1-δ := by linarith
  have nc : C.card+d=q+1 := n
  have size : δ*C.card ≤ 1-δ := by
    rw [← a,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show C.card ≤ q by omega)) m.pd.le
  have step (i) (hi : i ∈ Y\C) : Point (index N C q i) (1-g i) p := by
    apply m.point hi _ size
    have w : (missed (fromGraph N) C i).card = deg Nᶜ C i := Pool.card_holes N C i
    change (1-δ)*index N C q i = δ*(missed (fromGraph N) C i).card
    rw [w,← a,index]
    field_simp
  have s : (Y\C).card=Z+d := by have := card_sdiff_add_card_eq_card sub; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (Y\C).card by omega)
  refine ⟨b,pd,(step i hi).np,s,step,?_,?_,?_⟩
  · intro i _
    rw [index,mul_div_cancel₀ _ b.ne']
    have := deg_bound Nᶜ C i
    exact_mod_cast (show deg Nᶜ C i + d ≤ q+1 by omega)
  · intro S ss
    have dj : Disjoint C S := disjoint_right.mpr fun i h => (mem_sdiff.mp (ss h)).2
    have cost := pal.small_mass (C∪S)
    rw [mass_union _ dj,card_union_of_disjoint dj,Launch.complement m.chart.cl,
      Nat.add_sub_cancel] at cost
    have sj : 2*q*S.card+S.card ≤ 2*cnt Nᶜ S C + S.card^2+2*q*d := by
      linarith only [cost, mass_upper Nᶜ S, congrArg (q * ·) nc]
    have w := index_sum N C S pq
    rify at sj
    change 2*(q:ℝ)*(_-∑ i ∈ S,index N C q i) ≤ _
    linarith only [w,sj]
  intro S ss ns
  have w := index_sum N C S pq
  have l := Launch.deep m.chart.cl n sub ss f ns
  rify at l
  change _ ≤ 2*(q:ℝ)*(∑ i ∈ S,index N C q i)+_
  linarith only [l,w]


theorem seek [Fintype V] (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (rate : ((q:ℝ)+1)*δ=1) (pd : 0 < δ) (ud : δ < 1) (nz : 1 ≤ Z)
    (ny : Y.card=q+1+Z) (f : Few N Y (q+1) H)
    (hl : L ≤ q) (hu : q ≤ U) (z : Estimate L U Z H A) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+unit A) := by
  obtain ⟨J,t,g,p,h,D,m⟩ := start (fromGraph N) Y pd ud
  have u := M.cl (part Y t) (m.book.sub.trans sy)
    (fun i hi j hj ne => (m.chart.cl i hi j hj).resolve_left ne)
  let d := q+1-(part Y t).card
  have w := board (d:=d) m M.pal pq rate nz ny
    (by unfold d; omega) (by unfold d; omega) f
  have cost := z V _ _ _ _ _ _ hl hu w
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,w.size,Nat.cast_add] at cost
  have k := m.book.value
  simp only [mul_zero,sum_const_zero,sub_zero,← mul_sum] at k
  have total : δ*(Z+unit A) ≤ D.total := by
    linarith only [k,mul_lt_mul_of_pos_left cost pd,congrArg (· * p) rate]
  have pos : 0 < δ*(Z+unit A) := by
    have : (0:ℝ) < Z := by exact_mod_cast nz
    unfold unit
    positivity
  obtain ⟨D',pat,eq,-⟩ := m.chart.pat.thin ud.le pos total
  exact ⟨_,_,pat,eq⟩

end Wall

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Wall
open Local617
variable {q Z : ℕ}

lemma total_estimate (hr : 70 ≤ q+1) (ur : q+1 < 160)
    (z : 1 ≤ Z) (zz : Z*(Z+3) < q+1) :
    Estimate q q Z (max 10 (Pool.holeFloor Z)) 74400 := by
  have up : Z ≤ 11 := by nlinarith
  intro V X F E p b d hb ub h
  interval_cases Z
  · exact rail1 V X F E p b d (by omega) (by omega) h
  · exact rail2 V X F E p b d (by omega) (by omega) h
  · exact rail3 V X F E p b d (by omega) (by omega) h
  · exact rail4 V X F E p b d (by omega) (by omega) h
  · exact rail5 V X F E p b d (by omega) (by omega) h
  · exact rail6 V X F E p b d (by omega) (by omega) h
  · exact rail7 V X F E p b d (by omega) (by omega) h
  · exact rail8 V X F E p b d (by omega) (by omega) h
  · exact rail9 V X F E p b d (by omega) (by omega) h
  · exact rail10 V X F E p b d (by omega) (by omega) h
  · exact rail11 V X F E p b d (by omega) (by omega) h

theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 70 ≤ r) (ur : r < 160) : False := by
  have lo := M.lo
  have rp : (70:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.00625 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤160 by exact_mod_cast ur.le])
  have ud : 70*δ ≤ 1 := by unfold δ; field_simp; linarith
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨h,size,L,en⟩ := initial M rate
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  rw [← fromGraph_row K hx] at s
  let z : ℝ := Z*δ
  have pz : δ ≤ z := le_mul_of_one_le_left pd.le (by exact_mod_cast loz)
  have curve : z^2+3*δ*z ≤ δ := by
    have u : (Z:ℝ)*(Z+3:ℝ) ≤ r := by exact_mod_cast gap.le
    unfold z
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg δ),congrArg (· * δ) rate]
  have n : (∑ _i ∈ row (fromGraph K) X x, δ) = 1+z := by
    rw [sum_const,nsmul_eq_mul,s,Nat.cast_add,add_mul,rate]
  have min : ∀ i ∈ X, 1+z ≤ load (fromGraph K) X (fun _ => δ) i := by
    intro i hi
    rw [← row_sum,fromGraph_row K hi,sum_const,nsmul_eq_mul,block_card]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mi i hi)) pd.le
    rw [Nat.cast_add,add_mul,rate] at l
    exact l
  have finish {W : Type} [Fintype W] {D : Arcs V W}
      (cr : March.Credit D (fromGraph K) (row (fromGraph K) X x) (fun _ => δ) δ z) : False :=
    March.launch h ((Initial.density M.pal (by omega) rate).box X) (Sharp.Gap.one _)
      (by omega) ⟨ld,ud⟩ en L size hx n min pz curve cr
  rcases Pool.split M hr ur (row_sub _ _ _) loz s gap za pa pd rate with ⟨D,v⟩|f
  · exact finish v
  cases r with
  | zero => omega
  | succ q =>
    obtain ⟨D,C,v,k⟩ := seek M (row_sub _ _ _) (by omega)
        (by simpa using rate) pd (by linarith) loz s f le_rfl le_rfl (total_estimate hr ur loz gap)
    apply finish (March.pattern v _)
    rw [k]
    unfold z unit
    norm_num
    ring

theorem seventy (r : ℕ) (hr : 70 ≤ r) (ur : r < 160) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Wall

end
end Packet617

end Bounty
