import Erdos617.SecondTables

/-! Discrete reductions for the remaining seven values. -/

namespace Bounty

/- XIII. The estimates for r from 17 to 23 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Cutset
variable {u v z p q r a b c : ℝ}
section
variable {s t : ℝ}

structure Gauge (r p : ℝ) : Prop where
  np : 0 ≤ p
  top : r ≤ 1/4
  last : 2*r*(1+2*p)^2 ≤ (4*p)^2
  cubic : ∃ w : ℝ, 0 ≤ w ∧ r*(1+p) ≤ 3*w^2 ∧ 2*w^3 ≤ p*r

lemma Gauge.first (g : Gauge r p) (nv : 0 ≤ v) : 0 ≤ v^3-r*(1+p)*v+p*r := by
  obtain ⟨w,nw,lo,hi⟩ := g.cubic
  linarith only [mul_nonneg (sq_nonneg (v-w)) (add_nonneg nv (by linarith only [nw] : 0 ≤ 2*w)),
    mul_le_mul_of_nonneg_right lo nv,hi]

lemma Gauge.second (g : Gauge r p) (nv : 0 < v) (nz : 0 < z)
    (h : z^2+v^2 ≤ r) : z*v ≤ p*(z+v-2*z*v) := by
  have np := g.np
  have b : (z+v)^2 ≤ 2*r := by linarith only [h,sq_nonneg (v-z)]
  have u : (z+v)*(1+2*p) ≤ 4*p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans g.last
  linarith only [mul_le_mul_of_nonneg_left u (add_nonneg nz.le nv.le),
    mul_nonneg (sq_nonneg (v-z)) (by positivity : 0 ≤ 1+2*p)]

lemma Gauge.localBound (g : Gauge r p) (pu : 0 < u) (pv : 0 < v)
    (va : v ≤ a) (au : a+u ≤ 1)
    (h : u*(1-a)+v^2 ≤ r) : u*v ≤ p*(a*v+u*(1-v)) := by
  have np := g.np
  have pa := pv.trans_le va
  have l : u ≤ 1-a := by linarith only [au]
  have k := mul_le_mul_of_nonneg_left l pu.le
  have vu : v ≤ 1/2 := by nlinarith only [h,k,g.top,sq_nonneg u]
  rcases le_or_gt (a+v) 1 with av|av
  · have q : 0 < r-v^2 := by linarith only [h,mul_pos pu (pu.trans_le l)]
    have j : u*(v*(1-v)) ≤ a*(r-v^2) := by
      linarith only [mul_le_mul_of_nonneg_left h pa.le,mul_nonneg pu.le
        (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr av))]
    apply le_of_mul_le_mul_left _ q
    linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg np pv.le),
      mul_nonneg pu.le (g.first pv.le)]
  let y := Real.sqrt (u*(1-a))
  have e : y^2 = u*(1-a) := Real.sq_sqrt (mul_nonneg pu.le (pu.le.trans l))
  have ny : 0 ≤ y := Real.sqrt_nonneg _
  have uy : u ≤ y := le_of_sq_le_sq (by linarith only [k,e]) ny
  have yb : y ≤ 1-a := le_of_sq_le_sq (by
    linarith only [e,mul_le_mul_of_nonneg_right l (pu.le.trans l)]) (pu.le.trans l)
  have ym : 0 ≤ a*y-u+u*y := by
    linarith only [mul_nonneg (sub_nonneg.mpr uy)
      (show 0 ≤ a-y by linarith only [yb,vu,av]),e]
  have d := g.second pv (pu.trans_le uy) (by linarith only [e,h])
  apply le_of_mul_le_mul_left _ (pu.trans_le uy)
  linarith only [mul_le_mul_of_nonneg_left d pu.le,mul_nonneg (mul_nonneg np pv.le) ym]


lemma Gauge.ordered (g : Gauge r p) (pu : 0 < u) (pv : 0 < v)
    (uv : u ≤ v) (us : u+s ≤ 1) (vt : v+t ≤ 1)
    (st : 1 ≤ s+t) (h : u*(1-s)+v*(1-t) ≤ r) :
    u*v ≤ p*(s*v+t*u) := by
  let a := s-(1-v-t)*(u/v)
  have e : a*v = s*v-(1-v-t)*u := by unfold a; field_simp
  have t1 : 0 ≤ 1-v-t := by linarith only [vt]
  have sa : a ≤ s := sub_le_self _ (mul_nonneg t1 (div_nonneg pu.le pv.le))
  have va : v ≤ a := by
    apply le_of_mul_le_mul_right _ pv
    linarith only [e,mul_nonneg t1 (sub_nonneg.mpr uv),mul_le_mul_of_nonneg_right st pv.le]
  have h₁ : u*(1-a)+v^2 ≤ r := by
    linarith only [h, mul_le_mul_of_nonneg_left (sub_nonneg.mpr uv) (sub_nonneg.mpr sa), e,mul_nonneg t1 (sub_nonneg.mpr uv)]
  have i := g.localBound pu pv va (by linarith only [sa,us]) h₁
  rw [show a*v+u*(1-v) = s*v+t*u by linarith only [e]] at i
  exact i

lemma Gauge.pair (g : Gauge r p) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v)
    (us : u+s ≤ b) (vt : v+t ≤ b) (st : b ≤ s+t)
    (h : u*(b-s)+v*(b-t) ≤ r*b^2) :
    u*v ≤ p*(s*v+t*u) := by
  have u₀ : u/b+s/b ≤ 1 := by rw [← add_div]; exact (div_le_one pb).mpr us
  have v₀ : v/b+t/b ≤ 1 := by rw [← add_div]; exact (div_le_one pb).mpr vt
  have q₀ : 1 ≤ s/b+t/b := by rw [← add_div]; exact (one_le_div pb).mpr st
  have h₀ : u/b*(1-s/b)+v/b*(1-t/b) ≤ r := by
    field_simp
    linarith only [h]
  have k : u/b*(v/b) ≤ p*(s/b*(v/b)+t/b*(u/b)) := by
    rcases le_total (u/b) (v/b) with m|m
    · exact g.ordered (div_pos pu pb) (div_pos pv pb) m u₀ v₀ q₀ h₀
    rw [mul_comm (u/b),add_comm]
    exact g.ordered (div_pos pv pb) (div_pos pu pb) m v₀ u₀
      (by rw [add_comm];exact q₀) (by rw [add_comm];exact h₀)
  field_simp at k
  linarith only [k]

end
variable {x y i j : V}

def gap (G : Web V) (A B : Finset V) (w : V → ℝ) := ∑ i ∈ A, w i * holes G B w i

lemma gap_id (G : Web V) (A B : Finset V) (w : V → ℝ) :
    gap G A B w + rect G A B w w = (∑ i ∈ A,w i)*(∑ j ∈ B,w j) := by
  rw [gap,rect_load,← sum_add_distrib,sum_mul]
  exact sum_congr rfl fun i _ => by rw [← mul_add,holes_add]

lemma gap_sym (G : Web V) (A B : Finset V) (w : V → ℝ) :
    gap G A B w = gap G B A w := by
  have u := gap_id G A B w
  rw [rect_sym,mul_comm] at u
  exact add_right_cancel (u.trans (gap_id G B A w).symm)

lemma gap_full (h : Full G A) (s : B ⊆ A) (t : C ⊆ A) : gap G B C w = 0 := by
  unfold gap
  exact sum_eq_zero fun i hi => by
    rw [holes,show missed G C i = ∅ from eq_empty_of_forall_notMem fun j hj =>
      (mem_filter.mp hj).2 (h _ (s hi) _ (t (mem_filter.mp hj).1)),sum_empty,mul_zero]

lemma miss_full (h : Cap G X 2) (hx : x ∈ X) (s : A ⊆ X) :
    Full G (missed G A x) := by
  intro i hi j hj
  obtain ⟨ai,ni⟩ := mem_filter.mp hi
  obtain ⟨aj,nj⟩ := mem_filter.mp hj
  by_contra n
  have xi : x ≠ i := fun f => ni (f ▸ G.diag _)
  have xj : x ≠ j := fun f => nj (f ▸ G.diag _)
  have ij : i ≠ j := fun f => n (f ▸ G.diag _)
  have b := h {x,i,j} (by
    intro p hp; simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl;exact hx;exact s ai;exact s aj)
    (by
      simp only [mem_insert,mem_singleton]
      rintro p (rfl|rfl|rfl) q (rfl|rfl|rfl) ne link
      all_goals first | exact ne rfl | exact ni link | exact nj link | exact n link |
        exact ni (G.sym link) | exact nj (G.sym link) | exact n (G.sym link))
  simp [xi,xj,ij] at b

lemma miss_sub (m : A ⊆ X) : missed G A x ⊆ missed G X x := by
  intro i hi
  exact mem_filter.mpr ⟨m (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

lemma hole_nn (n : Nonneg A w) (x : V) : 0 ≤ holes G A w x :=
  sum_nonneg (n.mono (filter_subset ..))

lemma miss_pos (pw : Positive A w) (hj : j ∈ A) (n : ¬G.link i j) : 0 < holes G A w i :=
  sum_pos (pw.mono (filter_subset ..)) ⟨_,mem_filter.mpr ⟨hj,n⟩⟩

lemma load_nn (n : Nonneg A w) (i : V) : 0 ≤ load G A w i :=
  sum_nonneg fun j hj => mul_nonneg (n j hj) (G.nn _ _)

lemma hole_sum (h : Cap G X 2) (hi : i ∈ X) (hj : j ∈ X)
    (s : A ⊆ X) (n : ¬G.link i j) :
    Disjoint (missed G A i) (missed G A j) := by
  refine disjoint_left.mpr fun k hk h' => n ?_
  exact miss_full h (s (mem_filter.mp hk).1) Subset.rfl _ (mem_filter.mpr
    ⟨hi,fun e => (mem_filter.mp hk).2 (G.sym e)⟩) _ (mem_filter.mpr
      ⟨hj,fun e => (mem_filter.mp h').2 (G.sym e)⟩)

lemma hole_joint (h : Cap G X 2) (hi : i ∈ X) (hj : j ∈ X)
    (s : A ⊆ X) (n : ¬G.link i j) {f : V → ℝ} (nf : Nonneg A f) :
    (∑ a ∈ missed G A i, f a) + (∑ a ∈ missed G A j, f a) ≤ ∑ a ∈ A,f a := by
  rw [← sum_union (hole_sum h hi hj s n)]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset ..) (filter_subset ..))
    fun _ h _ => nf _ h


structure Split (X A B : Finset V) : Prop where
  join : A ∪ B = X
  sep : Disjoint A B

namespace Split
variable (d : Split X A B)
include d
lemma flip : Split X B A := ⟨(union_comm ..).trans d.join,d.sep.symm⟩
lemma left : A ⊆ X := d.join ▸ subset_union_left
lemma right : B ⊆ X := d.flip.left

lemma sum (f : V → ℝ) : (∑ i ∈ A,f i)+(∑ i ∈ B,f i) = ∑ i ∈ X,f i := by
  rw [← sum_union d.sep,d.join]

lemma rest : B = X\A := by
  rw [← d.join]
  ext i
  have n : i ∈ A → i ∈ B → False := fun h g => disjoint_left.mp d.sep h g
  simp only [mem_sdiff,mem_union]
  tauto

lemma move (hi : i ∈ A) : Split X (A.erase i) (insert i B) := by
  constructor
  · rw [← d.join]
    ext j
    simp only [mem_union,mem_insert,mem_erase]
    by_cases e : j = i
    · simp [e,hi]
    simp [e]
  exact disjoint_left.mpr fun j hj hk => (mem_insert.mp hk).elim
    (mem_erase.mp hj).1 (disjoint_left.mp d.sep (mem_erase.mp hj).2)

lemma gap_sum (G : Web V) (w : V → ℝ) :
    gap G X X w = gap G A A w + gap G B B w + 2*gap G A B w := by
  have k : gap G X X w = gap G A X w + gap G B X w := (d.sum _).symm
  have m (S : Finset V) : gap G X S w = gap G A S w + gap G B S w := (d.sum _).symm
  rw [k,gap_sym G A X,gap_sym G B X,m,m,gap_sym G B A]
  ring

lemma sq (G : Web V) (w : V → ℝ) :
    Packet617.sq G X w = Packet617.sq G B w + 2*rect G A B w w + Packet617.sq G A w := by
  rw [d.rest]
  exact sq_split G d.left w

end Split

lemma division (h : A ⊆ X) : Split X A (X\A) := by
  refine ⟨?_,disjoint_sdiff_self_right⟩
  ext i
  have : i ∈ A → i ∈ X := @h i
  simp only [mem_union,mem_sdiff]
  tauto

structure Best (G : Web V) (X A B : Finset V) (w : V → ℝ) : Prop extends Split X A B where
  top : ∀ {S T : Finset V}, Split X S T → gap G S T w ≤ gap G A B w
  pw : Positive X w
  cap : Cap G X 2

lemma choose (p : Positive X w) (h : Cap G X 2) :
    ∃ A B, Best G X A B w := by
  obtain ⟨A,hA,hm⟩ := exists_max_image X.powerset (fun S => gap G S (X\S) w)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨_,_,division (mem_powerset.mp hA),?_,p,h⟩
  intro S T spl
  rw [spl.rest]
  exact hm S (mem_powerset.mpr spl.left)

namespace Best
variable (d : Best G X A B w)
include d

lemma flip : Best G X B A w := ⟨d.toSplit.flip,fun e => (d.top e).trans_eq (gap_sym ..),d.pw,d.cap⟩

lemma swap (hi : i ∈ A) : holes G A w i ≤ holes G B w i := by
  have n := disjoint_left.mp d.sep hi
  have t := d.top (d.move hi)
  have u : gap G (A.erase i) (insert i B) w = w i * holes G (A.erase i) w i +
      gap G (A.erase i) B w := by
    rw [gap_sym,gap_sym G (A.erase i) B,gap,sum_insert n]
    rfl
  have v : gap G A B w = w i * holes G B w i+gap G (A.erase i) B w :=
    (add_sum_erase _ _ hi).symm
  have m : missed G (A.erase i) i = missed G A i := by
    ext x
    simp only [missed,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e ▸ G.diag _),h.1⟩,h.2⟩⟩
  rw [u,v,holes,m] at t
  exact le_of_mul_le_mul_left (le_of_add_le_add_right t) (d.pw i (d.left hi))

end Best

def pairSum (G : Web V) (A : Finset V) (w : V → ℝ) (F : V → V → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ missed G A i, w i * w j * F i j

lemma swapSum (G : Web V) (A : Finset V) (w : V → ℝ) (F : V → V → ℝ) :
    pairSum G A w F = pairSum G A w (fun i j => F j i) := by
  simp only [pairSum,missed,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [mul_comm (w j),show G.link j i ↔ G.link i j from ⟨G.sym,G.sym⟩]

lemma sumPair_left (G : Web V) (A : Finset V) (w f : V → ℝ) :
    pairSum G A w (fun i _ => f i) = ∑ i ∈ A,w i * (holes G A w i * f i) := by
  simp only [pairSum,holes,sum_mul,mul_sum,mul_assoc]

lemma pairSum_of_gap (G : Web V) (A : Finset V) (w u : V → ℝ) (p : ℝ) :
    pairSum G A w (fun i j => u i * u j+p) =
      gap G A A (fun i => w i * u i) + p * gap G A A w := by
  simp only [pairSum,gap,holes,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma pair_bound (pw : Positive A w) {f : V → ℝ} {F : V → V → ℝ}
    (nf : Nonneg A f)
    (p : ∀ i ∈ A, ∀ j ∈ A, ¬G.link i j →
      2 * F i j ≤ f i / holes G A w i + f j / holes G A w j) :
    pairSum G A w F ≤ ∑ i ∈ A,w i*f i := by
  let z := fun i => f i / holes G A w i
  have h : 2*pairSum G A w F ≤ pairSum G A w (fun i _ => z i) + pairSum G A w (fun _ j => z j) := by
    simp only [pairSum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨hj,n⟩ := mem_filter.mp hj
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (p i hi j hj n) (mul_nonneg (pw.nn _ hi) (pw.nn _ hj))]
  rw [swapSum G A w (fun _ j => z j),sumPair_left] at h
  have t : (∑ i ∈ A,w i*(holes G A w i*z i)) ≤ ∑ i ∈ A,w i*f i := by
    apply sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    unfold z
    by_cases e : holes G A w i = 0
    · simpa only [e,zero_mul] using nf i hi
    exact (mul_div_cancel₀ _ e).le
  linarith only [h,t]

namespace Best
variable (d : Best G X A B w)
include d

lemma simple (hi : i ∈ X) :
    (∑ j ∈ missed G X i,w j * holes G X w j) ≤ gap G A B w := by
  have h : missed G X i ⊆ X := filter_subset ..
  have a := d.top (division h)
  have id : gap G (missed G X i) X w = gap G (missed G X i) (missed G X i) w +
      gap G (missed G X i) (X\missed G X i) w := by
    rw [gap_sym G _ X,gap_sym G _ (X\_)]
    exact ((division h).sum _).symm
  rw [gap_full (miss_full d.cap hi Subset.rfl) Subset.rfl Subset.rfl,zero_add] at id
  exact id.le.trans a

lemma average : gap G X X w ^ 2 ≤ gap G A B w * (∑ i ∈ X,w i)^2 := by
  let m := ∑ i ∈ X,w i
  let h := holes G X w
  have u : (∑ i ∈ X,w i * (h i*h i)) ≤ gap G A B w * m := by
    rw [← sumPair_left,swapSum]
    unfold m
    rw [mul_comm,sum_mul]
    apply sum_le_sum
    intro i hi
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (d.simple hi) (d.pw.nn _ hi)
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e,gap]
  have p := sum_pos d.pw ne
  have v := (div_le_iff₀ p).mp (sq_sum_div_le_sum_sq_div X (fun i => w i*h i) d.pw)
  have k : (∑ i ∈ X,(w i*h i)^2/w i) = ∑ i ∈ X,w i * (h i*h i) := by
    exact sum_congr rfl fun i hi => by have := d.pw i hi; field_simp
  rw [k] at v
  exact v.trans ((mul_le_mul_of_nonneg_right u p.le).trans_eq (by unfold m;ring))

end Best

namespace Best
variable (d : Best G X A B w)
include d

lemma joint (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j) :
    (∑ k ∈ B, w k) ≤ load G B w i + load G B w j := by
  have u : holes G B w i + holes G B w j ≤ ∑ k ∈ B,w k :=
    hole_joint d.cap (d.left hi) (d.left hj) d.right n (d.pw.nn.mono d.right)
  linarith only [holes_add G B w i, holes_add G B w j,u]

lemma block (hi : i ∈ A) {k : V} (hk : k ∈ missed G A i) :
    holes G B w i ≤ load G B w k := by
  linarith only [d.joint hi (mem_filter.mp hk).1 (mem_filter.mp hk).2,holes_add G B w i]

lemma block_sum (hi : i ∈ A) (p : ℝ) :
    holes G A w i * (holes G B w i-p) ≤
      ∑ k ∈ missed G A i, w k * (load G B w k-p) := by
  rw [holes,sum_mul]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (sub_le_sub (d.block hi hk) (le_refl p))
    (d.pw.nn _ (d.left (mem_filter.mp hk).1))

lemma nn (i : V) : 0 ≤ load G B w i := load_nn (d.pw.nn.mono d.right) i

lemma size (hi : i ∈ A) :
    (holes G A w i)^2 ≤ rect G A B w w := by
  have h := d.block_sum hi 0
  simp only [sub_zero] at h
  rw [rect_load]
  exact (show (holes G A w i)^2 ≤ holes G A w i*holes G B w i by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (d.swap hi) (hole_nn (d.pw.nn.mono d.left) _)).trans
      (h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        fun k hk _ => mul_nonneg (d.pw.nn _ (d.left hk)) (d.nn k)))

lemma deduct (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j)
    (price : ∀ k ∈ A, p ≤ load G B w k) :
    holes G A w i * holes G B w i + holes G A w j * holes G B w j +
      ((∑ k ∈ A,w k)-holes G A w i-holes G A w j)*p ≤ rect G A B w w := by
  have u := hole_joint d.cap (d.left hi) (d.left hj) d.left n
    (f:=fun k => w k*(load G B w k-p))
    (fun k hk => mul_nonneg (d.pw.nn _ (d.left hk)) (sub_nonneg.mpr (price k hk)))
  have v := (add_le_add (d.block_sum hi p) (d.block_sum hj p)).trans u
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at v
  rw [rect_load]
  linarith only [v]

lemma crude (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j) :
    holes G A w i * holes G B w i + holes G A w j * holes G B w j ≤ rect G A B w w := by
  simpa using d.deduct hi hj n (p:=0) fun k _ => d.nn k

end Best

lemma pair_one (G : Web V) (A : Finset V) (w : V → ℝ) :
    pairSum G A w (fun _ _ => 1) = gap G A A w := by
  simp only [pairSum,gap,holes,mul_sum,mul_one]

def Local (G : Web V) (A B : Finset V) (w : V → ℝ) (p : ℝ) :=
  ∀ i ∈ A, ∀ j ∈ A, ¬G.link i j →
    holes G A w i*holes G B w i + holes G A w j*holes G B w j ≤ p

namespace Best
variable (d : Best G X A B w)
include d

lemma cover (hi : i ∈ A) (nu : 0 ≤ u) (lim : ∀ j ∈ B, holes G B w j ≤ u) :
    gap G B B w ≤ 2*u*load G B w i := by
  have s : 2*u*load G B w i = ∑ j ∈ B,w j*(2*u*G.hit i j) := by
    rw [load,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← pair_one,s]
  have b (j : V) (hj : j ∈ B) (h : 0 < holes G B w j) : 2*G.hit i j ≤ 2*u*G.hit i j/holes G B w j :=
    (le_div_iff₀ h).mpr (by linarith only [mul_le_mul_of_nonneg_right (lim j hj) (G.nn i j)])
  apply pair_bound (d.pw.mono d.right) (fun j _ => mul_nonneg (mul_nonneg (by norm_num) nu) (G.nn i j))
  intro j hj k hk n
  have l : 1 ≤ G.hit i j+G.hit i k := by
    by_cases a : G.link i j
    · rw [G.on a]
      exact le_add_of_nonneg_right (G.nn _ _)
    have m : G.link i k := by
      by_contra v
      exact n (miss_full d.cap (d.left hi) d.right j (mem_filter.mpr ⟨hj,a⟩) k (mem_filter.mpr ⟨hk,v⟩))
    rw [G.on m]
    exact le_add_of_nonneg_left (G.nn _ _)
  have h := d.pw.mono d.right
  linarith only [l,b j hj (miss_pos h hk n),b k hk (miss_pos h hj (fun e => n (G.sym e)))]

lemma local_cut (pa : 0 < a) (wt : ∑ k ∈ A,w k = a)
    (lo : rect G A B w w ≤ 0.168*a^2) :
    Local G A B w (rect G A B w w - gap G B B w/2) := by
  have lim (j : V) (hj : j ∈ B) : holes G B w j ≤ 0.41*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rect_sym] at lo
    linarith only [d.flip.size hj,lo,sq_nonneg a]
  let p := gap G B B w / (2*(0.41*a))
  have price (k : V) (hk : k ∈ A) : p ≤ load G B w k :=
    (div_le_iff₀' (by positivity : 0 < 2*(0.41*a))).mpr (d.cover hk (by positivity) lim)
  have np : 0 ≤ p := div_nonneg
    (sum_nonneg fun k hk => mul_nonneg (d.pw.nn _ (d.right hk))
      (hole_nn (d.pw.nn.mono d.right) k)) (by positivity)
  have eq : 2*(0.41*a)*p = gap G B B w := mul_div_cancel₀ _ (by positivity)
  intro i hi j hj n
  have r (i : V) (hi : i ∈ A) := mul_le_mul_of_nonneg_left (d.swap hi)
    (hole_nn (G:=G) (d.pw.nn.mono d.left) i)
  have q : holes G A w i + holes G A w j ≤ 0.59*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d.crude hi hj n,lo,r i hi,r j hj,sq_nonneg (holes G A w i-holes G A w j),sq_nonneg a]
  have h := d.deduct hi hj n price
  rw [wt] at h
  linarith only [h,eq,mul_le_mul_of_nonneg_right q np]

lemma upper (g : Gauge r p) (pb : 0 < b) (wB : (∑ k ∈ B,w k)=b)
    (h : Local G A B w (r*b^2)) :
    gap G A A w ≤ 2*p*rect G A B w w := by
  rw [← pair_one,rect_load,mul_sum]
  simp_rw [mul_left_comm (2*p)]
  apply pair_bound (d.pw.mono d.left) (f:=fun i => 2*p*load G B w i) (fun i _ => mul_nonneg (mul_nonneg (by norm_num) g.np) (d.nn i))
  intro i hi j hj n
  have pi := miss_pos (d.pw.mono d.left) hj n
  have pj := miss_pos (d.pw.mono d.left) hi (fun e => n (G.sym e))
  have ei := holes_add G B w i
  have ej := holes_add G B w j
  rw [wB] at ei ej
  have joint := d.joint hi hj n
  rw [wB] at joint
  have l := g.pair pb pi pj (s:=load G B w i) (t:=load G B w j)
    (by linarith only [ei,d.swap hi]) (by linarith only [ej,d.swap hj]) joint
    (by rw [← eq_sub_of_add_eq ei,← eq_sub_of_add_eq ej]; exact h _ hi _ hj n)
  field_simp
  linarith only [l]

end Best

variable {M T Q m : ℝ}

end Cutset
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

namespace Cutset
open Sharp (Gap)
variable {T U Q M E b a m j n K τ : ℝ}

def psi (δ T : ℝ) := (2+1.04*δ+T)*T
def rate (δ : ℝ) := δ/(1-δ)
def cut (E : ℝ) := min E 12
def part (δ E : ℝ) := 1-rate δ*cut E
def rebate (δ E : ℝ) := (1-δ)*(rate δ)^2*(2*cut E*E-(cut E)^2-E)

def down (w l : V → ℝ) (δ : ℝ) (i : V) := w i * part δ (l i-1)

structure Span (δ : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883

namespace Span
variable (s : Span δ)
include s

lemma pd : 0 < δ := by linarith only [s.ld]
lemma md : 0 < 1-δ := by linarith only [s.ud]
lemma ps : 0 < 1-2*δ := by linarith only [s.ud]
lemma pn : 0 < rate δ := div_pos s.pd s.md
lemma rs : rate δ * (1-δ) = δ := div_mul_cancel₀ _ s.md.ne'
lemma ur : rate δ ≤ 0.06251 := (div_le_iff₀ s.md).mpr (by linarith only [s.ud])
lemma low (E : ℝ) : 0 ≤ part δ E := by
  unfold part cut
  linarith only [s.ur,mul_le_mul_of_nonneg_left (min_le_right E 12) s.pn.le]

lemma rich (g : E = 0 ∨ 1 ≤ E) : 0 ≤ rebate δ E := by
  apply mul_nonneg (mul_nonneg s.md.le (sq_nonneg _))
  unfold cut
  rcases g with rfl|g
  · norm_num
  rcases le_total E 12 with e|e
  · rw [min_eq_left e]
    nlinarith only [g]
  rw [min_eq_right e]
  linarith only [e]

lemma coefficient : 2*rate δ-rate δ^2 ≤ δ*(2+1.04*δ) := by
  unfold rate
  have := s.md
  field_simp
  linarith only [sq_nonneg δ,sq_nonneg (δ^2),sq_nonneg (δ*(1-δ))]

lemma cap (nj : 0 ≤ j) (uj : j ≤ (1-rate δ)*T) :
    (rate δ+(rate δ)^2)*j^2 ≤ δ*T^2 := by
  have nt : 0 ≤ T := nonneg_of_mul_nonneg_right (nj.trans uj) (by linarith only [s.ur])
  have e : δ ≤ rate δ := by linarith only [s.rs,mul_pos s.pn s.pd]
  have h : j ≤ (1-δ)*T := by linarith only [uj,mul_le_mul_of_nonneg_right e nt]
  have hh := pow_le_pow_left₀ nj h 2
  unfold rate
  have := s.md
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh s.pd.le,hh]

end Span


def excess (G : Web V) (A : Finset V) (w l v : V → ℝ) (δ : ℝ) :=
  sq G A v - (1-δ)*normCost A w v - δ*(∑ i ∈ A,l i*v i)^2

def discount (A : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∑ i ∈ A, w i * rebate δ (l i-1)

lemma length_eq (A : Finset V) (w l : V → ℝ) :
    (∑ i ∈ A,l i*w i) = (∑ i ∈ A,w i)+lengthCost A w l := by
  rw [lengthCost,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

structure Side (A : Finset V) (w l : V → ℝ) (δ a T : ℝ) : Prop where
  span : Span δ
  pw : Positive A w
  space : Gap A l
  mass : (∑ i ∈ A,w i) = a
  len : lengthCost A w l = T

namespace Side
variable (s : Side A w l δ a T)
include s

lemma nt : 0 ≤ T := s.len ▸ len_nonneg s.pw.nn s.space.lower
lemma na : 0 ≤ a := s.mass ▸ sum_nonneg s.pw.nn
lemma ne {i : V} (hi : i ∈ A) : 0 ≤ l i-1 := sub_nonneg.mpr (s.space.lower _ hi)
lemma height {i : V} (hi : i ∈ A) : l i-1 = 0 ∨ 1 ≤ l i-1 := by
  rcases s.space i hi with h|h <;> [left;right] <;> linarith only [h]

lemma dn : Nonneg A (down w l δ) := fun i hi => mul_nonneg (s.pw.nn _ hi) (s.span.low _)

lemma du {i : V} (hi : i ∈ A) : down w l δ i ≤ w i := by
  exact mul_le_of_le_one_right (s.pw.nn i hi)
    (sub_le_self _ (mul_nonneg s.span.pn.le (le_min (s.ne hi) (by norm_num))))

lemma un : 0 ≤ discount A w l δ := sum_nonneg fun _ hi =>
  mul_nonneg (s.pw.nn _ hi) (s.span.rich (s.height hi))

lemma cheap : lengthCost A (down w l δ) l ≤ (1-rate δ)*T := by
  rw [← s.len,lengthCost,lengthCost,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases s.height hi with e|e
  · rw [e,mul_zero,mul_zero,mul_zero]
  have c : 1 ≤ cut (l i-1) := le_min e (by norm_num)
  unfold down part
  linarith only [mul_le_mul_of_nonneg_right c
    (mul_nonneg (mul_nonneg (s.pw.nn _ hi) s.span.pn.le) (s.ne hi))]

lemma length :
    (∑ i ∈ A,l i*down w l δ i) ≤ a+(1-rate δ)*T := by
  rw [length_eq,← s.mass]
  exact add_le_add (sum_le_sum fun _ hi => s.du hi) s.cheap

lemma correction :
    (1-δ)*(2*(∑ i ∈ A,down w l δ i)-normCost A w (down w l δ)-
      2*rate δ*lengthCost A (down w l δ) l) =
      (1-δ)*(a-(2*rate δ-rate δ^2)*T) + discount A w l δ := by
  rw [← s.mass,← s.len]
  simp only [normCost,lengthCost,discount,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have wi := s.pw i hi
  unfold down part rebate
  field_simp
  ring

lemma own (G : Web V) :
    (1-δ)*(a-1-δ*psi δ T)+discount A w l δ ≤
      excess G A w l (down w l δ) δ + gap G A A (down w l δ) := by
  let v := down w l δ
  let j := lengthCost A v l
  let m := ∑ i ∈ A,v i
  have h : gap G A A v + sq G A v = m*m := gap_id G A A v
  have k := s.span.cap (len_nonneg s.dn s.space.lower) s.cheap
  have p := mul_le_mul_of_nonneg_right s.span.coefficient s.nt
  have md := s.span.md.le
  unfold excess psi
  rw [length_eq]
  dsimp only [m,v] at h
  linarith only [s.correction,h,
    mul_le_mul_of_nonneg_left k md,mul_le_mul_of_nonneg_left p md,
    mul_nonneg md (sq_nonneg (m-1-rate δ*j)),
    congrArg (fun k => k*(2*m*j+j^2)) s.span.rs]

end Side

lemma Split.pay {u : V → ℝ} (d : Split X A B) (pal : Pal G X w l δ)
    (nv : Nonneg A v) (nu : Nonneg B u) :
    excess G A w l v δ + excess G B w l u δ +
      2*(rect G A B v u-δ*(∑ i ∈ A,l i*v i)*(∑ i ∈ B,l i*u i)) ≤ 0 := by
  let f := fun i => if i ∈ A then v i else u i
  have a : ∀ i ∈ A,f i = v i := fun _ hi => ite_eq_left hi
  have b : ∀ i ∈ B,f i = u i := fun _ hi => ite_eq_right (disjoint_left.mp d.sep.symm hi)
  have h := pal f (by
    intro i hi
    rw [← d.join] at hi
    rcases mem_union.mp hi with e|e
    · rw [a _ e];exact nv _ e
    rw [b _ e];exact nu _ e)
  have n : normCost X w f = normCost A w v+normCost B w u := by
    rw [normCost,← d.sum]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [a _ hi])
      (sum_congr rfl fun i hi => by rw [b _ hi])
  have e : (∑ i ∈ X,l i*f i) = (∑ i ∈ A,l i*v i)+(∑ i ∈ B,l i*u i) := by
    rw [← d.sum]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [a _ hi])
      (sum_congr rfl fun i hi => by rw [b _ hi])
  rw [d.sq,Packet617.sq,Packet617.sq,Arcs.rect_eq_of_agree G b b,
    Arcs.rect_eq_of_agree G a b,Arcs.rect_eq_of_agree G a a,n,e] at h
  unfold excess Packet617.sq
  linarith only [h]

lemma average_sq (n : Nonneg A v) (f : V → ℝ) :
    (∑ i ∈ A,v i*f i)^2 ≤ (∑ i ∈ A,v i)*(∑ i ∈ A,v i*(f i)^2) := by
  have h : 2*(∑ i ∈ A,v i*f i)*(∑ j ∈ A,v j*f j) ≤
      (∑ i ∈ A,v i*(f i)^2)*(∑ j ∈ A,v j) + (∑ i ∈ A,v i)*(∑ j ∈ A,v j*(f j)^2) := by
    rw [mul_sum _ _ (2:ℝ),sum_mul,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j hj => by
      linarith only [mul_nonneg (mul_nonneg (n _ hi) (n _ hj)) (sq_nonneg (f i-f j))]
  linarith only [h]

def loadFee (δ T E : ℝ) := 1-δ+δ/(1-2*δ)*T*E

def byRate (w f : V → ℝ) (i : V) := w i * f i

lemma Side.cauchy (s : Side A w l δ a T) (f : V → ℝ) :
    lengthCost A (byRate w f) l ^ 2 ≤ T*(∑ i ∈ A,w i*(l i-1)*(f i)^2) := by
  have g := average_sq (v:=fun i => w i*(l i-1)) (A:=A)
    (fun _ hi => mul_nonneg (s.pw.nn _ hi) (s.ne hi)) f
  rw [← s.len]
  refine le_trans (le_of_eq ?_) g
  congr 1
  exact sum_congr rfl fun i _ => by unfold byRate;ring

lemma Side.outside (s : Side A w l δ a T) (cp : Cap G A 2) (nf : Nonneg A f) :
    -(∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2)) ≤ excess G A w l (byRate w f) δ := by
  let v := byRate w f
  let m := ∑ i ∈ A,v i
  let u := lengthCost A v l
  have hv : Nonneg A v := fun _ hi => mul_nonneg (s.pw.nn _ hi) (nf _ hi)
  have c := cp.lower hv
  norm_num at c
  have r : normCost A w v = ∑ i ∈ A,w i*(f i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    have := s.pw i hi
    unfold v byRate
    field_simp
  have x : δ*(m+u)^2 ≤ m^2/2+δ/(1-2*δ)*u^2 := by
    have p := s.span.ps
    apply le_of_mul_le_mul_left _ p
    rw [mul_add (1-2*δ),← mul_assoc (1-2*δ) (δ/(1-2*δ)),mul_div_cancel₀ _ p.ne']
    linarith only [sq_nonneg ((1-2*δ)*m-2*δ*u)]
  have y : (∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2)) =
      (1-δ)*(∑ i ∈ A,w i*(f i)^2)+δ/(1-2*δ)*(T*∑ i ∈ A,w i*(l i-1)*(f i)^2) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold loadFee;ring
  unfold excess
  rw [length_eq A _ l]
  linarith only [c,x,r,y,mul_le_mul_of_nonneg_left (s.cauchy f) (div_nonneg s.span.pd.le s.span.ps.le),
    congrArg (fun x => (1-δ)*x) r]


def offer (δ b U E y : ℝ) :=
  y - rate δ * U - δ*(b+(1-rate δ)*U)*(1+E)

def price (δ b T U E y : ℝ) := max 0 (offer δ b U E y) / loadFee δ T E

def gain (δ b T U E y : ℝ) := (max 0 (offer δ b U E y))^2 / loadFee δ T E

lemma Span.pos (s : Span δ) (n : 0 ≤ T) (p : 0 ≤ E) : 0 < loadFee δ T E :=
  add_pos_of_pos_of_nonneg s.md (mul_nonneg
    (mul_nonneg (div_nonneg s.pd.le s.ps.le) n) p)

lemma gain_id (s : Span δ) (n : 0 ≤ T) (p : 0 ≤ E) (y : ℝ) :
    let z := price δ b T U E y
    gain δ b T U E y = 2*z*offer δ b U E y-loadFee δ T E*z^2 := by
  dsimp only [price,gain]
  rcases le_total 0 (offer δ b U E y) with l|l
  · rw [max_eq_right l]
    have h := s.pos n p
    field_simp
    ring
  rw [max_eq_left l]
  simp

lemma Side.drop (s : Side B w l δ b U) (G : Web V) (i : V) :
    load G B w i - rate δ*U ≤ load G B (down w l δ) i := by
  rw [← s.len,lengthCost,load,load,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have k : 0 ≤ cut (l j-1) := le_min (s.ne hj) (by norm_num)
  have t : cut (l j-1)*G.hit i j ≤ l j-1 :=
    (mul_le_of_le_one_right k (G.ub i j)).trans (min_le_left ..)
  unfold down part
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (s.pw.nn _ hj) s.span.pn.le)]

def reward (G : Web V) (A B : Finset V) (w l : V → ℝ) (δ b T U : ℝ) :=
  ∑ i ∈ A, w i*gain δ b T U (l i-1) (load G B w i)

lemma Side.award (d : Split X A B) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (cp : Cap G A 2) (pal : Pal G X w l δ) :
    (1-δ)*(b-1-δ*psi δ U)+discount B w l δ+reward G A B w l δ b T U ≤
      gap G B B (down w l δ) := by
  let f := fun i => price δ b T U (l i-1) (load G B w i)
  let h := down w l δ
  have n : Nonneg A f := fun i hi => div_nonneg (le_max_left ..)
    (s.span.pos s.nt (s.ne hi)).le
  have u : reward G A B w l δ b T U =
      2*(∑ i ∈ A,byRate w f i * offer δ b U (l i-1) (load G B w i)) -
        ∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2) := by
    rw [reward,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [gain_id s.span s.nt (s.ne hi)]
    dsimp only [byRate,f]
    ring
  have y : (∑ i ∈ A,byRate w f i * offer δ b U (l i-1) (load G B w i)) ≤
      rect G A B (byRate w f) h-δ*(∑ i ∈ A,l i*byRate w f i)*(∑ i ∈ B,l i*h i) := by
    rw [rect_load,mul_sum _ _ δ,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [show δ*(l i*byRate w f i)*(∑ j ∈ B,l j*h j) =
        byRate w f i*(δ*(∑ j ∈ B,l j*h j)*l i) by ring,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (s.pw.nn _ hi) (n _ hi))
    unfold offer h
    linarith only [t.drop G i,mul_le_mul_of_nonneg_right t.length
      (mul_nonneg s.span.pd.le (zero_le_one.trans (s.space.lower i hi)))]
  have z := d.pay pal (v:=byRate w f) (fun i hi => mul_nonneg (s.pw.nn _ hi) (n _ hi)) t.dn
  linarith only [s.outside cp n,z,u,y,t.own G]

lemma reward_nn (s : Side A w l δ a T) (G : Web V) (B : Finset V) (b U : ℝ) :
    0 ≤ reward G A B w l δ b T U :=
  sum_nonneg fun _ hi => mul_nonneg (s.pw.nn _ hi)
    (div_nonneg (sq_nonneg _) (s.span.pos s.nt (s.ne hi)).le)

lemma Side.downGap (s : Side A w l δ a T) (G : Web V) :
    gap G A A (down w l δ) ≤ gap G A A w := by
  refine sum_le_sum fun i hi => mul_le_mul (s.du hi) ?_ (hole_nn s.dn i) (s.pw.nn _ hi)
  exact sum_le_sum fun j hj => s.du (mem_filter.mp hj).1

end Cutset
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

namespace Cutset
variable {u v z p q r a b c : ℝ}

namespace Best
variable (d : Best G X A B w)
include d

lemma firm_cut (pa : 0 < a) (wt : ∑ k ∈ A,w k = a)
    (lo : rect G A B w w ≤ 0.136*a^2) :
    Local G A B w (rect G A B w w - 0.64*gap G B B w) := by
  have lim (j : V) (hj : j ∈ B) : holes G B w j ≤ 0.37*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rect_sym] at lo
    linarith only [d.flip.size hj,lo,sq_nonneg a]
  let p := gap G B B w / (2*(0.37*a))
  have price (k : V) (hk : k ∈ A) : p ≤ load G B w k :=
    (div_le_iff₀' (by positivity : 0 < 2*(0.37*a))).mpr (d.cover hk (by positivity) lim)
  have np : 0 ≤ p := div_nonneg
    (sum_nonneg fun k hk => mul_nonneg (d.pw.nn _ (d.right hk))
      (hole_nn (d.pw.nn.mono d.right) k)) (by positivity)
  have eq : 2*(0.37*a)*p = gap G B B w := mul_div_cancel₀ _ (by positivity)
  intro i hi j hj n
  have r (i : V) (hi : i ∈ A) := mul_le_mul_of_nonneg_left (d.swap hi)
    (hole_nn (G:=G) (d.pw.nn.mono d.left) i)
  have q : holes G A w i + holes G A w j ≤ 0.522*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d.crude hi hj n,lo,r i hi,r j hj,sq_nonneg (holes G A w i-holes G A w j),sq_nonneg a]
  have h := d.deduct hi hj n price
  rw [wt] at h
  linarith only [h,eq,mul_nonneg pa.le np,mul_le_mul_of_nonneg_right q np]

end Best

namespace Sage
variable {M T Q m : ℝ}

def phi (δ T Q : ℝ) := (2+1.04*δ+T)*T + 0.8*Q

structure Envelope (δ M T Q : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883
  nm : 0 ≤ M
  nt : 0 ≤ T
  ut : T ≤ 0.67
  top : Q+1.53*T ≤ 1.026
  pal : Q ≤ δ*((2+M+T)^2-(2+M))
  bad : δ*phi δ T Q ≤ M

def wall (M : ℝ) := 0.164+1.164*M+0.541*M^2

def lbs (δ M T : ℝ) := wall M - δ*((2+M+T)^2-(2+M)) +
  0.062*(wall M-1.026+1.53*T)+1.161*(δ*phi δ T (wall M)-M)

lemma lbs_pos (M T : ℝ) : 0 < lbs 0.05883 M T := by
  unfold lbs wall phi
  linarith only [
    sq_nonneg (2*0.545272945464*M-2*0.05883*T-0.037719522144),
    sq_nonneg (2*(0.545272945464*0.00947163-0.05883^2)*T-
      (0.05883*0.037719522144-0.545272945464*0.000322172288616))]

def wall2 (M : ℝ) := 0.1532+1.1532*M+0.5383*M^2

def lbs2 (δ M T : ℝ) := wall2 M - δ*((2+M+T)^2-(2+M)) +
  0.058*(wall2 M-1.026+1.53*T)+1.149*(δ*phi δ T (wall2 M)-M)

lemma lbs2_pos (M T : ℝ) : 0 < lbs2 0.054 M T := by
  unfold lbs2 wall2 phi
  linarith only [
    sq_nonneg (2*0.54224088944*M-2*0.054*T-0.03367324224),
    sq_nonneg (2*(0.54224088944*0.008046-0.054^2)*T-
      (0.054*0.03367324224-0.54224088944*0.00031650336))]

namespace Envelope
variable (s : Envelope δ M T Q)
include s

lemma pd : 0 < δ := by linarith only [s.ld]

lemma bound : Q ≤ wall M := by
  have h : 0 ≤ (2+M+T)^2-(2+M) -
      1.161*((2+1.04*(0.05883+δ)+T)*T+0.8*wall M) := by
    unfold wall
    linarith only [s.nm,s.nt,sq_nonneg M,mul_nonneg s.nm s.nt,mul_le_mul_of_nonneg_right s.ud s.nt,
      mul_le_mul_of_nonneg_right s.ut s.nt]
  have w : 0 < lbs δ M T := by
    apply (lbs_pos M T).trans_le
    unfold lbs phi
    linarith only [mul_nonneg (sub_nonneg.mpr s.ud) h]
  by_contra! g
  have t := mul_le_mul_of_nonneg_left g.le s.pd.le
  have u := s.bad
  unfold lbs phi at w
  unfold phi at u
  linarith only [s.top,s.pal,u,t,g,w]

lemma lower : 0.459*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  have l := s.bound
  unfold wall at l
  linarith only [l]

lemma bound2 (d : δ ≤ 0.054) : Q ≤ wall2 M := by
  have h : 0 ≤ (2+M+T)^2-(2+M) -
      1.149*((2+1.04*(0.054+δ)+T)*T+0.8*wall2 M) := by
    unfold wall2
    linarith only [s.nm,s.nt,sq_nonneg M,mul_nonneg s.nm s.nt,mul_le_mul_of_nonneg_right d s.nt,
      mul_le_mul_of_nonneg_right s.ut s.nt]
  have w : 0 < lbs2 δ M T := by
    apply (lbs2_pos M T).trans_le
    unfold lbs2 phi
    linarith only [mul_nonneg (sub_nonneg.mpr d) h]
  by_contra! g
  have t := mul_le_mul_of_nonneg_left g.le s.pd.le
  have u := s.bad
  unfold lbs2 phi at w
  unfold phi at u
  linarith only [s.top,s.pal,u,t,g,w]

lemma low (d : δ ≤ 0.054) : 0.4617*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  have l := s.bound2 d
  unfold wall2 at l
  linarith only [l]

lemma high (h : 0.536 ≤ T) : 0.468*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  by_contra! g
  have u : 0 ≤ Q := by linarith only [g,s.nm,sq_nonneg M]
  have c := s.bad
  unfold phi at c
  linarith only [c,g,s.nm,sq_nonneg (M-0.067),s.top,h,mul_le_mul_of_nonneg_right s.ld u,
    mul_le_mul_of_nonneg_right s.ld s.nt, mul_le_mul_of_nonneg_right s.ld (sq_nonneg T),
    mul_le_mul_of_nonneg_right (show 0.04347^2 ≤ δ^2 by nlinarith only [s.ld]) s.nt,
    mul_le_mul_of_nonneg_right h s.nt]

lemma mid (d : 0.054 ≤ δ) (h : 0.51 ≤ T) : 0.4627*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  by_contra! g
  have u : 0 ≤ Q := by linarith only [g,s.nm,sq_nonneg M]
  have c := s.bad
  unfold phi at c
  linarith only [c,g,s.nm,sq_nonneg (M-0.081),s.top,h,mul_le_mul_of_nonneg_right d u,
    mul_le_mul_of_nonneg_right d s.nt, mul_le_mul_of_nonneg_right d (sq_nonneg T),
    mul_le_mul_of_nonneg_right (show 0.054^2 ≤ δ^2 by nlinarith only [d]) s.nt,
    mul_le_mul_of_nonneg_right h s.nt]

end Envelope

structure Frame (G : Web V) (X A B : Finset V) (w : V → ℝ) : Prop extends Best G X A B w where
  pm : 0 < ∑ i ∈ X,w i
  dense : 0.459*(∑ i ∈ X,w i)^2 ≤ gap G X X w

lemma top0 : Gauge 0.187 0.226 :=
  ⟨by norm_num,by norm_num,by norm_num,0.27645,by norm_num,by norm_num,by norm_num⟩

lemma top1 : Gauge 0.1631 0.206 :=
  ⟨by norm_num,by norm_num,by norm_num,0.25608,by norm_num,by norm_num,by norm_num⟩

lemma top2 : Gauge 0.121 0.17 :=
  ⟨by norm_num,by norm_num,by norm_num,0.2173,by norm_num,by norm_num,by norm_num⟩

lemma top3 : Gauge 0.1124 0.162 :=
  ⟨by norm_num,by norm_num,by norm_num,0.2087,by norm_num,by norm_num,by norm_num⟩

lemma top4 : Gauge 0.1067 0.157 :=
  ⟨by norm_num,by norm_num,by norm_num,0.20296,by norm_num,by norm_num,by norm_num⟩

namespace Frame
variable (d : Frame G X A B w)
include d

lemma flip : Frame G X B A w := ⟨d.toBest.flip,d.pm,d.dense⟩

lemma cut : 0.210681*(∑ i ∈ X,w i)^2 ≤ gap G A B w := by
  apply le_of_mul_le_mul_right _ (pow_pos d.pm 2)
  linarith only [d.average,pow_le_pow_left₀ (show 0 ≤ 0.459*(∑ i ∈ X,w i)^2 by positivity) d.dense 2]

lemma cross_nn : 0 ≤ rect G A B w w := rect_nn G (d.pw.nn.mono d.left) (d.pw.nn.mono d.right)

lemma pos : 0 < ∑ i ∈ B,w i := by
  have h : 0 < (∑ i ∈ A,w i)*(∑ i ∈ B,w i) := by
    rw [← gap_id G A B]
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos d.pm 2)) d.cut) d.cross_nn
  exact pos_of_mul_pos_right h (sum_nonneg (d.pw.nn.mono d.left))

lemma small : rect G A B w w ≤ 0.187*(∑ i ∈ B,w i)^2 := by
  have c := d.sum w
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) c
  linarith only [v,gap_id G A B w,d.cut,sq_nonneg
    (0.421362*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma budget : rect G A B w w - (gap G A A w+gap G B B w)/2 ≤
    0.08933*(∑ i ∈ B,w i)^2 := by
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) (d.sum w)
  linarith only [v,gap_id G A B w,d.gap_sum G w,d.dense,sq_nonneg
    (0.459*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma coarse (g : Gauge r p) (h : rect G A B w w ≤ r*(∑ i ∈ B,w i)^2) :
    gap G A A w ≤ 2*p*rect G A B w w :=
  d.upper g d.pos rfl fun _ hi _ hj n => (d.crude hi hj n).trans h

lemma first : gap G A A w ≤ 2*0.226*rect G A B w w := d.coarse top0 d.small

lemma narrow : rect G A B w w ≤ 0.1631*(∑ i ∈ B,w i)^2 := by
  have k := d.flip.first
  rw [rect_sym] at k
  linarith only [d.first,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma refineCut : Local G A B w (rect G A B w w - gap G B B w/2) := by
  apply d.local_cut d.flip.pos rfl
  rw [rect_sym]
  linarith only [d.flip.narrow,sq_nonneg (∑ i ∈ A,w i)]

lemma better (g : Gauge r p) (h : rect G A B w w - gap G B B w/2 ≤ r*(∑ i ∈ B,w i)^2) :
    gap G A A w ≤ 2*p*rect G A B w w :=
  d.upper g d.pos rfl fun _ hi _ hj n => (d.refineCut _ hi _ hj n).trans h

lemma sec : gap G A A w ≤ 2*0.206*rect G A B w w := d.coarse top1 d.narrow

lemma third : gap G A A w ≤ 2*0.17*rect G A B w w := by
  have k := d.flip.sec
  rw [rect_sym] at k
  apply d.better top2
  linarith only [d.sec,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma fourth : gap G A A w ≤ 2*0.162*rect G A B w w := by
  have k := d.flip.third
  rw [rect_sym] at k
  apply d.better top3
  linarith only [d.third,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma strong : Local G A B w (rect G A B w w - 0.64*gap G B B w) := by
  apply d.firm_cut d.flip.pos rfl
  have k := d.fourth
  rw [rect_sym]
  rw [rect_sym] at k
  linarith only [d.flip.fourth,k,d.flip.budget,sq_nonneg (∑ i ∈ A,w i)]

lemma nnB : 0 ≤ gap G B B w :=
  sum_nonneg fun i hi => mul_nonneg (d.pw.nn _ (d.right hi)) (hole_nn (d.pw.nn.mono d.right) i)

lemma final : gap G A A w ≤ 2*0.157*rect G A B w w := by
  apply d.upper top4 d.pos rfl
  intro i hi j hj n
  linarith only [d.strong _ hi _ hj n,d.fourth,d.budget,d.nnB,sq_nonneg (∑ i ∈ B,w i)]

lemma internal : gap G A A w ≤ 0.041*(∑ i ∈ B,w i)^2 := by
  have k := d.flip.final
  rw [rect_sym] at k
  linarith only [d.final,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]

lemma shield (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A) (n : ¬G.link i j) :
    0.843*(holes G A w i*holes G B w i + holes G A w j*holes G B w j) ≤
      (∑ i ∈ X,w i)*(∑ i ∈ B,w i) - (∑ i ∈ B,w i)^2 - gap G X X w/2 := by
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) (d.sum w)
  linarith only [v,gap_id G A B w,d.gap_sum G w,d.strong i hi j hj n,d.final,d.nnB]

lemma plain : Local G A B w (0.106*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.strong _ hi _ hj n,d.final,d.budget,d.nnB,sq_nonneg (∑ i ∈ B,w i)]

lemma high (h : 0.468*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.082*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.468*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma low (h : 0.4617*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.0986*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.4617*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma mid (h : 0.4627*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.096*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.4627*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]

lemma large (h : 1.01 ≤ ∑ i ∈ B,w i) (m : (∑ i ∈ X,w i) ≤ 2.117) :
    Local G A B w (0.1042*(∑ i ∈ B,w i)^2) := by
  have e : 0.0376*(∑ i ∈ B,w i) ≤ (∑ i ∈ B,w i)-0.459*(∑ i ∈ X,w i) := by
    linarith only [h,m]
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,d.dense,pow_le_pow_left₀
    (mul_nonneg (by norm_num) d.pos.le) e 2,sq_nonneg (∑ i ∈ B,w i)]

lemma huge (h : 1.019 ≤ ∑ i ∈ B,w i) (m : (∑ i ∈ X,w i) ≤ 2.117) :
    Local G A B w (0.1033*(∑ i ∈ B,w i)^2) := by
  have e : 0.046*(∑ i ∈ B,w i) ≤ (∑ i ∈ B,w i)-0.459*(∑ i ∈ X,w i) := by
    linarith only [h,m]
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,d.dense,pow_le_pow_left₀
    (mul_nonneg (by norm_num) d.pos.le) e 2,sq_nonneg (∑ i ∈ B,w i)]

end Frame

variable {U : ℝ}

lemma Frame.minimum (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q) :
    0.95+0.09*U ≤ b := by
  have o := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have j := d.internal
  rw [t.mass] at j
  have l := (o.trans (s.downGap G)).trans j
  have u : (1-δ)*(a-1-δ*psi δ T) ≤ 0.041*b^2 :=
    le_trans (le_add_of_nonneg_right s.un)
      ((le_add_of_nonneg_right (reward_nn t G A a T)).trans l)
  by_contra! no
  have ut : U ≤ 0.67 := by linarith only [s.nt,e.ut]
  have b0 : b ≤ 1.011 := by linarith only [ut,no]
  have bg : (1-δ)*0.046 ≤ (1-δ)*(a-1-δ*psi δ T) := by
    apply mul_le_mul_of_nonneg_left _ s.span.md.le
    have h := e.bad
    unfold phi at h
    unfold psi
    linarith only [no,h,mul_nonneg e.pd.le nq,mul_le_mul_of_nonneg_right e.ld t.nt,
      mul_nonneg e.pd.le (sq_nonneg U),mul_nonneg (sq_nonneg δ) t.nt,ut,
      mul_nonneg (mul_nonneg e.pd.le s.nt) t.nt]
  linarith only [bg,u,pow_le_pow_left₀ t.na b0 2,e.ud]

lemma Frame.grow (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (ld : 0.054 ≤ δ) :
    1+0.054*(2.045+U)*U ≤ b+0.0436*b^2 := by
  have o := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have j := d.internal
  rw [t.mass] at j
  have l := (o.trans (s.downGap G)).trans j
  have u : (1-δ)*(a-1-δ*psi δ T) ≤ 0.041*b^2 :=
    le_trans (le_add_of_nonneg_right s.un)
      ((le_add_of_nonneg_right (reward_nn t G A a T)).trans l)
  have k : a-1-δ*psi δ T ≤ 0.0436*b^2 := by
    apply le_of_mul_le_mul_left _ s.span.md
    linarith only [u,mul_le_mul_of_nonneg_right e.ud (sq_nonneg b),sq_nonneg b]
  have v := e.bad
  unfold phi at v
  unfold psi at k
  linarith only [k,v,mul_nonneg e.pd.le nq,mul_le_mul_of_nonneg_right ld t.nt,
    mul_le_mul_of_nonneg_right ld (sq_nonneg U),t.nt,
    mul_le_mul_of_nonneg_right (show 0.054^2 ≤ δ^2 by nlinarith only [ld]) t.nt,
    mul_nonneg (mul_nonneg e.pd.le s.nt) t.nt]

lemma floor1 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.3 ≤ U/b) : 0.994 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]

lemma floor2 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.41 ≤ U/b) : 1.01 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]

lemma floor3 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.465 ≤ U/b) : 1.019 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]

end Sage
end Cutset

end
end Packet617

/- Estimates for weights at a vertex of a maximum cut. -/

namespace Packet617
namespace Cutset.Sage
open Bits
open scoped Classical
noncomputable section

structure Setting where
  r : ℝ
  top : ℝ
  high : ℝ
  low : ℝ
  dmin : ℝ
  dmax : ℝ
  base : ℝ
  k : ℝ
  c : ℝ
  a : ℝ
  b : ℝ

def field0 : Setting := ⟨0.082,0.67,0.664,0,0.04347,0.05883,0.95,13,0.533,1.8,12.05⟩
def field1 : Setting := ⟨0.106,0.536,0.3,0,0.04347,0.05883,0.95,9,0.477,1.284,14.52⟩
def field2 : Setting := ⟨0.0986,0.536,0.537,0.3,0.04347,0.054,0.975,10.5,0.51765,1.451,15.26⟩
def field3 : Setting := ⟨0.096,0.536,0.537,0.3,0.054,0.05883,0.994,10.5,0.504,1.581,14.1⟩
def field4 : Setting := ⟨0.106,0.51,0.41,0.3,0.054,0.05883,0.994,9.5,0.5035,1.362,15.67⟩
def field5 : Setting := ⟨0.1042,0.51,0.465,0.41,0.054,0.05883,1.01,9.5,0.49495,1.452,15.17⟩
def field6 : Setting := ⟨0.1033,0.51,0.501,0.465,0.054,0.05883,1.019,9.5,0.490675,1.516,14.76⟩

namespace Setting

def bend (p : Setting) (s : ℝ) :=
  p.c + p.a*(s-0.5) + p.b*((s-0.5)*(s-0.5)*(s-0.5))

def poly (p : Setting) (d h E s x : ℝ) :=
  (1-d)*(1-d)*(0.79*d*s+0.94*d*h*E+0.79*d*d*(1.7+h)*E+p.k*(1-s)*x*x-
    x*(0.79*d+p.c+p.a*(s-0.5)+p.b*((s-0.5)*(s-0.5)*(s-0.5))))+
    0.85*(1-d)*d*d*(E*E-E)-x*((1-d-d*E)*(1-d-d*E))

def test (d h E s : ℝ) := (1-d)*(s-d*(1+E))-d*h-d*(1-2*d)*h*(1+E)

def den (p : Setting) (d h E : ℝ) := (1-2*d)*(1-d)+d*(p.top-p.base*h)*E

def yes (p : Setting) (d h E s x : ℝ) :=
   0 ≤ p.poly d h E s x ∨ (0 ≤ test d h E s ∧
     0 ≤ p.den d h E * p.poly d h E s x +
         p.base*(1-2*d)*test d h E s*test d h E s)

def Good (p : Setting) :=
  0 < p.k ∧ 0 < p.a ∧ 0 < p.b ∧ 2*p.c=p.k*p.r ∧ p.r ≥ 0 ∧
    0 < p.top-0.95*p.high ∧
    ∀ (d h E s x : ℝ), p.dmin ≤ d → d ≤ p.dmax → p.low ≤ h → h ≤ p.high → 0 ≤ s → s ≤ 1 →
      0 ≤ x → x ≤ 1-s →
       ((E=0 ∨ 1 ≤ E) → E ≤ 12 → p.yes d h E s x) ∧ 0 ≤ p.poly d h 12 s x


def berry00 (B : Block 5) : Bool :=
  let b := 165
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 13
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 1000)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 533
  let a51 := a50.times (IntWord.const 0x2710)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 9
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.bump b 1
  let a61 := a59.times (IntWord.const 20)
  let a62 := a61.bump b 15
  let a63 := a60.plus a62
  let a64 := IntWord.const 241
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x77359400)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 20)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x2540be400)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x1e8480)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry00_ok : Proves 5 0x186a0 berry00 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+13*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.533+1.8*(u 4-0.5)+12.05*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 165
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 13 1 13 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 1000
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 533 1000 0.533 (by norm_num)
  have p51 := p50.scale 0x2710
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.lift 4
  have p61 := p59.scale 20
  have p62 := p61.lift 2
  have p63 := p60.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 241 20 12.05 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x77359400
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 20
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x2540be400
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x1e8480
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry01 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry01_ok : Proves 5 0x186a0 berry01 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry02 (B : Block 5) : Bool :=
  let b := 235
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 19
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x4e20)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x1e8480)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 13
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 1000)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 533
  let a68 := a67.times (IntWord.const 0x2710)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 9
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.bump b 1
  let a78 := a76.times (IntWord.const 20)
  let a79 := a78.bump b 20
  let a80 := a77.plus a79
  let a81 := IntWord.const 241
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 20)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x2540be400)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x1e8480)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x1e8480)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry02_ok : Proves 5 0x186a0 berry02 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.67-0.95*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+13*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.533+1.8*(u 4-0.5)+12.05*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.95*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 235
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x4e20
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x1e8480
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 13 1 13 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 1000
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 533 1000 0.533 (by norm_num)
  have p68 := p67.scale 0x2710
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.lift 4
  have p78 := p76.scale 20
  have p79 := p78.lift 2
  have p80 := p77.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 241 20 12.05 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x77359400
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 20
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x2540be400
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x1e8480
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x1e8480
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check0 (B : Block 5) (n : ℕ) :=
  if n=0 then berry00 B else berry01 B && berry02 B

lemma sound0 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check0 B n = true) : yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check0 at ok
  split at ok
  · exact Or.inl (berry00_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry01_ok u B h a,berry02_ok u B h b⟩

def tree00 : Tree 5 :=
  (Bits.readTree 16 0x4210800028030d40801b0061a80803380927c2c2108420000a00dbbaa006c00f424b000050013fb380002800c350c20000a0030d42006c010360402560124f8a02b80061a82031a00c35030840001400493c610000500124f10036005573584000140155cd400d80055ece0000a01c5e8500005000c35184000140030d4400d8030a20806f80061a86100005000c35180061a8800e801e84ac20000a00186a3000c351001d003d095007f00157b384000140030d4400d8030a20806300061a8406e00124f96108000280061a8c20000a00186a2006c018510508000280061a8c20000a00186a2006c0185104013000927ca02b80030d42031a0027f6708420000a00186a308000280061a8801b0009fd9c00014010360803240124f9403e80061a8404ac0206c0a00186a3000c351001d00c288280061a8c0030d440074030a2080198004fecc03e00061a84000200493eb000c35180061a8800e8009fd9c000140103608025c0061a84000200493ea01e00103604000100186a5029a0030d4509a90030d4109d50061a810a010061a850beb00c35010c1700c3505)

lemma checked00 : tree00.run check0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree01 : Tree 5 :=
  (.fork 4 0xc350
    (.fork 0 0xc350
      (.fork 3 0x9eb10
        (.fork 4 0x61a8
          (.fork 0 0x61a8
            (.fork 3 0x5b8d8
              (.fork 0 0x30d4
                (.fork 4 0x30d4
                  (.fork 1 0x81b0
                    (.fork 3 0x39fbc (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))
                    (.leaf 0))
                  (.fork 1 0x81b0
                    (.fork 3 0x39fbc
                      (.fork 2 0x13fb
                        (.fork 4 0x493e
                          (.fork 0 0x186a
                            (.fork 1 0x40d8
                              (.fork 3 0x2932e (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.fork 1 0x40d8
                            (.fork 3 0x2932e
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 2 0x127b
                                (.fork 4 0x5573
                                  (.fork 0 0x186a (.fork 1 0x206c (.leaf 1) (.leaf 0)) (.leaf 0))
                                  (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                                (.fork 0 0x186a (.fork 4 0x5573 (.leaf 0) (.leaf 1)) (.leaf 0))))
                            (.fork 0 0x186a
                              (.fork 3 0x2932e (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0))
                              (.leaf 0))))
                        (.fork 4 0x493e
                          (.fork 0 0x186a
                            (.fork 1 0x40d8
                              (.fork 3 0x2932e (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.fork 1 0x40d8
                            (.fork 3 0x2932e
                              (.fork 2 0x157b
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))
                                (.fork 4 0x5573
                                  (.fork 0 0x186a (.fork 1 0x206c (.leaf 1) (.leaf 0)) (.leaf 0))
                                  (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                              (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))))
                      (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                    (.fork 3 0x39fbc (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))))
                (.leaf 0))
              (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
            (.leaf 0))
          (.fork 3 0x5b8d8
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 1 0x81b0
                  (.fork 3 0x39fbc
                    (.fork 2 0x13fb
                      (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                      (.fork 4 0x7a12
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                          (.fork 0 0x30d4
                            (.fork 4 0x6ddd
                              (.fork 3 0x2932e (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                              (.leaf 1))
                            (.leaf 0)))
                        (.fork 0 0x30d4 (.leaf 1) (.leaf 1))))
                    (.fork 2 0x13fb
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 1 0x40d8
                            (.fork 3 0x4ac4a (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                          (.leaf 0))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)) (.leaf 0))))
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4
                            (.fork 3 0x4ac4a (.leaf 1) (.leaf 0))
                            (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                          (.fork 0 0x30d4 (.leaf 0) (.leaf 0))))))
                  (.fork 3 0x39fbc
                    (.fork 2 0x13fb
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 1 0xc288
                            (.fork 4 0x6ddd
                              (.fork 0 0x186a (.leaf 0) (.fork 3 0x2932e (.leaf 1) (.leaf 0)))
                              (.leaf 1))
                            (.fork 3 0x2932e (.fork 2 0x127b (.leaf 1) (.fork 0 0x186a (.leaf 0) (.leaf 0))) (.leaf 0)))
                          (.leaf 0))
                        (.fork 1 0xc288
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0)))))
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 3 0x2932e
                            (.fork 0 0x186a (.leaf 0) (.fork 1 0xc288 (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))
                            (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0xc288
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0)))
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))))))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0))))
                (.leaf 0))
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 4 0xaae6
                    (.fork 3 0x39fbc
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                      (.fork 2 0x13fb
                        (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.leaf 0) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0))))))
                    (.leaf 1))
                  (.fork 3 0x39fbc (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.fork 4 0xaae6 (.leaf 0) (.leaf 1)))))
                (.fork 0 0x61a8
                  (.fork 3 0x39fbc
                    (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                    (.fork 0 0x30d4 (.leaf 0) (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0))))
                  (.fork 3 0x39fbc (.leaf 1) (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0))))))
            (.fork 4 0x927c
              (.fork 0 0x61a8 (.fork 0 0x30d4 (.leaf 0) (.leaf 0)) (.leaf 0))
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.fork 4 0xaae6
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                        (.leaf 1))
                      (.fork 1 0x40d8
                        (.fork 4 0xaae6 (.fork 0 0x30d4 (.leaf 0) (.leaf 0)) (.leaf 1))
                        (.leaf 0)))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0)))
                (.fork 0 0x61a8 (.leaf 0) (.leaf 0))))))
        (.fork 0 0x61a8 (.leaf 0) (.leaf 0)))
      (.leaf 0))
    (.fork 3 0x9eb10
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0x5b8d8
            (.fork 0 0x61a8 (.leaf 1) (.leaf 1))
            (.fork 4 0xf424
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))
                  (.fork 3 0x7d1f4
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.fork 4 0xdbba (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0xdbba (.leaf 0) (.fork 1 0x40d8 (.leaf 1) (.leaf 0))))))
                (.fork 0 0x61a8
                  (.leaf 0)
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.fork 4 0xdbba (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1)))
                    (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0)))))))
          (.fork 3 0x5b8d8
            (.leaf 1)
            (.fork 4 0xf424
              (.fork 0 0x124f8
                (.fork 4 0xdbba
                  (.leaf 0)
                  (.fork 1 0x81b0
                    (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0)))
                    (.fork 3 0x7d1f4 (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))))
                (.leaf 0))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 0 0x124f8
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.fork 1 0xc288 (.leaf 1) (.fork 3 0x6c566 (.leaf 1) (.leaf 0)))
                        (.leaf 1)))
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0x10c8e (.leaf 0) (.fork 1 0xc288 (.leaf 1) (.leaf 0)))))
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1)))
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0xc288
                          (.leaf 1)
                          (.fork 0 0x155cc
                            (.leaf 0)
                            (.fork 3 0x8de82 (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0))))))))))))
        (.fork 4 0x155cc
          (.fork 0 0xc350
            (.fork 3 0x5b8d8
              (.leaf 1)
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0)))))
            (.fork 3 0x5b8d8
              (.fork 0 0x124f8
                (.leaf 1)
                (.fork 4 0x13d62 (.fork 3 0x39fbc (.leaf 1) (.leaf 1)) (.leaf 1)))
              (.fork 4 0x13d62
                (.fork 3 0x7d1f4
                  (.leaf 1)
                  (.fork 1 0x81b0
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0xc288
                        (.leaf 1)
                        (.fork 3 0x8de82 (.leaf 1) (.fork 0 0x124f8 (.leaf 0) (.fork 2 0x157b (.leaf 1) (.leaf 0))))))))
                (.leaf 1))))
          (.leaf 1)))
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 1 0x81b0
              (.fork 0 0x61a8
                (.leaf 0)
                (.fork 4 0xf424
                  (.fork 0 0x927c (.leaf 0) (.leaf 0))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb (.leaf 1) (.fork 1 0x40d8 (.leaf 1) (.leaf 0)))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))))
              (.leaf 0))
            (.leaf 0))
          (.fork 4 0xf424
            (.leaf 0)
            (.fork 3 0xe1d48
              (.fork 1 0x81b0
                (.fork 0 0x124f8
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 2 0x13fb
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xd10ba (.leaf 1) (.leaf 0)))
                        (.fork 0 0x155cc (.leaf 0) (.leaf 0))))))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 1 0xc288 (.fork 3 0xaf79e (.leaf 1) (.leaf 0)) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0)))
              (.fork 1 0x81b0
                (.fork 0 0x124f8
                  (.leaf 0)
                  (.fork 3 0x103664
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.fork 3 0xf29d6 (.leaf 1) (.leaf 0)) (.leaf 0)))
                      (.leaf 0))
                    (.leaf 0)))
                (.leaf 0)))))
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 1 0x81b0
              (.fork 4 0x155cc
                (.fork 0 0x61a8
                  (.leaf 0)
                  (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0))))
                (.leaf 1))
              (.leaf 0))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 1 0x81b0
                (.fork 4 0x13d62
                  (.fork 3 0xc042c
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0x40d8
                        (.leaf 1)
                        (.fork 0 0x124f8
                          (.leaf 0)
                          (.fork 0 0x155cc
                            (.leaf 0)
                            (.fork 3 0xd10ba (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))))))
                  (.leaf 1))
                (.fork 0 0x124f8
                  (.fork 3 0xc042c (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.fork 4 0x13d62
                        (.fork 1 0xc288
                          (.leaf 1)
                          (.fork 3 0xaf79e (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))))
                        (.leaf 1))
                      (.fork 1 0xc288 (.fork 3 0xaf79e (.leaf 1) (.leaf 0)) (.leaf 0)))
                    (.fork 2 0x13fb (.fork 1 0xc288 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 4 0x16e36
                  (.fork 0 0x124f8
                    (.fork 3 0xc042c (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))
                    (.fork 3 0xc042c
                      (.fork 2 0x13fb (.leaf 1) (.fork 1 0xc288 (.leaf 1) (.leaf 0)))
                      (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0))))
                  (.leaf 0))))
            (.fork 1 0x81b0
              (.fork 4 0x155cc
                (.fork 0 0x124f8
                  (.fork 3 0x103664 (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.fork 3 0x103664
                    (.fork 2 0x13fb
                      (.fork 4 0x13d62 (.fork 1 0x40d8 (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))) (.leaf 1))
                      (.fork 4 0x13d62 (.leaf 0) (.fork 1 0x40d8 (.leaf 1) (.leaf 0))))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))))
                (.fork 2 0x13fb
                  (.fork 3 0x103664 (.leaf 1) (.fork 1 0x40d8 (.leaf 1) (.leaf 0)))
                  (.leaf 0)))
              (.leaf 0)))))))

lemma checked01 : tree01.run check0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree02 : Tree 5 :=
  (Bits.readTree 3 0x4055731400020249f0a000100c3505)

lemma checked02 : tree02.run (fun B _ => berry00 B) ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good0 : Good field0 := by
  refine ⟨by norm_num [field0],by norm_num [field0],by norm_num [field0],by norm_num [field0],
    by norm_num [field0],by norm_num [field0],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field0] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound0 _ ok checked00
    have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound0 _ ok checked01
  have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry00 B) (fun u B _ h => berry00_ok u B h) _ ok checked02


def berry10 (B : Block 5) : Bool :=
  let b := 166
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 9
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 1000)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 477
  let a51 := a50.times (IntWord.const 0x2710)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 321
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 363
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x1dcd6500)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 25)
  let a76 := a75.bump b 1
  let a77 := a74.bump b 150
  let a78 := a77.bump b 75
  let a79 := a78.bump b 15
  let a80 := a79.bump b 5
  let a81 := a76.minus a80
  let a82 := a5.times a81
  let a83 := IntWord.const 17
  let a84 := a83.times a4
  let a85 := a84.times a1
  let a86 := a85.times a1
  let a87 := a14.times a14
  let a88 := a14.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 5
  let a90 := a87.minus a89
  let a91 := a86.times a90
  let a92 := a82.bump b 5
  let a93 := a91.times (IntWord.const 0x2e90edd00)
  let a94 := a93.bump b 150
  let a95 := a94.bump b 150
  let a96 := a95.bump b 75
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a92.plus a101
  let a103 := a1.times a14
  let a104 := a4.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a105.minus a103
  let a107 := a106.times a106
  let a108 := a37.times a107
  let a109 := a108.times (IntWord.const 0x2625a0)
  let a110 := a109.bump b 150
  let a111 := a110.bump b 75
  let a112 := a111.bump b 15
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a102.minus a116
  IntWord.pass b 450 a117

lemma berry10_ok : Proves 5 0x186a0 berry10 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.477+1.284*(u 4-0.5)+14.52*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 166
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 9 1 9 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 1000
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 477 1000 0.477 (by norm_num)
  have p51 := p50.scale 0x2710
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 321 250 1.284 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 363 25 14.52 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x1dcd6500
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 25
  have p76 := p75.lift 4
  have p77 := p74.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.lift 3
  have p81 := p76.sub p80 (by decide +kernel)
  have p82 := p5.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p84 := p83.mul p4
  have p85 := p84.mul p1
  have p86 := p85.mul p1
  have p87 := p14.mul p14
  have p88 := p14.scale 0x186a0
  have p89 := p88.lift 3
  have p90 := p87.sub p89 (by decide +kernel)
  have p91 := p86.mul p90
  have p92 := p82.lift 3
  have p93 := p91.scale 0x2e90edd00
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p92.add p101 (by decide +kernel)
  have p103 := p1.mul p14
  have p104 := p4.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p106.mul p106
  have p108 := p37.mul p107
  have p109 := p108.scale 0x2625a0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p102.sub p116 (by decide +kernel)
  refine p117.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry11 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry11_ok : Proves 5 0x186a0 berry11 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry12 (B : Block 5) : Bool :=
  let b := 235
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 19
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x3e80)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x1e8480)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 9
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 1000)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 477
  let a68 := a67.times (IntWord.const 0x2710)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 321
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 363
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x1dcd6500)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 25)
  let a93 := a92.bump b 1
  let a94 := a91.bump b 420
  let a95 := a94.bump b 140
  let a96 := a95.bump b 20
  let a97 := a96.bump b 5
  let a98 := a93.minus a97
  let a99 := a24.times a98
  let a100 := IntWord.const 17
  let a101 := a100.times a7
  let a102 := a101.times a2
  let a103 := a102.times a2
  let a104 := a17.times a17
  let a105 := a17.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a104.minus a106
  let a108 := a103.times a107
  let a109 := a99.bump b 5
  let a110 := a108.times (IntWord.const 0x2e90edd00)
  let a111 := a110.bump b 420
  let a112 := a111.bump b 420
  let a113 := a112.bump b 140
  let a114 := a113.bump b 20
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a109.plus a118
  let a120 := a2.times a17
  let a121 := a7.times (IntWord.const 0x186a0)
  let a122 := a121.bump b 5
  let a123 := a122.minus a120
  let a124 := a123.times a123
  let a125 := a54.times a124
  let a126 := a125.times (IntWord.const 0x2625a0)
  let a127 := a126.bump b 420
  let a128 := a127.bump b 140
  let a129 := a128.bump b 20
  let a130 := a129.bump b 20
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a119.minus a133
  let a135 := a23.times a134
  let a136 := a10.times a6
  let a137 := a4.bump b 5
  let a138 := a137.plus a17
  let a139 := a2.times a138
  let a140 := a27.times (IntWord.const 0x186a0)
  let a141 := a140.bump b 20
  let a142 := a141.bump b 5
  let a143 := a139.bump b 1
  let a144 := a142.minus a143
  let a145 := a7.times a144
  let a146 := a2.times a11
  let a147 := a145.bump b 140
  let a148 := a146.times (IntWord.const 0x186a0)
  let a149 := a148.bump b 20
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a147.minus a151
  let a153 := a2.times a6
  let a154 := a153.times a11
  let a155 := a154.times a138
  let a156 := a152.times (IntWord.const 0x186a0)
  let a157 := a155.bump b 1
  let a158 := a156.minus a157
  let a159 := a136.times a158
  let a160 := a159.times a158
  let a161 := a160.times (IntWord.const 0x2625a0)
  let a162 := a161.bump b 420
  let a163 := a162.bump b 420
  let a164 := a163.bump b 20
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a135.plus a167
  IntWord.pass b 0x4ec a168

lemma berry12_ok : Proves 5 0x186a0 berry12 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.95*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.477+1.284*(u 4-0.5)+14.52*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.95*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 235
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x3e80
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x1e8480
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 9 1 9 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 1000
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 477 1000 0.477 (by norm_num)
  have p68 := p67.scale 0x2710
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 321 250 1.284 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 363 25 14.52 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x1dcd6500
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 25
  have p93 := p92.lift 4
  have p94 := p91.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := p24.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p101 := p100.mul p7
  have p102 := p101.mul p2
  have p103 := p102.mul p2
  have p104 := p17.mul p17
  have p105 := p17.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p104.sub p106 (by decide +kernel)
  have p108 := p103.mul p107
  have p109 := p99.lift 3
  have p110 := p108.scale 0x2e90edd00
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p109.add p118 (by decide +kernel)
  have p120 := p2.mul p17
  have p121 := p7.scale 0x186a0
  have p122 := p121.lift 3
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := p123.mul p123
  have p125 := p54.mul p124
  have p126 := p125.scale 0x2625a0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.lift 2
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p119.sub p133 (by decide +kernel)
  have p135 := p23.mul p134
  have p136 := p10.mul p6
  have p137 := p4.lift 3
  have p138 := p137.add p17 (by decide +kernel)
  have p139 := p2.mul p138
  have p140 := p27.scale 0x186a0
  have p141 := p140.lift 2
  have p142 := p141.lift 3
  have p143 := p139.lift 4
  have p144 := p142.sub p143 (by decide +kernel)
  have p145 := p7.mul p144
  have p146 := p2.mul p11
  have p147 := p145.lift 1
  have p148 := p146.scale 0x186a0
  have p149 := p148.lift 2
  have p150 := p149.lift 3
  have p151 := p150.lift 4
  have p152 := p147.sub p151 (by decide +kernel)
  have p153 := p2.mul p6
  have p154 := p153.mul p11
  have p155 := p154.mul p138
  have p156 := p152.scale 0x186a0
  have p157 := p155.lift 4
  have p158 := p156.sub p157 (by decide +kernel)
  have p159 := p136.mul p158
  have p160 := p159.mul p158
  have p161 := p160.scale 0x2625a0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 2
  have p165 := p164.lift 3
  have p166 := p165.lift 4
  have p167 := p166.lift 4
  have p168 := p135.add p167 (by decide +kernel)
  refine p168.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check1 (B : Block 5) (n : ℕ) :=
  if n=0 then berry10 B else berry11 B && berry12 B

lemma sound1 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check1 B n = true) : yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check1 at ok
  split at ok
  · exact Or.inl (berry10_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry11_ok u B h a,berry12_ok u B h b⟩

def tree10 : Tree 5 :=
  (Bits.readTree 16 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c60000a00753050000500186a100980030d4100c9007a125842108000280124f8c0001400ea60a0000a0030d42013000dbbaa019200f424a01f40061a8202560027f6605040124f8a05c800c3502062a0186a0308420000a003d083080002800f420801b002ab9ac00014019a28a0000a00afc850000500157b3012b00249f180002801d4c14000140061a86108000280061a8c20000a007a12a006c007530401300030d42019200927cb08000280124f8c0001400ea60a0000a0030d43084000140030d460000a007530400ce0030d42013000927ca02b80027f6608760061a83000c35180061a8800e8009fd9c0001400ea608025c0061a84000200493ea01e00061a82000100186a501490030d4505e10061a81060d00c350106390061a8509ab00c3505)

lemma checked10 : tree10.run check1 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree11 : Tree 5 :=
  (.fork 4 0xc350
    (.fork 3 0x9eb10
      (.fork 4 0x61a8
        (.fork 0 0xc350
          (.fork 0 0x61a8
            (.fork 3 0x5b8d8
              (.fork 4 0x30d4
                (.fork 3 0x39fbc
                  (.fork 4 0x186a (.leaf 0) (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0)))
                  (.leaf 0))
                (.fork 3 0x39fbc
                  (.fork 2 0x13fb
                    (.fork 4 0x493e
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 2 0x127b
                              (.fork 4 0x3d09
                                (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x3d09
                                (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                  (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))))
                            (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0)))
                          (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                        (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 0 0x186a (.leaf 1) (.leaf 1))
                            (.fork 2 0x127b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 3 0x31975 (.leaf 1) (.leaf 0))
                                  (.fork 3 0x31975 (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))))
                          (.fork 3 0x2932e
                            (.fork 2 0x127b
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0))
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                            (.fork 0 0x186a
                              (.leaf 0)
                              (.fork 2 0x127b
                                (.fork 4 0x5573 (.leaf 0) (.fork 1 0x57e4 (.leaf 1) (.leaf 0)))
                                (.leaf 0)))))
                        (.fork 4 0x5573
                          (.leaf 0)
                          (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x2932e (.leaf 1) (.leaf 0))))))
                    (.fork 4 0x493e
                      (.fork 0 0x30d4
                        (.fork 0 0x186a
                          (.fork 1 0x3a98
                            (.fork 3 0x2932e
                              (.fork 1 0x1d4c
                                (.fork 0 0xc35
                                  (.leaf 0)
                                  (.fork 2 0x157b
                                    (.fork 4 0x3d09 (.leaf 0) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                    (.leaf 0)))
                                (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.leaf 0))
                        (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 2 0x157b
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0))))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                            (.fork 2 0x157b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.leaf 0))
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x31975 (.leaf 1) (.leaf 0)))))
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))))))
                          (.fork 3 0x2932e
                            (.fork 2 0x157b
                              (.fork 4 0x5573 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0))
                                  (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0))))
                        (.fork 3 0x2932e
                          (.fork 4 0x5573 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0))))
                          (.leaf 0)))))
                  (.fork 0 0x30d4
                    (.fork 2 0x13fb
                      (.fork 4 0x493e
                        (.fork 0 0x186a (.leaf 0) (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 2 0x127b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))))
                              (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                          (.fork 0 0x186a (.leaf 0) (.leaf 0))))
                      (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                    (.leaf 0))))
              (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
            (.leaf 0))
          (.leaf 0))
        (.fork 0 0xc350
          (.fork 3 0x5b8d8
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 3 0x39fbc
                  (.fork 2 0x13fb
                    (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 0 0x186a (.leaf 1) (.leaf 1))
                          (.fork 4 0x6ddd
                            (.fork 3 0x2932e
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 0 0x186a (.leaf 0) (.fork 3 0x31975 (.leaf 1) (.leaf 0))))
                            (.leaf 1)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x2932e (.leaf 1) (.fork 4 0x6ddd (.leaf 0) (.leaf 1)))))
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))))
                  (.fork 2 0x13fb
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 0 0x186a (.leaf 1) (.leaf 1))
                            (.fork 0 0x186a
                              (.leaf 0)
                              (.fork 1 0x1d4c (.fork 2 0x127b (.leaf 1) (.fork 4 0x6ddd (.leaf 0) (.leaf 1))) (.leaf 0))))
                          (.fork 3 0x4ac4a (.fork 2 0x127b (.fork 1 0x57e4 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x127b (.fork 4 0x6ddd (.leaf 0) (.leaf 1)) (.leaf 0)))
                          (.fork 3 0x4ac4a (.fork 2 0x127b (.fork 4 0x6ddd (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))))))
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 2 0x157b
                              (.fork 4 0x6ddd (.fork 0 0x186a (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))) (.leaf 1))
                              (.fork 0 0x186a (.leaf 0) (.fork 4 0x6ddd (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))))
                            (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.fork 4 0x6ddd (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))) (.leaf 0))
                          (.leaf 0)))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0)))
                          (.fork 3 0x4ac4a (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 4 0x8647 (.leaf 0) (.leaf 1)))
                          (.fork 3 0x4ac4a (.fork 4 0x8647 (.leaf 0) (.leaf 1)) (.leaf 0)))))))
                (.fork 4 0x7a12
                  (.leaf 0)
                  (.fork 3 0x39fbc
                    (.leaf 1)
                    (.fork 0 0x927c
                      (.fork 1 0x3a98 (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)) (.leaf 0))
                      (.leaf 0)))))
              (.fork 0 0x61a8
                (.fork 4 0xaae6
                  (.fork 3 0x39fbc
                    (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                    (.fork 2 0x13fb
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0)))))))
                  (.leaf 1))
                (.fork 3 0x39fbc
                  (.leaf 1)
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 4 0xaae6
                      (.fork 0 0x927c
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.leaf 0))
                      (.leaf 1))))))
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4 (.leaf 0) (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x6c566 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x6c566 (.fork 4 0x8647 (.leaf 0) (.leaf 1)) (.leaf 0))
                          (.leaf 0))))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                  (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                (.leaf 0))
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.leaf 0))
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x6c566 (.leaf 1) (.leaf 0))))
                      (.leaf 1))
                    (.fork 0 0x30d4
                      (.leaf 0)
                      (.fork 1 0x3a98 (.fork 3 0x6c566 (.leaf 1) (.leaf 0)) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 0 0x30d4
                      (.leaf 0)
                      (.fork 4 0xaae6
                        (.leaf 0)
                        (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))))
                    (.leaf 0)))
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6 (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 4 0xaae6 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6
                      (.leaf 0)
                      (.fork 0 0x927c
                        (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))
                        (.leaf 0)))
                    (.leaf 0))))))
          (.fork 3 0x5b8d8
            (.fork 4 0x927c (.leaf 0) (.fork 4 0xaae6 (.leaf 0) (.leaf 1)))
            (.leaf 0))))
      (.fork 0 0xc350 (.fork 0 0x61a8 (.leaf 0) (.leaf 0)) (.leaf 0)))
    (.fork 3 0x9eb10
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 4 0xf424
            (.fork 3 0x5b8d8
              (.fork 0 0x61a8 (.leaf 1) (.leaf 1))
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)))
                (.fork 3 0x7d1f4
                  (.leaf 1)
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))))))
            (.leaf 1))
          (.fork 3 0x5b8d8
            (.fork 3 0x39fbc (.leaf 1) (.leaf 1))
            (.fork 3 0x7d1f4
              (.leaf 1)
              (.fork 4 0xf424
                (.fork 0 0x124f8
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb (.fork 4 0xdbba (.leaf 0) (.leaf 1)) (.leaf 0)))
                (.leaf 1)))))
        (.fork 0 0xc350
          (.leaf 1)
          (.fork 4 0x155cc
            (.fork 0 0x124f8
              (.leaf 1)
              (.fork 3 0x5b8d8
                (.fork 3 0x39fbc (.leaf 1) (.fork 4 0x13d62 (.leaf 1) (.leaf 1)))
                (.fork 4 0x13d62
                  (.fork 0 0x155cc
                    (.leaf 1)
                    (.fork 3 0x7d1f4
                      (.fork 4 0x1312d (.leaf 1) (.leaf 1))
                      (.fork 1 0x3a98 (.fork 4 0x1312d (.fork 2 0x13fb (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1))))
                  (.leaf 1))))
            (.leaf 1))))
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 0 0x61a8
              (.leaf 0)
              (.fork 4 0xf424
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb (.leaf 1) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                  (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)))))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0xf424
              (.fork 0 0x124f8
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.leaf 0))
              (.fork 0 0x124f8
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 3 0xd10ba (.leaf 1) (.leaf 0))))
                    (.leaf 0)))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 3 0xaf79e (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0))))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 4 0x118c3 (.leaf 0) (.leaf 1))))
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 1 0x3a98 (.fork 3 0xd10ba (.leaf 1) (.leaf 0)) (.leaf 0)))))))
            (.fork 4 0xf424
              (.leaf 0)
              (.fork 3 0x103664
                (.fork 2 0x13fb
                  (.fork 4 0x10c8e (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                  (.leaf 0))
                (.leaf 0)))))
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 0 0x61a8
                (.leaf 0)
                (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0))))
              (.leaf 1))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 4 0x13d62
                (.fork 0 0x124f8
                  (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 3 0xc042c
                    (.fork 4 0x1312d (.leaf 1) (.leaf 1))
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0x3a98 (.leaf 1) (.fork 3 0xd10ba (.leaf 1) (.leaf 0))))))
                (.leaf 1))
              (.leaf 1))
            (.fork 4 0x155cc
              (.fork 0 0x124f8
                (.fork 3 0x103664 (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                (.fork 3 0x103664
                  (.fork 2 0x13fb
                    (.fork 4 0x13d62
                      (.fork 1 0x3a98 (.leaf 1) (.fork 3 0xf29d6 (.leaf 1) (.leaf 0)))
                      (.leaf 1))
                    (.fork 4 0x13d62 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98 (.fork 3 0x1142f2 (.leaf 1) (.leaf 0)) (.leaf 0))
                    (.leaf 0))))
              (.fork 2 0x13fb (.leaf 1) (.leaf 0))))))))

lemma checked11 : tree11.run check1 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree12 : Tree 5 :=
  (Bits.readTree 2 0x20249f0a000100c3505)

lemma checked12 : tree12.run (fun B _ => berry10 B) ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good1 : Good field1 := by
  refine ⟨by norm_num [field1],by norm_num [field1],by norm_num [field1],by norm_num [field1],
    by norm_num [field1],by norm_num [field1],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field1] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound1 _ ok checked10
    have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound1 _ ok checked11
  have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry10 B) (fun u B _ h => berry10_ok u B h) _ ok checked12


def berry20 (B : Block 5) : Bool :=
  let b := 167
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 21
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x2871
  let a51 := a50.times (IntWord.const 500)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 0x5ab
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 10)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 763
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x1dcd6500)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 25)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x5d21dba00)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x4c4b40)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry20_ok : Proves 5 0x186a0 berry20 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.51765+1.451*(u 4-0.5)+15.26*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 167
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x2871 0x4e20 0.51765 (by norm_num)
  have p51 := p50.scale 500
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ab 1000 1.451 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 10
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 763 50 15.26 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x1dcd6500
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 25
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x5d21dba00
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x4c4b40
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry21 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry21_ok : Proves 5 0x186a0 berry21 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry22 (B : Block 5) : Bool :=
  let b := 237
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 39
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x7d00)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x3d0900)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 21
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x2871
  let a68 := a67.times (IntWord.const 500)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 0x5ab
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 10)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 763
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x1dcd6500)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 25)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x5d21dba00)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x4c4b40)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x4c4b40)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry22_ok : Proves 5 0x186a0 berry22 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.975*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.51765+1.451*(u 4-0.5)+15.26*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.975*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 237
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 39 40 0.975 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x7d00
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x3d0900
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x2871 0x4e20 0.51765 (by norm_num)
  have p68 := p67.scale 500
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ab 1000 1.451 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 10
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 763 50 15.26 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x1dcd6500
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 25
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x5d21dba00
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x4c4b40
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x4c4b40
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check2 (B : Block 5) (n : ℕ) :=
  if n=0 then berry20 B else berry21 B && berry22 B

lemma sound2 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check2 B n = true) : yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check2 at ok
  split at ok
  · exact Or.inl (berry20_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry21_ok u B h a,berry22_ok u B h b⟩

def tree20 : Tree 5 :=
  (Bits.readTree 14 0x108420000a00c3502006c0186a0200ce0249f0b08420000a0061a8308420000a00493e308000280124f8801b0009849c00014028de8a0000a0030d4201f400f424a02560061a8202b80124f8a037c00c350203de0186a0308420000a003d083000050014103006700249f180002800c350c2100005000c351003600186a1006700557358420000a00186a2006c0030d4200ce0146f4508000280124f8c000140061a86108000280061a8801b000c3508033802ab9ac20000a0030d42006c0146f4402b80026127084000140030d46100005000c35100360013093009800186a100c900493e5046c0030d4180061a8c0030d440074004c24c01980061a84000200493ea017e0061a82000100186a501180030d4505e10061a81060d00c350106390061a85088500c3505)

lemma checked20 : tree20.run check2 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree21 : Tree 5 :=
  (Bits.readTree 15 0x80aae62c20000a00261270000500a37a28000286885d2003100098498047009eb12c20000a0146f45000050af79e48000280098498049809eb1280620602162420000a15ef3c90000500130930062013d62500930c042c400bf0124f8102c60155cc502f70e1d48400008061a80c00014028de8800c42bde79000020249f0300005001309300008086472807406021620000403d09140504387521000020186a0203340249f0b08420000a0fa3e88006c027ac4b0840001412b129000d804f58960000a073f78801300b71b09000050124f81015c0155cc5800028061a80c20000a11bd0490000500130930062010c8e58000283e8fa240000201b774a00640fa3e8800bc01e848b08000281cfde2001b02dc6c2420000a0026126006202191ca00010061a818000283e8fa2420000a0026126006201b774a00c40fa3e8900000806ddd2801903e8fa2002f0030d40808c007a122c20000a00c3502006c0b71b0804cc0186a0208840249f0a0c5813d620900c35018000281cfde2000040249f14017816e361200c3503080002825625200188055732c000140e7ef1210000504ac4a4800028256252001880186a0c20000a0061a82006c073f78801e00155cca024200c350300000803d092801901cfde2400c35061000050030d41800028149972420000a0030d42006c05265c90800c350c20000a0030d42006c05265c800fe00dbbaa01600026126027c0061a82033600f424a03fa073f788048c00c350205a00124f8a09b80b71b080a4a0186a0300000802ab9a80190051bd1002f014997200450009849800040124f9400020030d420220073f78802780061a8200010030d45019505b8d8401c10061a8101ed00c350102190061a85082009eb104086900c3505)

lemma checked21 : tree21.run check2 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree22 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked22 : tree22.run (fun B _ => berry20 B) ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good2 : Good field2 := by
  refine ⟨by norm_num [field2],by norm_num [field2],by norm_num [field2],by norm_num [field2],
    by norm_num [field2],by norm_num [field2],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field2] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound2 _ ok checked20
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound2 _ ok checked21
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry20 B) (fun u B _ h => berry20_ok u B h) _ ok checked22


def berry30 (B : Block 5) : Bool :=
  let b := 164
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 21
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 63
  let a51 := a50.times (IntWord.const 0x13880)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 0x62d
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 10)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 141
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x5f5e100)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 5)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x12a05f200)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0xf4240)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry30_ok : Proves 5 0x186a0 berry30 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.504+1.581*(u 4-0.5)+14.1*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 164
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 63 125 0.504 (by norm_num)
  have p51 := p50.scale 0x13880
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x62d 1000 1.581 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 10
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 141 10 14.1 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x5f5e100
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 5
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x12a05f200
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0xf4240
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry31 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry31_ok : Proves 5 0x186a0 berry31 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry32 (B : Block 5) : Bool :=
  let b := 238
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 497
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x61a80)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x2faf080)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 21
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 63
  let a68 := a67.times (IntWord.const 0x13880)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 0x62d
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 10)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 141
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x5f5e100)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 5)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x12a05f200)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0xf4240)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0xf4240)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry32_ok : Proves 5 0x186a0 berry32 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.994*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.504+1.581*(u 4-0.5)+14.1*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.994*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 238
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 497 500 0.994 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x61a80
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x2faf080
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 63 125 0.504 (by norm_num)
  have p68 := p67.scale 0x13880
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x62d 1000 1.581 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 10
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 141 10 14.1 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x5f5e100
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 5
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x12a05f200
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0xf4240
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0xf4240
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check3 (B : Block 5) (n : ℕ) :=
  if n=0 then berry30 B else berry31 B && berry32 B

lemma sound3 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check3 B n = true) : yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check3 at ok
  split at ok
  · exact Or.inl (berry30_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry31_ok u B h a,berry32_ok u B h b⟩

def tree30 : Tree 5 :=
  (Bits.readTree 12 0x21084000140186a0400d8030d404019c0493e1610840001400c350610840001400927c60000a0030d4200ce00f424a01300061a8201920124f8a025600c350202b80186a0308420000a003d082006c00493e30000500186a18420000a00186a2006c0030d4200ce00aae6b084000140030d4400d80061a84019c028de8a108000280061a8801b000c350803380249f2812880186a0c0030d4400740061a84000200493ea00ec0061a82000100186a500cf0030d45037d0061a8103a900c350103d50061a85058e00c3505)

lemma checked30 : tree30.run check3 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree31 : Tree 5 :=
  (Bits.readTree 13 0x8400014028de8800c42bde7900174055731402383010b1000020249f0201ce1c3a908000100c3501000080927c2c2100005013d6258420000a095894900005039fbc40067013d625009805b8d848000280927c0809580aae62c00014030d4060000a0146f450000508de82400008086472c000141f47d10000201e848b08000281cfde2001b02dc6c24000141f47d10000201e848a00010061a8184000140186a0400d816e361003b4030d40409a00493e14108427ac41200c35030000504ac4a400008055732c000140e7ef120000a0958948000100aae65000080186a0c20000a0061a82006c073f78801da00c35030030d41800028051bd14000140a4cb920000a05265c800620061a830000500a37a2003102932e480002810673a400014028de8801880a4cb90023800c3504045c01e849408080e7ef10092c0186a0409dc0249f14112c16e36120030d42003a0061a820092073f78800ea00c350200010030d4500ce05b8d8400fa0061a8505ba09eb10405e600c3501061200c3505)

lemma checked31 : tree31.run check3 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree32 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked32 : tree32.run (fun B _ => berry30 B) ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good3 : Good field3 := by
  refine ⟨by norm_num [field3],by norm_num [field3],by norm_num [field3],by norm_num [field3],
    by norm_num [field3],by norm_num [field3],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field3] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound3 _ ok checked30
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound3 _ ok checked31
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry30 B) (fun u B _ h => berry30_ok u B h) _ ok checked32


def berry40 (B : Block 5) : Bool :=
  let b := 168
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x3ef
  let a51 := a50.times (IntWord.const 0x1388)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 681
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 0x61f
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x77359400)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 50)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0xba43b7400)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x989680)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry40_ok : Proves 5 0x186a0 berry40 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.5035+1.362*(u 4-0.5)+15.67*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 168
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x3ef 0x7d0 0.5035 (by norm_num)
  have p51 := p50.scale 0x1388
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 681 500 1.362 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 0x61f 100 15.67 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x77359400
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 50
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0xba43b7400
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x989680
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry41 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry41_ok : Proves 5 0x186a0 berry41 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry42 (B : Block 5) : Bool :=
  let b := 242
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 497
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x7a120)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x2faf080)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x3ef
  let a68 := a67.times (IntWord.const 0x1388)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 681
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 0x61f
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 50)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0xba43b7400)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x989680)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x989680)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry42_ok : Proves 5 0x186a0 berry42 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-0.994*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.5035+1.362*(u 4-0.5)+15.67*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.994*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 242
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 497 500 0.994 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x7a120
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x2faf080
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x3ef 0x7d0 0.5035 (by norm_num)
  have p68 := p67.scale 0x1388
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 681 500 1.362 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 0x61f 100 15.67 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x77359400
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 50
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0xba43b7400
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x989680
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x989680
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check4 (B : Block 5) (n : ℕ) :=
  if n=0 then berry40 B else berry41 B && berry42 B

lemma sound4 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check4 B n = true) : yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check4 at ok
  split at ok
  · exact Or.inl (berry40_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry41_ok u B h a,berry42_ok u B h b⟩

def tree40 : Tree 5 :=
  (Bits.readTree 13 0x21084000140186a0400d8030d404019c0493e1610840001400c35061000050030d418420000a00dbbab0000500249f180002800c350804c00186a08064803d092809580493e280c68030d4080df0061a80c21080002800f420801b00124f8c000140061a861080002800f420801b00124f8c00014013d6160000a011558508000280061a8801b000c3508095802ab9ac2100005000c351003600186a1006700493e502820030d4180000400aae5400c80061a84000200493ea01160061a82000100186a500e40030d4503c30061a8103ef00c3501041b0061a85063600c3505)

lemma checked40 : tree40.run check4 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree41 : Tree 5 :=
  (Bits.readTree 12 0x8000286021620018870ea4200004030d40400020249f0b0840001404f589610840001412b129000d804c4b560000a02ab9820130027ac4b00005039fbc400fa05b8d848000280927c080c680aae62c00014030d40600001010c8e58000283e8fa240000201b774a00640fa3e8800bc0249f02011401e848b08000281cfde2001b02dc6c2420000100dbba5003200f4245006307d1f4400008030d40c20000a00c3502006c0b71b08023c0186a02058a0249f0a09c013d620900c35018000281cfde2000040249f14017816e361200c3503000008055732c000140e7ef1210030d41840001400c350400d80e7ef1001fc02ab99402c00186a0600001007a1250032039fbc480186a0c20000a0061a830000502932e484000140061a8400d80a4cb90018800c350402fc01e849404840e7ef1005a80186a0407d00249f140d7c16e36100ea0030d4060030d42003a073f78800920061a8200ea00c350200010030d4500ce05b8d8400fa00c350101260061a8505b009eb10405f900c3505)

lemma checked41 : tree41.run check4 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree42 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked42 : tree42.run (fun B _ => berry40 B) ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good4 : Good field4 := by
  refine ⟨by norm_num [field4],by norm_num [field4],by norm_num [field4],by norm_num [field4],
    by norm_num [field4],by norm_num [field4],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field4] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound4 _ ok checked40
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound4 _ ok checked41
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry40 B) (fun u B _ h => berry40_ok u B h) _ ok checked42


def berry50 (B : Block 5) : Bool :=
  let b := 168
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x26ab
  let a51 := a50.times (IntWord.const 500)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 363
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 0x5ed
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x77359400)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 50)
  let a76 := a75.bump b 1
  let a77 := a74.bump b 150
  let a78 := a77.bump b 75
  let a79 := a78.bump b 15
  let a80 := a79.bump b 5
  let a81 := a76.minus a80
  let a82 := a5.times a81
  let a83 := IntWord.const 17
  let a84 := a83.times a4
  let a85 := a84.times a1
  let a86 := a85.times a1
  let a87 := a14.times a14
  let a88 := a14.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 5
  let a90 := a87.minus a89
  let a91 := a86.times a90
  let a92 := a82.bump b 5
  let a93 := a91.times (IntWord.const 0xba43b7400)
  let a94 := a93.bump b 150
  let a95 := a94.bump b 150
  let a96 := a95.bump b 75
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a92.plus a101
  let a103 := a1.times a14
  let a104 := a4.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a105.minus a103
  let a107 := a106.times a106
  let a108 := a37.times a107
  let a109 := a108.times (IntWord.const 0x989680)
  let a110 := a109.bump b 150
  let a111 := a110.bump b 75
  let a112 := a111.bump b 15
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a102.minus a116
  IntWord.pass b 450 a117

lemma berry50_ok : Proves 5 0x186a0 berry50 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.49495+1.452*(u 4-0.5)+15.17*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 168
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x26ab 0x4e20 0.49495 (by norm_num)
  have p51 := p50.scale 500
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 363 250 1.452 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ed 100 15.17 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x77359400
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 50
  have p76 := p75.lift 4
  have p77 := p74.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.lift 3
  have p81 := p76.sub p80 (by decide +kernel)
  have p82 := p5.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p84 := p83.mul p4
  have p85 := p84.mul p1
  have p86 := p85.mul p1
  have p87 := p14.mul p14
  have p88 := p14.scale 0x186a0
  have p89 := p88.lift 3
  have p90 := p87.sub p89 (by decide +kernel)
  have p91 := p86.mul p90
  have p92 := p82.lift 3
  have p93 := p91.scale 0xba43b7400
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p92.add p101 (by decide +kernel)
  have p103 := p1.mul p14
  have p104 := p4.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p106.mul p106
  have p108 := p37.mul p107
  have p109 := p108.scale 0x989680
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p102.sub p116 (by decide +kernel)
  refine p117.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry51 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry51_ok : Proves 5 0x186a0 berry51 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry52 (B : Block 5) : Bool :=
  let b := 239
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 101
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x186a0)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x989680)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x26ab
  let a68 := a67.times (IntWord.const 500)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 363
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 0x5ed
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x77359400)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 50)
  let a93 := a92.bump b 1
  let a94 := a91.bump b 420
  let a95 := a94.bump b 140
  let a96 := a95.bump b 20
  let a97 := a96.bump b 5
  let a98 := a93.minus a97
  let a99 := a24.times a98
  let a100 := IntWord.const 17
  let a101 := a100.times a7
  let a102 := a101.times a2
  let a103 := a102.times a2
  let a104 := a17.times a17
  let a105 := a17.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a104.minus a106
  let a108 := a103.times a107
  let a109 := a99.bump b 5
  let a110 := a108.times (IntWord.const 0xba43b7400)
  let a111 := a110.bump b 420
  let a112 := a111.bump b 420
  let a113 := a112.bump b 140
  let a114 := a113.bump b 20
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a109.plus a118
  let a120 := a2.times a17
  let a121 := a7.times (IntWord.const 0x186a0)
  let a122 := a121.bump b 5
  let a123 := a122.minus a120
  let a124 := a123.times a123
  let a125 := a54.times a124
  let a126 := a125.times (IntWord.const 0x989680)
  let a127 := a126.bump b 420
  let a128 := a127.bump b 140
  let a129 := a128.bump b 20
  let a130 := a129.bump b 20
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a119.minus a133
  let a135 := a23.times a134
  let a136 := a10.times a6
  let a137 := a4.bump b 5
  let a138 := a137.plus a17
  let a139 := a2.times a138
  let a140 := a27.times (IntWord.const 0x186a0)
  let a141 := a140.bump b 20
  let a142 := a141.bump b 5
  let a143 := a139.bump b 1
  let a144 := a142.minus a143
  let a145 := a7.times a144
  let a146 := a2.times a11
  let a147 := a145.bump b 140
  let a148 := a146.times (IntWord.const 0x186a0)
  let a149 := a148.bump b 20
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a147.minus a151
  let a153 := a2.times a6
  let a154 := a153.times a11
  let a155 := a154.times a138
  let a156 := a152.times (IntWord.const 0x186a0)
  let a157 := a155.bump b 1
  let a158 := a156.minus a157
  let a159 := a136.times a158
  let a160 := a159.times a158
  let a161 := a160.times (IntWord.const 0x989680)
  let a162 := a161.bump b 420
  let a163 := a162.bump b 420
  let a164 := a163.bump b 20
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a135.plus a167
  IntWord.pass b 0x4ec a168

lemma berry52_ok : Proves 5 0x186a0 berry52 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-1.01*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.49495+1.452*(u 4-0.5)+15.17*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+1.01*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 239
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 101 100 1.01 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x186a0
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x989680
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x26ab 0x4e20 0.49495 (by norm_num)
  have p68 := p67.scale 500
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 363 250 1.452 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ed 100 15.17 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x77359400
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 50
  have p93 := p92.lift 4
  have p94 := p91.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := p24.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p101 := p100.mul p7
  have p102 := p101.mul p2
  have p103 := p102.mul p2
  have p104 := p17.mul p17
  have p105 := p17.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p104.sub p106 (by decide +kernel)
  have p108 := p103.mul p107
  have p109 := p99.lift 3
  have p110 := p108.scale 0xba43b7400
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p109.add p118 (by decide +kernel)
  have p120 := p2.mul p17
  have p121 := p7.scale 0x186a0
  have p122 := p121.lift 3
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := p123.mul p123
  have p125 := p54.mul p124
  have p126 := p125.scale 0x989680
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.lift 2
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p119.sub p133 (by decide +kernel)
  have p135 := p23.mul p134
  have p136 := p10.mul p6
  have p137 := p4.lift 3
  have p138 := p137.add p17 (by decide +kernel)
  have p139 := p2.mul p138
  have p140 := p27.scale 0x186a0
  have p141 := p140.lift 2
  have p142 := p141.lift 3
  have p143 := p139.lift 4
  have p144 := p142.sub p143 (by decide +kernel)
  have p145 := p7.mul p144
  have p146 := p2.mul p11
  have p147 := p145.lift 1
  have p148 := p146.scale 0x186a0
  have p149 := p148.lift 2
  have p150 := p149.lift 3
  have p151 := p150.lift 4
  have p152 := p147.sub p151 (by decide +kernel)
  have p153 := p2.mul p6
  have p154 := p153.mul p11
  have p155 := p154.mul p138
  have p156 := p152.scale 0x186a0
  have p157 := p155.lift 4
  have p158 := p156.sub p157 (by decide +kernel)
  have p159 := p136.mul p158
  have p160 := p159.mul p158
  have p161 := p160.scale 0x989680
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 2
  have p165 := p164.lift 3
  have p166 := p165.lift 4
  have p167 := p166.lift 4
  have p168 := p135.add p167 (by decide +kernel)
  refine p168.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check5 (B : Block 5) (n : ℕ) :=
  if n=0 then berry50 B else berry51 B && berry52 B

lemma sound5 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check5 B n = true) : yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check5 at ok
  split at ok
  · exact Or.inl (berry50_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry51_ok u B h a,berry52_ok u B h b⟩

def tree50 : Tree 5 :=
  (Bits.readTree 11 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c61080002800f420801b00124f880338036eeac000140061a8403e800c350404ac01e849406340249f1407bc0186a040880030d406108400014007a10400d800927c60000a0030d4308000280124f8c20000a00186a2006c0030d42013000aae6b084000140030d4400d80061a84019c0124f9407bc00c35060030d42003a0061a82000100186a500760030d4502c20061a8102ee00c3501031a0061a85059700c3505)

lemma checked50 : tree50.run check5 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree51 : Tree 5 :=
  (Bits.readTree 12 0x80aae62800040493e161080002809eb12c210800028256252001b009896ac000140557304026004f58960000a073f78801f40b71b09000050124f81018d0155cc5800028061a80c0000202191cb0000507d1f440000807a122c20000a073f788006c0b71b090000507d1f440000807a122c20000a00c3502006c0b71b0801800186a0203bc0249f0a07f213d620900005039fbc4000080493e2802f02dc6c240186a060000100aae658000281cfde2420000a0061a82006c073f78800c400c35030000502932e40000803d092802f01cfde24000140a4cb920000a05265c800620061a83000008036eea8019014997240001408339d000c40a4cb90017400c3504039c01e849406840e7ef1007340186a040a0c0249f140e8016e36100fa4030d4060030d42003a0061a820092073f78800ea00c350200010030d4500ce05b8d8400fa00c350101260061a8505f109eb104061d00c3505)

lemma checked51 : tree51.run check5 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree52 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked52 : tree52.run (fun B _ => berry50 B) ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good5 : Good field5 := by
  refine ⟨by norm_num [field5],by norm_num [field5],by norm_num [field5],by norm_num [field5],
    by norm_num [field5],by norm_num [field5],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field5] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound5 _ ok checked50
    have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound5 _ ok checked51
  have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry50 B) (fun u B _ h => berry50_ok u B h) _ ok checked52


def berry60 (B : Block 5) : Bool :=
  let b := 167
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x4cab
  let a51 := a50.times (IntWord.const 250)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 379
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 369
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x1dcd6500)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 25)
  let a76 := a75.bump b 1
  let a77 := a74.times (IntWord.const 2)
  let a78 := a77.bump b 150
  let a79 := a78.bump b 75
  let a80 := a79.bump b 15
  let a81 := a80.bump b 5
  let a82 := a76.minus a81
  let a83 := a5.times a82
  let a84 := IntWord.const 17
  let a85 := a84.times a4
  let a86 := a85.times a1
  let a87 := a86.times a1
  let a88 := a14.times a14
  let a89 := a14.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 5
  let a91 := a88.minus a90
  let a92 := a87.times a91
  let a93 := a83.bump b 5
  let a94 := a92.times (IntWord.const 0x5d21dba00)
  let a95 := a94.bump b 150
  let a96 := a95.bump b 150
  let a97 := a96.bump b 75
  let a98 := a97.bump b 15
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a93.plus a102
  let a104 := a1.times a14
  let a105 := a4.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a106.minus a104
  let a108 := a107.times a107
  let a109 := a37.times a108
  let a110 := a109.times (IntWord.const 0x4c4b40)
  let a111 := a110.bump b 150
  let a112 := a111.bump b 75
  let a113 := a112.bump b 15
  let a114 := a113.bump b 15
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a103.minus a117
  IntWord.pass b 450 a118

lemma berry60_ok : Proves 5 0x186a0 berry60 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.490675+1.516*(u 4-0.5)+14.76*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 167
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x4cab 0x9c40 0.490675 (by norm_num)
  have p51 := p50.scale 250
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 379 250 1.516 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 369 25 14.76 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x1dcd6500
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 25
  have p76 := p75.lift 4
  have p77 := p74.scale 2
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 3
  have p82 := p76.sub p81 (by decide +kernel)
  have p83 := p5.mul p82
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p85 := p84.mul p4
  have p86 := p85.mul p1
  have p87 := p86.mul p1
  have p88 := p14.mul p14
  have p89 := p14.scale 0x186a0
  have p90 := p89.lift 3
  have p91 := p88.sub p90 (by decide +kernel)
  have p92 := p87.mul p91
  have p93 := p83.lift 3
  have p94 := p92.scale 0x5d21dba00
  have p95 := p94.lift 0
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p101.lift 4
  have p103 := p93.add p102 (by decide +kernel)
  have p104 := p1.mul p14
  have p105 := p4.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p106.sub p104 (by decide +kernel)
  have p108 := p107.mul p107
  have p109 := p37.mul p108
  have p110 := p109.scale 0x4c4b40
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p103.sub p117 (by decide +kernel)
  refine p118.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry61 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry61_ok : Proves 5 0x186a0 berry61 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry62 (B : Block 5) : Bool :=
  let b := 242
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 0x3fb
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0xf4240)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x5f5e100)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x4cab
  let a68 := a67.times (IntWord.const 250)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 379
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 369
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x1dcd6500)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 25)
  let a93 := a92.bump b 1
  let a94 := a91.times (IntWord.const 2)
  let a95 := a94.bump b 420
  let a96 := a95.bump b 140
  let a97 := a96.bump b 20
  let a98 := a97.bump b 5
  let a99 := a93.minus a98
  let a100 := a24.times a99
  let a101 := IntWord.const 17
  let a102 := a101.times a7
  let a103 := a102.times a2
  let a104 := a103.times a2
  let a105 := a17.times a17
  let a106 := a17.times (IntWord.const 0x186a0)
  let a107 := a106.bump b 5
  let a108 := a105.minus a107
  let a109 := a104.times a108
  let a110 := a100.bump b 5
  let a111 := a109.times (IntWord.const 0x5d21dba00)
  let a112 := a111.bump b 420
  let a113 := a112.bump b 420
  let a114 := a113.bump b 140
  let a115 := a114.bump b 20
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a118.bump b 1
  let a120 := a110.plus a119
  let a121 := a2.times a17
  let a122 := a7.times (IntWord.const 0x186a0)
  let a123 := a122.bump b 5
  let a124 := a123.minus a121
  let a125 := a124.times a124
  let a126 := a54.times a125
  let a127 := a126.times (IntWord.const 0x4c4b40)
  let a128 := a127.bump b 420
  let a129 := a128.bump b 140
  let a130 := a129.bump b 20
  let a131 := a130.bump b 20
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a133.bump b 1
  let a135 := a120.minus a134
  let a136 := a23.times a135
  let a137 := a10.times a6
  let a138 := a4.bump b 5
  let a139 := a138.plus a17
  let a140 := a2.times a139
  let a141 := a27.times (IntWord.const 0x186a0)
  let a142 := a141.bump b 20
  let a143 := a142.bump b 5
  let a144 := a140.bump b 1
  let a145 := a143.minus a144
  let a146 := a7.times a145
  let a147 := a2.times a11
  let a148 := a146.bump b 140
  let a149 := a147.times (IntWord.const 0x186a0)
  let a150 := a149.bump b 20
  let a151 := a150.bump b 5
  let a152 := a151.bump b 1
  let a153 := a148.minus a152
  let a154 := a2.times a6
  let a155 := a154.times a11
  let a156 := a155.times a139
  let a157 := a153.times (IntWord.const 0x186a0)
  let a158 := a156.bump b 1
  let a159 := a157.minus a158
  let a160 := a137.times a159
  let a161 := a160.times a159
  let a162 := a161.times (IntWord.const 0x4c4b40)
  let a163 := a162.bump b 420
  let a164 := a163.bump b 420
  let a165 := a164.bump b 20
  let a166 := a165.bump b 5
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a136.plus a168
  IntWord.pass b 0x4ec a169

lemma berry62_ok : Proves 5 0x186a0 berry62 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-1.019*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.490675+1.516*(u 4-0.5)+14.76*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+1.019*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 242
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 0x3fb 1000 1.019 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0xf4240
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x5f5e100
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x4cab 0x9c40 0.490675 (by norm_num)
  have p68 := p67.scale 250
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 379 250 1.516 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 369 25 14.76 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x1dcd6500
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 25
  have p93 := p92.lift 4
  have p94 := p91.scale 2
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 3
  have p99 := p93.sub p98 (by decide +kernel)
  have p100 := p24.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p102 := p101.mul p7
  have p103 := p102.mul p2
  have p104 := p103.mul p2
  have p105 := p17.mul p17
  have p106 := p17.scale 0x186a0
  have p107 := p106.lift 3
  have p108 := p105.sub p107 (by decide +kernel)
  have p109 := p104.mul p108
  have p110 := p100.lift 3
  have p111 := p109.scale 0x5d21dba00
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p118.lift 4
  have p120 := p110.add p119 (by decide +kernel)
  have p121 := p2.mul p17
  have p122 := p7.scale 0x186a0
  have p123 := p122.lift 3
  have p124 := p123.sub p121 (by decide +kernel)
  have p125 := p124.mul p124
  have p126 := p54.mul p125
  have p127 := p126.scale 0x4c4b40
  have p128 := p127.lift 0
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.lift 2
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p133.lift 4
  have p135 := p120.sub p134 (by decide +kernel)
  have p136 := p23.mul p135
  have p137 := p10.mul p6
  have p138 := p4.lift 3
  have p139 := p138.add p17 (by decide +kernel)
  have p140 := p2.mul p139
  have p141 := p27.scale 0x186a0
  have p142 := p141.lift 2
  have p143 := p142.lift 3
  have p144 := p140.lift 4
  have p145 := p143.sub p144 (by decide +kernel)
  have p146 := p7.mul p145
  have p147 := p2.mul p11
  have p148 := p146.lift 1
  have p149 := p147.scale 0x186a0
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p151.lift 4
  have p153 := p148.sub p152 (by decide +kernel)
  have p154 := p2.mul p6
  have p155 := p154.mul p11
  have p156 := p155.mul p139
  have p157 := p153.scale 0x186a0
  have p158 := p156.lift 4
  have p159 := p157.sub p158 (by decide +kernel)
  have p160 := p137.mul p159
  have p161 := p160.mul p159
  have p162 := p161.scale 0x4c4b40
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 2
  have p166 := p165.lift 3
  have p167 := p166.lift 4
  have p168 := p167.lift 4
  have p169 := p136.add p168 (by decide +kernel)
  refine p169.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check6 (B : Block 5) (n : ℕ) :=
  if n=0 then berry60 B else berry61 B && berry62 B

lemma sound6 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check6 B n = true) : yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check6 at ok
  split at ok
  · exact Or.inl (berry60_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry61_ok u B h a,berry62_ok u B h b⟩

def tree60 : Tree 5 :=
  (Bits.readTree 13 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c61080002800f420801b00124f880338036eeac000140061a8403e800c350404ac01e849406340249f1407bc0186a040880030d406108400014016e3560000a003d08200ce00493e30000500186a18420000a003d082006c00493e300005004f58580002800b049c20000a00186a2006c0030d42025600aae6b084000140030d4400d80061a84019c0124f940acc00c35060030d42003a0061a82000100186a500760030d4503860061a8103b200c350103de0061a85065b00c3505)

lemma checked60 : tree60.run check6 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree61 : Tree 5 :=
  (Bits.readTree 13 0x202ab98a00010124f858420000a027ac4b08421000050426034003604ac4a4006701312d58000280aae608064809eb12c000140e7ef1004ac16e36120000a0249f02037c02ab98b0000500c350180000404323960000a0fa3e88000100f4245840001412b12920000a073f789000050124f8180002807a122806482dc6c24000141f47d10000201e848b0800028030d40801b02dc6c200600061a80813880927c2825e84f58824000140e7ef1000020124f8a00bc0b71b0900927c58000281cfde2420000a0061a82006c073f78800c400c35030000502932e4800028149972001880186a0c0001408339d000c40a4cb90017400c3504022401e8494050c0e7ef1005bc0186a04066c0249f140a1816e36100b3c030d4060061a82003a00c350200010030d45007605b8d8400a200c350100ce0061a85047f09eb10404ab00c3505)

lemma checked61 : tree61.run check6 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree62 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked62 : tree62.run (fun B _ => berry60 B) ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good6 : Good field6 := by
  refine ⟨by norm_num [field6],by norm_num [field6],by norm_num [field6],by norm_num [field6],
    by norm_num [field6],by norm_num [field6],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field6] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound6 _ ok checked60
    have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound6 _ ok checked61
  have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry60 B) (fun u B _ h => berry60_ok u B h) _ ok checked62


end Setting
end
end Cutset.Sage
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

namespace Cutset.Sage
open Sharp (Gap)

variable {b h s x y T U E : ℝ} {p : Setting}

def earn (δ b T U E y : ℝ) :=
   gain δ b T U E y + 0.79*δ*y + 0.94*δ*U*E + 0.79*δ*δ*(2+T+U)*E + rebate δ E

structure Scene (p : Setting) (δ b T U h : ℝ) : Prop where
  good : p.Good
  span : Span δ
  nt : 0 ≤ T
  nu : 0 ≤ U
  ut : T+U ≤ p.top
  bl : 0.95+0.09*U ≤ b
  bu : 0.85*b ≤ 1
  eq : b*h = U
  nh : 0 ≤ h
  uh : h ≤ p.high
  ld : p.dmin ≤ δ
  ud : δ ≤ p.dmax
  lh : p.low ≤ h
  lo : p.base ≤ b

namespace Scene
variable (sc : Scene p δ b T U h)
include sc

lemma pb : 0 < b := by linarith only [sc.bl,sc.nu]

lemma tax (ne : 0 ≤ E) :
    (1-2*δ)*loadFee δ T E ≤ p.den δ h E := by
  have t : T ≤ p.top - p.base*h := by
    linarith only [sc.ut,sc.eq,mul_le_mul_of_nonneg_right sc.lo sc.nh]
  unfold loadFee Setting.den
  rw [mul_add,← mul_assoc (1-2*δ) _ E,← mul_assoc (1-2*δ) _ T,
    mul_div_cancel₀ _ sc.span.ps.ne']
  linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg sc.span.pd.le ne)]

lemma offer_eq (E s : ℝ) :
    (1-δ)*offer δ b U E (b*s) = b*(Setting.test δ h E s) := by
  rw [← sc.eq]
  unfold offer Setting.test rate
  have := sc.span.md
  field_simp
  ring

lemma ep : 0 < 1-δ := sc.span.md

lemma credit (ne : 0 ≤ E) (s : ℝ) :
    0 ≤ gain δ b T U E (b*s) := div_nonneg (sq_nonneg _) (sc.span.pos sc.nt ne).le

lemma credit2 (ne : 0 ≤ E) (nt : 0 ≤ Setting.test δ h E s) :
    b*(p.base*(1-2*δ)*Setting.test δ h E s*Setting.test δ h E s) ≤
      p.den δ h E * ((1-δ)^2*gain δ b T U E (b*s)) := by
  have lo := sc.tax ne
  have r := mul_le_mul_of_nonneg_right lo (mul_nonneg (sq_nonneg (1-δ)) (sc.credit ne s))
  have nh : 0 ≤ offer δ b U E (b*s) :=
    nonneg_of_mul_nonneg_right ((mul_nonneg sc.pb.le nt).trans_eq (sc.offer_eq E s).symm) sc.ep
  apply le_trans _ r
  unfold gain
  rw [max_eq_right nh]
  have e := congrArg (fun z => z^2) (sc.offer_eq E s)
  have u := div_mul_cancel₀ ((offer δ b U E (b*s))^2) (sc.span.pos sc.nt ne).ne'
  linarith only [mul_le_mul_of_nonneg_right sc.lo (mul_nonneg
    (mul_nonneg sc.pb.le sc.span.ps.le) (sq_nonneg (Setting.test δ h E s))),
    congrArg (fun z => (1-2*δ)*z) e,congrArg (fun z => (1-2*δ)*(1-δ)^2*z) u]


lemma convex (e : E=0 ∨ 1 ≤ E) :
    b*(0.85*(1-δ)*(rate δ)^2*(cut E*cut E-cut E)) ≤ rebate δ E := by
  have z : 0 ≤ cut E*cut E-cut E ∧ cut E*cut E-cut E ≤ 2*cut E*E-cut E^2-E := by
    unfold cut
    rcases e with rfl|e
    · norm_num
    rcases le_total E 12 with u|u
    · rw [min_eq_left u]
      constructor <;> nlinarith only [e]
    rw [min_eq_right u]
    constructor <;> linarith only [u]
  unfold rebate
  have n := mul_nonneg sc.ep.le (sq_nonneg (rate δ))
  linarith only [mul_le_mul_of_nonneg_left z.2 n,
    mul_le_mul_of_nonneg_right sc.bu (mul_nonneg n z.1)]

def baseCost (δ h E s : ℝ) :=
  0.79*δ*s + 0.94*δ*h*cut E + 0.79*δ*δ*(1.7+h)*cut E +
    0.85*(1-δ)*(rate δ)^2*(cut E*cut E-cut E)

lemma budget (e : E=0 ∨ 1 ≤ E) (s : ℝ) :
    b*baseCost δ h E s + gain δ b T U E (b*s) ≤ earn δ b T U E (b*s) := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have ce : cut E ≤ E := min_le_left ..
  have q : b*(1.7+h)*cut E ≤ (2+T+U)*E :=
    (mul_le_mul_of_nonneg_left ce (mul_nonneg sc.pb.le
      (by linarith only [sc.nh]))).trans
        (mul_le_mul_of_nonneg_right (by linarith only [sc.eq,sc.bu,sc.nt]) ne)
  have r := mul_le_mul_of_nonneg_left ce (mul_nonneg sc.span.pd.le sc.nu)
  unfold earn baseCost
  linarith only [sc.convex e,r,mul_le_mul_of_nonneg_left q (sq_nonneg δ),
    congrArg (fun u => δ*u*cut E) sc.eq]

lemma convert (E s x : ℝ) :
    p.poly δ h (cut E) s x =
      (1-δ)^2*(baseCost δ h E s+p.k*(1-s)*x*x-x*((part δ E)^2+0.79*δ+p.bend s)) := by
  have u : (1-δ)*part δ E = 1-δ-δ*cut E := by
    unfold part
    linarith only [congrArg (fun z => z*cut E) sc.span.rs]
  unfold Setting.poly baseCost Setting.bend
  linarith only [congrArg (fun z => x*z^2) u,
    congrArg (fun z => (1-δ)*(cut E*cut E-cut E)*z^2) sc.span.rs]


lemma payment (e : E=0 ∨ 1 ≤ E) (ns : 0 ≤ s) (us : s ≤ 1) (nx : 0 ≤ x) (ux : x ≤ 1-s) :
    0 ≤ b*p.poly δ h (cut E) s x+(1-δ)^2*gain δ b T U E (b*s) := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have use := sc.good.2.2.2.2.2.2 δ h E s x sc.ld sc.ud sc.lh sc.uh ns us nx ux
  rcases le_total E 12 with k|k
  · rw [cut,min_eq_left k]
    rcases use.1 e k with a|⟨u,v⟩
    · exact add_nonneg (mul_nonneg sc.pb.le a) (mul_nonneg (sq_nonneg _) (sc.credit ne s))
    have pos := lt_of_lt_of_le (mul_pos sc.span.ps (sc.span.pos sc.nt ne)) (sc.tax ne)
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [mul_nonneg sc.pb.le v,sc.credit2 ne u]
  rw [cut,min_eq_right k]
  exact add_nonneg (mul_nonneg sc.pb.le use.2) (mul_nonneg (sq_nonneg _) (sc.credit ne s))

lemma total (e : E=0 ∨ 1 ≤ E) (ns : 0 ≤ s) (us : s ≤ 1) (nx : 0 ≤ x) (ux : x ≤ 1-s) :
    (b*x)*((part δ E)^2+0.79*δ+p.bend s) ≤ earn δ b T U E (b*s)+b*p.k*(1-s)*x*x := by
  have r := sc.payment e ns us nx ux
  rw [sc.convert] at r
  apply le_of_mul_le_mul_left _ (pow_pos sc.ep 2)
  linarith only [r,mul_le_mul_of_nonneg_left (sc.budget e s) (sq_nonneg (1-δ))]

lemma vertex (e : E=0 ∨ 1 ≤ E) (ny : 0 ≤ y) (px : 0 < x) (ux : x ≤ b-y) :
    (part δ E)^2+0.79*δ+p.bend (y/b) ≤ earn δ b T U E y/x + p.k/b^2*x*(b-y) := by
  have pb := sc.pb
  have t := sc.total e (div_nonneg ny pb.le) ((div_le_one pb).mpr (by linarith only [px,ux]))
    (div_nonneg px.le pb.le) (by rw [← div_self pb.ne', ← sub_div];exact div_le_div_of_nonneg_right ux pb.le)
  rw [mul_div_cancel₀ _ pb.ne',mul_div_cancel₀ _ pb.ne'] at t
  rw [← sub_le_iff_le_add,le_div_iff₀ px]
  rw [← sub_le_iff_le_add] at t
  convert t using 1
  field_simp


lemma bends {u v : ℝ} (t : b ≤ u+v) :
    p.k*p.r ≤ p.bend (u/b) + p.bend (v/b) := by
  have r : 1 ≤ u/b + v/b := by rw [← add_div];exact (one_le_div sc.pb).mpr t
  have c (x y : ℝ) (n : 1 ≤ x+y) : 0 ≤ (x-0.5)^3+(y-0.5)^3 := by
    have l : 0 ≤ (x-0.5)^2-(x-0.5)*(y-0.5)+(y-0.5)^2 := by
      linarith only [sq_nonneg (x-0.5),sq_nonneg (y-0.5),sq_nonneg (x-y)]
    linarith only [mul_nonneg (sub_nonneg.mpr n) l]
  unfold Setting.bend
  linarith only [sc.good.2.2.2.1,
    mul_nonneg sc.good.2.1.le (sub_nonneg.mpr r),
    mul_nonneg sc.good.2.2.1.le (c _ _ r)]

lemma posEarn (e : E=0 ∨ 1 ≤ E) (ny : 0 ≤ y) : 0 ≤ earn δ b T U E y := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have pd := sc.span.pd
  have nt := sc.nt
  have nu := sc.nu
  have u := sc.span.pos nt ne
  have v := sc.span.rich e
  unfold earn gain
  positivity

lemma edge {a : ℝ} (d : Best G X A B w) (sm : Side A w l δ a T)
    (bm : (∑ i ∈ B,w i) = b)
    (loc : Local G A B w (p.r*b^2)) {i j : V} (hi : i ∈ A) (hj : j ∈ A)
    (n : ¬ G.link i j) :
    2*(part δ (l i-1)*part δ (l j-1)+0.79*δ) ≤
      earn δ b T U (l i-1) (load G B w i)/holes G A w i +
      earn δ b T U (l j-1) (load G B w j)/holes G A w j := by
  have v (i : V) (hi : i ∈ A) (px : 0 < holes G A w i) :
      (part δ (l i-1))^2+0.79*δ+p.bend (load G B w i/b) ≤
        earn δ b T U (l i-1) (load G B w i)/holes G A w i +
        p.k/b^2*holes G A w i*holes G B w i := by
    rw [show holes G B w i = b-load G B w i by linarith only [bm,holes_add G B w i]]
    exact sc.vertex (sm.height hi) (d.nn i) px (by linarith only [d.swap hi,holes_add G B w i,bm])
  have e := sc.bends (bm ▸ d.joint hi hj n : b ≤ load G B w i + load G B w j)
  have z := mul_le_mul_of_nonneg_left (loc _ hi _ hj n) (div_nonneg sc.good.1.le (sq_nonneg b))
  have u : p.k/b^2*(p.r*b^2) = p.k*p.r := by have := sc.pb;field_simp
  rw [u] at z
  linarith only [v i hi (miss_pos sm.pw hj n),
    v j hj (miss_pos sm.pw hi (fun t => n (G.sym t))),e,z,
    sq_nonneg (part δ (l i-1)-part δ (l j-1))]


lemma sector {a : ℝ} (d : Best G X A B w) (sm : Side A w l δ a T)
    (bm : (∑ i ∈ B,w i) = b)
    (loc : Local G A B w (p.r*b^2)) :
    gap G A A (down w l δ) + 0.79*δ*gap G A A w ≤ reward G A B w l δ b T U +
      0.79*δ*rect G A B w w + 0.94*δ*U*T + 0.79*δ*δ*(2+T+U)*T + discount A w l δ := by
  let f := fun i => earn δ b T U (l i-1) (load G B w i)
  let u := fun i => part δ (l i-1)
  have nf : Nonneg A f := fun i hi => sc.posEarn (sm.height hi) (d.nn i)
  have y := pair_bound (G:=G) sm.pw nf (F:=fun i j => u i * u j + 0.79*δ)
    (fun _ hi _ hj n => sc.edge d sm bm loc hi hj n)
  rw [pairSum_of_gap] at y
  refine y.trans (le_of_eq ?_)
  rw [rect_load,show 0.94*δ*U*T = 0.94*δ*U*lengthCost A w l by rw [sm.len],
    show 0.79*δ*δ*(2+T+U)*T = 0.79*δ*δ*(2+T+U)*lengthCost A w l by rw [sm.len]]
  simp only [reward,discount,lengthCost,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by unfold f earn;ring

end Scene

variable {a Q m : ℝ}

lemma Frame.sector (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (um : a+b ≤ 2.117) (eq : sq G X w = Q+(a+b)) :
    gap G A A (down w l δ) + 0.79*δ*gap G A A w ≤ reward G A B w l δ b T U +
      0.79*δ*rect G A B w w + 0.94*δ*U*T + 0.79*δ*δ*(2+T+U)*T + discount A w l δ := by
  have l := d.minimum s t pal e nq
  have r := d.flip.minimum t s pal (Q:=Q) (by rw [add_comm b a, add_comm U T];exact e) nq
  have pb : 0 < b := by linarith only [l,t.nt]
  have bu : 0.85*b ≤ 1 := by linarith only [s.nt,r,um]
  have y := mul_div_cancel₀ U pb.ne'
  have z := div_nonneg t.nt pb.le
  have wX : (∑ i ∈ X,w i) = a+b := by rw [← d.sum,s.mass,t.mass]
  have g : gap G X X w + sq G X w = (a+b)*(a+b) := by
    rw [← wX];exact gap_id G X X w
  have pm : (∑ i ∈ X,w i) ≤ 2.117 := wX.trans_le um
  have bl : 0.95 ≤ b := by linarith only [l,t.nt]
  rcases le_total 0.536 (T+U) with k|k
  · have h : U/b ≤ 0.664 := (div_le_iff₀ pb).mpr (by linarith only [e.ut,s.nt,l])
    have v : Scene field0 δ b T U (U/b) :=
      ⟨Setting.good0,s.span,s.nt,t.nt,e.ut,l,bu,y,z,h,e.ld,e.ud,z,bl⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.high
    rw [wX]
    linarith only [e.high k,g,eq]
  rcases le_total (U/b) 0.3 with h|h
  · have v : Scene field1 δ b T U (U/b) :=
      ⟨Setting.good1,s.span,s.nt,t.nt,k,l,bu,y,z,h,e.ld,e.ud,z,bl⟩
    exact v.sector d.toBest s t.mass (by rw [← t.mass];exact d.plain)
  have v0 : U/b ≤ 0.537 := (div_le_iff₀ pb).mpr (by linarith only [k,s.nt,l])
  rcases le_total δ 0.054 with u|u
  · have bn : 0.975 ≤ b := by linarith only [l,(le_div_iff₀ pb).mp h]
    have v : Scene field2 δ b T U (U/b) :=
      ⟨Setting.good2,s.span,s.nt,t.nt,k,l,bu,y,z,v0,e.ld,u,h,bn⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.low
    rw [wX]
    linarith only [e.low u,g,eq]
  have grow := d.grow s t pal e nq u
  have b1 := floor1 pb grow h
  rcases le_total 0.51 (T+U) with x|x
  · have v : Scene field3 δ b T U (U/b) :=
      ⟨Setting.good3,s.span,s.nt,t.nt,k,l,bu,y,z,v0,u,e.ud,h,b1⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.mid
    rw [wX]
    linarith only [e.mid u x,g,eq]
  rcases le_total (U/b) 0.41 with q|q
  · have v : Scene field4 δ b T U (U/b) :=
      ⟨Setting.good4,s.span,s.nt,t.nt,x,l,bu,y,z,q,u,e.ud,h,b1⟩
    exact v.sector d.toBest s t.mass (by rw [← t.mass];exact d.plain)
  rcases le_total (U/b) 0.465 with j|j
  · have b2 := floor2 pb grow q
    have v : Scene field5 δ b T U (U/b) :=
      ⟨Setting.good5,s.span,s.nt,t.nt,x,l,bu,y,z,j,u,e.ud,q,b2⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    exact d.large (by rw [t.mass];exact b2) pm
  have b3 := floor3 pb grow j
  have ub : U/b ≤ 0.501 := (div_le_iff₀ pb).mpr (by linarith only [x,s.nt,b3])
  have v : Scene field6 δ b T U (U/b) :=
    ⟨Setting.good6,s.span,s.nt,t.nt,x,l,bu,y,z,ub,u,e.ud,j,b3⟩
  apply v.sector d.toBest s t.mass
  rw [← t.mass]
  exact d.huge (by rw [t.mass];exact b3) pm

lemma Frame.combine (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (um : a+b ≤ 2.117) (eq : sq G X w = Q+(a+b)) :
    a+b-2 ≤ δ*phi δ (T+U) Q := by
  have sa := d.sector s t pal e nq um eq
  have sb := d.flip.sector t s pal (Q:=Q)
    (by rw [add_comm b a,add_comm U T];exact e) nq
    (by rw [add_comm];exact um) (by rw [add_comm b a];exact eq)
  rw [rect_sym G B A] at sb
  have ca := s.award d.toSplit t (d.cap.mono d.left) pal
  have cb := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have g : 2*rect G A B w w - gap G A A w - gap G B B w ≤ Q - (a+b-2) := by
    have aa := gap_id G A A w
    have bb := gap_id G B B w
    rw [s.mass] at aa
    rw [t.mass] at bb
    rw [d.sq] at eq
    unfold sq at eq
    linarith only [aa,bb,eq,sq_nonneg (a-1),sq_nonneg (b-1)]
  unfold psi at ca cb
  unfold phi
  have r : 0.94 ≤ 1-δ := by linarith only [e.ud]
  have pt := mul_nonneg e.pd.le (mul_nonneg s.nt t.nt)
  have u : 0 ≤ T+U := add_nonneg s.nt t.nt
  apply le_of_mul_le_mul_left _ (show 0 < 1-0.21*δ by linarith only [e.ud])
  linarith only [sa,sb,ca,cb,mul_le_mul_of_nonneg_left g e.pd.le,
    mul_le_mul_of_nonneg_right r pt,
    mul_nonneg (show 0 ≤ 0.01-0.168*δ by linarith only [e.ud]) (mul_nonneg e.pd.le nq),
    mul_nonneg (pow_nonneg e.pd.le 3) u]


/-- Two remaining independent vertices. -/
theorem two (sys : System G X w l δ 2) (g : Gap X l)
    (d : Span δ) (mass : (∑ i ∈ X,w i) = m) (qm : sq G X w - m = Q)
    (len : lengthCost X w l = T) (lm : 2 ≤ m) (um : m ≤ 2.117)
    (top : Q + 1.53*T ≤ 1.026) (ut : T ≤ 0.67) :
    m-2 ≤ δ*phi δ T Q := by
  by_contra! no
  have nt : 0 ≤ T := len ▸ len_nonneg sys.pos.nn g.lower
  have nq : 0 ≤ Q := by
    have a := sys.cap.lower sys.pos.nn
    rw [mass] at a
    norm_num at a
    linarith only [a,qm,lm,sq_nonneg (m-2)]
  have pal := sys.pal w sys.pos.nn
  have norm : normCost X w w = m := by
    rw [← mass]
    refine sum_congr rfl fun i hi => ?_
    have := sys.pos i hi
    field_simp
  rw [norm,length_eq,len,mass] at pal
  have h : Envelope δ (m-2) T Q :=
    ⟨d.ld,d.ud,sub_nonneg.mpr lm,nt,ut,top,by linarith only [pal,qm],no.le⟩
  obtain ⟨A,B,best⟩ := choose sys.pos sys.cap
  have frame : Frame G X A B w := by
    refine ⟨best,by linarith only [mass,lm],?_⟩
    rw [mass]
    have z : gap G X X w + sq G X w = m*m := by rw [← mass];exact gap_id G X X w
    linarith only [h.lower,z,qm]
  have ml := (best.sum w).trans mass
  have ul : lengthCost A w l + lengthCost B w l = T :=
    (best.sum (fun i => w i*(l i-1))).trans len
  apply no.not_ge
  rw [← ml,← ul]
  exact frame.combine ⟨d,sys.pos.mono best.left,g.mono best.left,rfl,rfl⟩
    ⟨d,sys.pos.mono best.right,g.mono best.right,rfl,rfl⟩ sys.pal
    (by rw [ml,ul];exact h) nq (ml.trans_le um) (by linarith only [ml,qm])

end Cutset.Sage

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

namespace Canal
open Strong Arcs
variable {c k z e J A₀ B₀ Q : ℝ} {I : Finset V} {j i : V}

/-- A fixed vertex of the clique controls the sum of the positive
deficits of the members of a free set that miss it. -/
lemma column (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : I ⊆ X) (h : Free G I)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) (hj : j ∈ C) :
    (∑ i ∈ I, if G.link i j then 0 else
      max 0 (c+2*e-2*z-holes G C w i-surplus G X w z i)) ≤ surplus G X w z j := by
  let f (i : V) := c+2*e-2*z-holes G C w i-surplus G X w z i
  let S := I.filter fun i => ¬G.link i j ∧ 0 ≤ f i
  have eq : (∑ i ∈ I, if G.link i j then 0 else max 0 (f i)) = ∑ i ∈ S,f i := by
    rw [show S=I.filter _ from rfl,sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases t : G.link i j
    · simp [t]
    by_cases n : 0 ≤ f i
    · simp [t,n]
    simp [t,n,max_eq_left (le_of_not_ge n)]
  apply eq.le.trans
  by_cases empty : S.Nonempty
  · have ni (i : V) (hi : i ∈ S) : ¬G.link i j := (mem_filter.mp hi).2.1
    have n : j ∉ S := fun h => ni _ h (G.diag _)
    have fr : Free G (insert j S) := by
      intro a ha b hb hn
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (hn rfl).elim
      · exact fun t => ni _ hb (G.sym t)
      · exact ni _ ha
      exact h _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 hn
    have l := m.sum pw s (insert_subset (s hj) ((filter_subset _ I).trans sub)) fr
    rw [sum_insert n,wt] at l
    have jc : load G C w j = c := by
      rw [← wt]
      exact sum_congr rfl fun i hi => by rw [Web.on (cl j hj i hi),mul_one]
    have a : (∑ i ∈ S, f i) + (z-e) ≤ ∑ i ∈ S,(1+e-load G (X\C) w i) := by
      have x : z-e ≤ ∑ _i ∈ S, (z-e) := by
        obtain ⟨p,hp⟩ := empty
        exact single_le_sum (f:=fun _ => z-e) (fun _ _ => sub_nonneg.mpr u) hp
      refine (add_le_add le_rfl x).trans (le_of_eq ?_)
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f surplus
      linarith only [load_cut G s w i,holes_add G C w i,wt]
    unfold surplus at *
    linarith only [a,jc,l,load_cut G s w j]
  rw [not_nonempty_iff_eq_empty.mp empty,sum_empty]
  exact sub_nonneg.mpr (low _ (s hj))


def charge (c e z f h : ℝ) := f*max 0 (c+2*e-2*z-f-h)

lemma total (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : I ⊆ X) (h : Free G I)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) :
    (∑ i ∈ I, charge c e z (holes G C w i) (surplus G X w z i)) ≤
      ∑ j ∈ C,w j*surplus G X w z j := by
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=C) (fun j hj =>
    mul_le_mul_of_nonneg_left (column m pw s cl wt sub h u low hj) (pw j (s hj))))
  simp only [mul_sum]
  rw [sum_comm (s:=C)]
  refine sum_congr rfl fun i _ => ?_
  unfold charge holes missed
  rw [sum_mul,sum_filter]
  exact sum_congr rfl fun j _ => by by_cases a : G.link i j <;> simp [a]

def bonus (c e z A₀ B₀ Q f h : ℝ) :=
  A₀ + B₀*max 0 (c-z+e-f-h)+Q*charge c e z f h

lemma prize (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : L ⊆ X)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) (cp : Cap G X a)
    (pa : 0 ≤ A₀) (pb : 0 ≤ B₀) (pq : 0 ≤ Q) {n : ℝ} (ua : (a:ℝ) ≤ n)
    (price : ∀ i ∈ L, (f i)^2 ≤ bonus c e z A₀ B₀ Q (holes G C w i) (surplus G X w z i)) :
    Prize G L f (A₀*n+B₀*c+Q*∑ j ∈ C,w j*surplus G X w z j) := by
  intro I d h
  have iX := d.trans sub
  have num : (I.card:ℝ) ≤ n := (Nat.cast_le.mpr (cp I iX h)).trans ua
  have b := m.capped (t:=net G X C w (1+e)) pw s iX h (fun _ _ => le_rfl)
  simp only [net_eq G w s wt (1+e) z,add_sub_cancel_left,wt] at b
  apply (sum_le_sum (fun i hi => price i (d hi))).trans
  simp only [bonus,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left num pa))
    (mul_le_mul_of_nonneg_left b pb)) (mul_le_mul_of_nonneg_left (total m pw s cl wt iX h u low) pq)


open Soft
variable {n T : ℝ}



lemma copies_cap (m : Cap G X a) :
    Cap (double G) (copies X t) a := by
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
    exact orig_mem (h hu)
  intro i hi k hk ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  exact j u hu v hv fun d => ne (congrArg orig d)


def Grant (G : Web V) (X Y : Finset V) (w t p : V → ℝ) (c e z A B Q : ℝ) :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Q ∧ ∀ i ∈ tail Y t, (p i)^2 ≤
    bonus c e z A B Q (holes G (part Y t) (main w t) i) (surplus G X w z i)

lemma reward (m : Survey G X Y w l t δ c k (1+e) T) (h : Cap G X a) (nn : (a:ℝ) ≤ n)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (y : Grant G X Y w t p c e z A₀ B₀ Q) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) (p ∘ orig) (A₀*n+B₀*c+Q*J) := by
  have j := m.cut.extend m.sub
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have mi : ∀ i ∈ copies X t, 1+z ≤ load (double G) (copies X t) (divide w t) i := by
    intro i hi
    rw [j.copy_load]
    exact low _ (orig_mem hi)
  have gg : (∑ i ∈ front Y t,divide w t i * surplus (double G) (copies X t) (divide w t) z i) = J := by
    rw [front_sum]
    simp only [surplus,j.copy_load]
    exact gap
  rw [← gg]
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  apply prize (j.copy_wide m.wide) (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sdiff_subset.trans sub) ez mi (copies_cap h) y.1 y.2.1 y.2.2.1 nn
  rintro (i|i) hi
  · simp [rest_copy] at hi
  rw [rest_copy] at hi
  rw [front_holes,surplus,j.copy_load]
  exact y.2.2.2 _ (inr_mem_disjSum.mp hi)


open Gale (Shift field)
variable {A ρ t₀ Λ K E₀ : ℝ} {h u : V → ℝ} {j₀ : ℕ}
lemma sq_bound (m : Survey G X Y w l t δ c k (1+e) T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (y : Grant G X Y w t u c e z A ρ Q) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K) :
    (∑ i ∈ tail Y t, rem w t i * (Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i) +
      2*t₀*h i*field G X w l z δ Λ i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(A*n+ρ*c+Q*J)+
        (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E₀)) := by
  have j := m.sample a d
  have x := Gale.square j ((s.subset m.sub).copy m.cut (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn ez low gap y).quad j.wn)
  have eq : (∑ i ∈ Soft.front Y t,divide w t i * (field G X w l z δ Λ ∘ orig) i) =
      (z+δ-Λ)*c+J-Λ*E₀ := by
    rw [front_sum,← m.mass,← gap,← len,lengthCost,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [divide,Sum.elim_inl,Function.comp_apply,orig,id_eq,field]
    ring
  rw [front_cost,len,back_sum,eq] at x
  simp only [front_holes] at x
  exact x

lemma box_bound (m : Survey G X Y w l t δ c k (1+e) T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (y : Grant G X Y w t u c e z A ρ Q) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J) :
    (∑ i ∈ tail Y t, rem w t i * Sample.roundFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(A*n+ρ*c+Q*J) := by
  have j := m.sample a d
  have x := j.rounded (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn ez low gap y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x



/-- Affine minorants of the available prize can be chosen independently
for each member of the tail.  The two nonzero ranges meet at h = n-d. -/
def Accept (A B Q d n f x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x*(2*A+x*d) ≤ B ∧
   (n ≤ d ∨ (x = 0 ∧ y = 0) ∨
    (x*n+y*(n-d))*(2*A+x*n+y*(n-d)) ≤ B*n+Q*f*(n-d))

lemma square_line {A B Q d n f x y t : ℝ} (nA : 0 ≤ A) (nb : 0 ≤ B)
    (nQ : 0 ≤ Q) (nd : 0 ≤ d) (nf : 0 ≤ f)
    (p : Accept A B Q d n f x y) (tn : t ≤ n) :
    (max 0 (A+x*t+y*(t-d)))^2 ≤ A^2+B*max 0 t+Q*(f*max 0 (t-d)) := by
  obtain ⟨nx,ny,cap,lim⟩ := p
  rcases le_total t d with a|a
  · rw [max_eq_left (sub_nonpos.mpr a),mul_zero,mul_zero,add_zero]
    have lt := le_max_right 0 t
    have nt := le_max_left 0 t
    have td := max_le nd a
    have p : max 0 (A+x*t+y*(t-d)) ≤ A+x*max 0 t := by
      exact max_le (by positivity) (by linarith only [mul_le_mul_of_nonneg_left lt nx, mul_nonpos_of_nonneg_of_nonpos ny (sub_nonpos.mpr a)])
    apply le_trans (pow_le_pow_left₀ (le_max_left ..) p 2)
    linarith only [mul_le_mul_of_nonneg_right cap nt,
      mul_le_mul_of_nonneg_left td (mul_nonneg (sq_nonneg x) nt)]
  have nt := nd.trans a
  have gt := sub_nonneg.mpr a
  rw [max_eq_right nt,max_eq_right gt,max_eq_right (show 0 ≤ A+x*t+y*(t-d) by positivity)]
  rcases lim with h|⟨rfl,rfl⟩|h
  · have u : t=d := le_antisymm (tn.trans h) a
    rw [u]
    linarith only [mul_le_mul_of_nonneg_right cap nd]
  · linarith only [mul_nonneg nb nt,mul_nonneg (mul_nonneg nQ nf) gt]
  have bot := mul_le_mul_of_nonneg_right cap nd
  rcases (a.trans tn).eq_or_lt with r|r
  · rw [le_antisymm (tn.trans r.ge) a]
    linarith only [bot]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr r)
  linarith only [mul_le_mul_of_nonneg_right h gt,
    mul_le_mul_of_nonneg_right bot (sub_nonneg.mpr tn),
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (x+y)) gt) (sub_nonneg.mpr tn))
      (sub_nonneg.mpr r.le)]

lemma fit {A B Q f h x y : ℝ} (nA : 0 ≤ A) (nb : 0 ≤ B) (nQ : 0 ≤ Q) (ez : e ≤ z)
    (nf : 0 ≤ f) (nh : 0 ≤ h) (a : c+k=1+z)
    (p : Accept A B Q (z-e) (1-k+e-f) f x y) :
    (max 0 (A+x*(1-k+e-f-h)+y*(1-k-z+2*e-f-h)))^2 ≤
      bonus c e z (A^2) B Q f h := by
  unfold bonus charge
  rw [show c-z+e-f-h=1-k+e-f-h by linarith,
    show c+2*e-2*z-f-h=1-k+e-f-h-(z-e) by linarith,
    show 1-k-z+2*e-f-h=1-k+e-f-h-(z-e) by ring]
  exact square_line nA nb nQ (sub_nonneg.mpr ez) nf p (sub_le_self _ nh)


open Track Infer
open Strong.Sample (sqFee roundFee)
variable {γ ν β P E H R B L : ℝ}

def capCost (t₀ Λ K A B₀ Q n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H L : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(A*n+a.Q*c+Q*J)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(B₀*n+a.O*c+Q*J)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-L-0.24999*k-P-B))-a.V*F

def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*roundFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (t₀ Λ K A B₀ Q n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ 0 ≤ Q ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ bonus c e z A a.Q Q f h ∧
      t^2 ≤ bonus c e z B₀ a.O Q f h ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P B J F H R ≤
        R + (k-z)+P+B

section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

lemma cost (e₀ : D.total+D.margin Y w (price G X Y w l z γ ν β t)+L < z) : 0.24999*k + P+(γ*E+ν*J) +
     (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 < z-L := by
  have v : 0.24999*k + (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 ≤
      ∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i) := by
    rw [← m.survey.other,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (m.book.large i hi) (m.wk.nn _ hi)]
  linarith only [v,m.last,e₀]

def job (t₀ Λ ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff t₀ Λ ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)

lemma sum_rate (ez : e ≤ z) (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c e z A a.Q Q) (q' : Grant G X Y w t q c e z B₀ a.O Q) :
    (∑ i ∈ tail Y t,rem w t i * job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sq_bound m.survey cap nn nk u ez m.low p' m.len m.gap s) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' ez m.low q' m.len m.gap) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-R-0.24999*k-P-(γ*E+ν*J)) by linarith only [cost m cheap]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff field
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (ez : e ≤ z) (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (claim : Suffices t₀ Λ K A B₀ Q n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R
  let cost := job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c e z A a.Q Q := by
    refine ⟨claim.2.1,claim.1.2.2.1,claim.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c e z B₀ a.O Q := by
    refine ⟨claim.2.2.1,claim.1.2.2.2.1,claim.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m ez cheap s cp nn claim.1 nx ux ny uy bp bq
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

end Canal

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

namespace Delta17
open Strong Infer Canal

variable {δ γ ν β z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b M Y v i L R H₀ t₀ Λ K : ℝ}

def den (U a t k f : ℝ) := a*f+t*k*(1-f*U)
def hit (U t k f : ℝ) := t*k*(1-f*U)
def base (p o : ℝ) := (1-p)*(0.75001+0.24999*o)
def off (p o : ℝ) := (1-p)*(0.5+0.5*o)
def al (p o U a t k f : ℝ) :=
  off p o*den U a t k f+p*hit U t k f
def total (p o U a t k f : ℝ) :=
  base p o*den U a t k f+p*hit U t k f
def share (p a k : ℝ) := p*a*k

structure Mix (p t o U a k f : ℝ) : Prop where
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  la : 1 ≤ a
  pk : 0 < k
  uk : k*U ≤ 1
  pu : 0 < U
  nf : 0 ≤ f
  uf : f*U ≤ 1

namespace Mix
variable (m : Mix p t o U a k f)
include m
lemma pa : 0 < a := zero_lt_one.trans_le m.la
lemma up : p ≤ 1 := m.pt.trans m.ut
lemma pk' : 0 < t*k := mul_pos m.nt m.pk
lemma tk : t*k*U ≤ a := by
  rw [mul_assoc]
  exact ((mul_le_of_le_one_left (mul_nonneg m.pk.le m.pu.le) m.ut).trans m.uk).trans m.la
lemma nh : 0 ≤ hit U t k f := mul_nonneg m.pk'.le (sub_nonneg.mpr m.uf)
lemma size : t*k ≤ den U a t k f := by
  unfold den
  linarith only [mul_le_mul_of_nonneg_right m.tk m.nf]
lemma positive : 0 < den U a t k f := m.pk'.trans_le m.size

lemma affordable : share p a k ≤ a*den U a t k f := by
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right m.pt m.pk.le).trans m.size) m.pa.le
  unfold share
  linarith only [h]


lemma outer (j : Point δ z γ ν β c k e P B F J u h f r)
    (uc : c*U ≤ 1) (vv : (1-δ+F)*U ≤ 1) :
    den U a t k f * (r-a*P/(t*k)) ≤ hit U t k f*(1-(γ*u+ν*h+β*max 0 (f-z)))+a*B := by
  have e : t*k/a ≤ 1/U := by
    rw [div_le_div_iff₀ m.pa m.pu,one_mul]
    exact m.tk
  have l := j.test (t*k/a) (1/U) (div_pos m.pk' m.pa)
    e ((le_div_iff₀ m.pu).mpr uc) ((le_div_iff₀ m.pu).mpr vv)
  simp only [denom,show f/(1/U)=f*U by rw [div_div_eq_mul_div,div_one]] at l
  rw [div_div_eq_mul_div,mul_comm P a] at l
  have h := mul_le_mul_of_nonneg_left l m.pa.le
  have k1 : a*(t*k/a)=t*k := mul_div_cancel₀ _ m.pa.ne'
  unfold den hit
  rw [mul_add a _ B,← mul_assoc,← mul_assoc,mul_add a f,
    ← mul_assoc a (t*k/a),k1] at h
  exact h


lemma cash (j : Point δ z γ ν β c k e P B F J u h f r) (np : 0 ≤ P)
    (uc : c*U ≤ 1) (vv : (1-δ+F)*U ≤ 1) :
    k*den U a t k f*r ≤ a*P*den U a t k f + share p a k*B +
      k*(total p o U a t k f-al p o U a t k f*(γ*u+ν*h+β*max 0 (f-z))) := by
  have cap := j.cap
  have lg := j.large
  have f₁ := mul_le_mul_of_nonneg_left (m.outer j uc vv) (mul_nonneg m.np m.pk.le)
  have f₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.pt m.pk.le) (mul_nonneg
    (mul_nonneg m.positive.le m.pa.le) np)
  have p : p*k*(den U a t k f*(a*P/(t*k))) ≤ a*P*den U a t k f := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ m.pk']
    linarith only [f₂]
  have c₁ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) m.no)
  have c₂ := mul_le_mul_of_nonneg_left lg
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  unfold total al share base off

  linarith only [f₁,p,c₁,c₂]

lemma al_nn : 0 ≤ al p o U a t k f := by
  unfold al off
  exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr m.up)
    (by linarith only [m.no])) m.positive.le) (mul_nonneg m.np m.nh)

end Mix

lemma balance {W a A B C D K N O b₁ : ℝ}
    (pw : 0 < W) (nh : 0 ≤ h) (nu : 0 ≤ u) (nJ : 0 ≤ J)
    (nk : 0 ≤ k) (nb : 0 ≤ B) (nβ : 0 ≤ β) (ny : 0 ≤ Y)
    (ub : b₁ ≤ max 0 (f-z))
    (mix : k*W*r ≤ a*P*W+K*(γ*E+ν*J)+k*(A-B*(γ*u+ν*h+β*max 0 (f-z))))
    (one : 0 ≤ W*C-(k*A+K*γ*E)+k*(B+W*Y)*β*b₁)
    (two : 0 ≤ W*D+B*γ)
    (three : 0 ≤ W*O+B*ν*k)
    (four : 0 ≤ W*N-K*ν) :
    k*r ≤ a*P+C+k*D*u+O*h+N*J+k*Y*β*max 0 (f-z) := by
  apply le_of_mul_le_mul_left _ pw
  have z := mul_le_mul_of_nonneg_left ub
    (mul_nonneg (mul_nonneg nk (add_nonneg nb (mul_nonneg pw.le ny))) nβ)
  linarith only [mix,z,one,mul_nonneg (mul_nonneg nk nu) two,mul_nonneg three nh,mul_nonneg four nJ]



open Bay (overall)
open Swell (mark slope)
variable {m v₁ v₂ D₀ t₁ : ℝ}

def quote (t₀ Λ K δ z k T n H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L-0.24999*k) -
    overall s b*(v*z*c+(w*z)^2*n) - m*(3.5*δ)*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)

def test (t₀ Λ δ z k e s b w v₁ v₂ x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2*y-f) +
    Bay.charge s b x y*(w*z+v₁*(1-k+e-f)+v₂*(1-k-z+2*e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)

def primary (t₀ Λ K δ z k e T γ β n H₀ L U s b m M Y w v j p o t x y i v₁ v₂ t₁ f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den U a t k f
  W*(quote t₀ Λ K δ z k T n H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v₁ v₂ x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o U a t k f + share p a k * γ * E) +
        k*(al p o U a t k f+W*Y)*β*(t₁*(f-z))

def secondary (t₀ Λ δ z k T γ U s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den U a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o U a t k f*γ

def third (t₀ k ν U s b M Y v₁ v₂ j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den U a t k f*(k*(M + 2*t₀*s*x + ν*Y-Bay.charge s b x y*(v₁+v₂))-i*f)+al p o U a t k f*ν*k

def fourth (t₀ k ν U s b M Y D₀ j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den U a t k f*(M-overall s b*D₀ + 2*t₀*s + ν*a-i)-share p a k * ν

structure Pass (t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ j p o t x y i v₁ v₂ t₁ f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  lt₁ : 0 ≤ t₁
  ut₁ : t₁ ≤ 1
  line : Accept (w*z) (v*z) D₀ (z-e) (1-k+e-f) f v₁ v₂
  first : 0 ≤ primary t₀ Λ K δ z k e T γ β n H₀ L U s b m M Y w v j p o t x y i v₁ v₂ t₁ f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ β n H₀ L U s b m M Y w v j p o t x y i v₁ v₂ t₁ f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ U s b m Y j p o t x y f
  three : 0 ≤ third t₀ k ν U s b M Y v₁ v₂ j p o t x y i f
  four : 0 ≤ fourth t₀ k ν U s b M Y D₀ j p t i f

structure Table (t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  nD : 0 ≤ D₀
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1+z-k → ∃ j p o t x y i v₁ v₂ t₁,
    Pass t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ j p o t x y i v₁ v₂ t₁ f

def award (t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote t₀ Λ K δ z k T n H₀ L s b m M Y w v 0 + test t₀ Λ δ z k e s b w v₁ v₂ x y 0 f +
      mark t₀ Λ δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope t₀ Λ δ z T γ s b m Y x y*u +
    k*(M + 2*t₀*s*x + ν*Y-Bay.charge s b x y*(v₁+v₂))*h +
    (M-overall s b*D₀ + 2*t₀*s + ν*(1+2*Y))*J + k*Y*β*max 0 (f-z)

lemma net
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote t₀ Λ K δ z k T n H₀ L s b m M Y w v j + test t₀ Λ δ z k e s b w v₁ v₂ x y i f +
        mark t₀ Λ δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope t₀ Λ δ z T γ s b m Y x y*u+
      (k*(M + 2*t₀*s*x + ν*Y-Bay.charge s b x y*(v₁+v₂))-i*f)*h+
      (M-overall s b*D₀ + 2*t₀*s + ν*(1+2*Y+j)-i)*J+k*Y*β*max 0 (f-z)) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma inner {a b c d x y : ℝ} (n : 0 ≤ E) (u : E ≤ T)
    (l : 0 ≤ a*(b+c*0) - (x+y*0)+d) (h : 0 ≤ a*(b+c*T) - (x+y*T)+d) :
    0 ≤ a*(b+c*E) - (x+y*E)+d := by
  rcases le_total 0 (a*c-y) with i|i
  · linarith only [l,mul_nonneg n i]
  linarith only [h,mul_le_mul_of_nonpos_left u i]

structure Stage (δ z k e T γ ν β U H₀ c E J P F H : ℝ) : Prop where
  pd : 0 < δ
  nz : 0 ≤ z
  pk : 0 < k
  uk : k*U ≤ 1
  pu : 0 < U
  ez : e ≤ z
  pg : 0 < γ
  nv : 0 ≤ ν
  nb : 0 ≤ β
  uc : c*U ≤ 1
  edge : c+k=1+z
  nE : 0 ≤ E
  et : E ≤ T
  nJ : 0 ≤ J
  np : 0 ≤ P
  var : (1-δ+F)*U ≤ 1
  small : H ≤ H₀

lemma proceed (d : Stage δ z k e T γ ν β U H₀ c E J P F H)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (r₀ : Point δ z γ ν β c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ j p o t x y i v₁ v₂ t₁ f) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u := by
  have g : Mix p t o U (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,d.pu,r₀.zero,
      (mul_le_mul_of_nonneg_right r₀.full d.pu.le).trans d.uc⟩
  have v := g.cash r₀ d.np d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  have aa : t₁*(f-z) ≤ max 0 (f-z) :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) p₀.lt₁).trans
      (mul_le_of_le_one_left (le_max_left ..) p₀.ut₁)
  apply net common p₀.ni p₀.nj tight
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le g.al_nn d.nb ny aa v
    (inner d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


def menu (δ z s b m M Y v : ℝ) : Rates :=
  { S := s, B := b/2, L := m*(3.5*δ), H := M, Y := Y,
    Q := v*z, O := v*z }

open Strong.Sample (sqFee roundFee)

lemma settle (g : Stage δ z k e T γ ν β U H₀ c E J P F H)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u) :
    let q := max 0 (w*z+v₁*(1-k+e-f-h)+v₂*(1-k-z+2*e-f-h))
    let m₀ := menu δ z s b m M Y v
    k*(r-tariff t₀ Λ ν β z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) D₀ n m₀ δ z γ c k T E P (γ*E+ν*J) J F H L ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have r₁ : w*z+v₁*(1-k+e-f-h)+v₂*(1-k-z+2*e-f-h) ≤ q := le_max_right ..
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ Bay.charge s b x y by unfold Bay.charge; positivity))
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,Swell.slope,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,roundFee,zero_mul,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,v₀]

theorem deliver (g : Stage δ z k e T γ ν β U H₀ c E J P F H)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (tab : Table t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) D₀ n (menu δ z s b m M Y v)
       δ z γ ν β c k e T E P (γ*E+ν*J) J F H L := by
  have w₀ := mul_nonneg tab.nw g.nz
  have q := mul_nonneg tab.nv g.nz
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm (mul_nonneg (by norm_num) g.pd.le),
    tab.nM,tab.nY,le_rfl⟩,sq_nonneg _,sq_nonneg _,tab.nD,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,v₁,v₂,t₁,d⟩ := tab.get f r₀.zero (by linarith only [g.edge,r₀.full])
  have p₁ := fit w₀ q tab.nD g.ez r₀.zero r₀.extra g.edge d.line
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM d.nx d.ny (proceed g tight r₀ tab.nY d)⟩

end Delta17

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Juniper
open Bloom Packet617.Willow
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}

lemma twentyNine (M : Core G 20 X a) (za : 3*a < 20) (pa : 6 ≤ a)
    (sub : A ⊆ X) (n : A.card=20) (small : mass Gᶜ A ≤ 2*9)
    (mi : ∀ i ∈ X,20+3 ≤ deg G X i+1)
    (inner : 20 ≤ (∑ j ∈ A,tax G X 20 3 j)+2*3+1) : False := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have pr := pressure M sub n si na b mi inner cover
  have ha : a = 6 := by omega
  rw [ha] at pr na
  have h : limit 20 3 6+(6+2)*3 ≤ 62 := by decide
  let R i := (row G (X\A) I i).card + deg G A i
  have tot : 20*6 ≤ (∑ i ∈ I,R i)+41 := by
    unfold R
    rw [sum_add_distrib]
    unfold cnt at pr
    omega
  let P := I.filter (fun i => 2 ≤ deg G A i)
  let Q := P.filter (fun i => 3 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have sq : Q ⊆ P := filter_subset ..
  have low (i) (hi : i ∈ I\P) : deg G A i ≤ 1 := by
    by_contra! u
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have e : (∑ i ∈ I\P,R i) ≤ (I\P).card*20 := by
    apply sum_le_card_nsmul
    intro i hi
    have u := M.cl _ ((row_sub G _ _ _).trans sdiff_subset) (w.row_cl (mem_sdiff.mp hi).1)
    have := low _ hi
    unfold R
    omega
  have reg (i) (hi : i ∈ P) : R i ≤ 11 :=
    row_bound M n small si b f (sp hi) (mem_filter.mp hi).2
  have k := sum_sdiff (f:=R) sp
  have ce := card_sdiff_add_card_eq_card sp
  have lp : 4 ≤ P.card := by
    have l := mixed M n small (sp.trans si)
    have m := cnt_sdiff (G:=G) sp A
    have u := cnt_ub G (I\P) A _ low
    by_contra! z
    have p : P.card^2 ≤ 3*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have up : P.card ≤ 4 := by
    have o : (∑ i ∈ P,R i) ≤ P.card*11 := sum_le_card_nsmul _ _ _ reg
    omega
  have lq : 4 ≤ Q.card := by
    have l := mixed M n small ((sq.trans sp).trans si)
    have m := cnt_sdiff (G:=G) sp A
    have j := cnt_sdiff (G:=G) sq A
    have s := card_sdiff_add_card_eq_card sq
    have u := cnt_ub G (I\P) A _ low
    have v := cnt_ub G (P\Q) A 2 fun i hi => by
      by_contra! z
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩)
    by_contra! z
    have p : Q.card^2 ≤ 3*Q.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have eq : Q=P := eq_of_subset_of_card_le sq (by omega)
  have le (i) (hi : i ∈ P) : (row G (X\A) I i).card ≤ 4 := by
    have t := Bloom.charge M n small si b f (sp hi)
    have h := (mem_filter.mp (eq.symm ▸ hi : i ∈ Q)).2
    linarith only [t,Nat.mul_le_mul_left (row G (X\A) I i).card h]
  have l := mixed M n small (sp.trans si)
  have j : P.card^2 ≤ 4*P.card := by rw [pow_two];exact Nat.mul_le_mul_right _ up
  have o : (∑ i ∈ P,R i) ≤ P.card*4+cnt G P A := by
    simp only [R,sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_card_nsmul _ _ _ le) _
  omega

end Juniper

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Sumac
open Local617 Quartz Gem Willow Arcs
variable {i j : V} {N : SimpleGraph V} {Z H I h U A B : ℕ} {pay : Gate}

lemma save (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (em : (mid D Y).card=0) (eh : (high D Y).card=h)
    (wc : Local N X Y r Z I) (p : 0 < I) :
    h*(r+1-(Z+h))+1-I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i := by
  let C := low D Y
  let T := high D Y
  let R := r+1-(Z+h)
  let w := excess N X r Z
  let f := loadAt D (fromGraph N) Y
  let g i := max 0 ((R:ℝ)-f i-w i)
  have u : ∀ e ∈ D.E,D.fst e ∈ T := by
    intro e he
    refine mem_filter.mpr ⟨m.left _ he,lt_of_le_of_ne (m.up he) ?_⟩
    intro z
    have t : D.fst e ∈ mid D Y := mem_filter.mpr ⟨m.left _ he,z.symm⟩
    rw [card_eq_zero.mp em] at t
    exact notMem_empty _ t
  have v : ∀ e ∈ D.E,D.snd e ∈ C := by
    intro e he
    have a := (mem_filter.mp (u _ he)).2
    exact mem_filter.mpr ⟨m.right _ he,by linarith only [a,m.exact _ he]⟩
  have lowpay (i) (hi : i ∈ C) : 2*gather D.E D.snd D.wt i*w i ≤ w i := by
    have a := (mem_filter.mp hi).2
    rw [m.snd_low a]
    linarith only [mul_le_mul_of_nonneg_right a.le (excess_nn mi _ (s (mem_filter.mp hi).1))]
  have highpay (i) (hi : i ∈ T) : (R:ℝ) ≤ f i + w i + 2*gather D.E D.fst D.wt i*g i := by
    have a := (mem_filter.mp hi).2
    rw [m.fst_high a]
    have z : 0 ≤ g i := le_max_left ..
    have t : (R:ℝ)-f i-w i ≤ g i := le_max_right ..
    linarith only [t,mul_le_mul_of_nonneg_right a.le z]
  have point (e) (he : e ∈ D.E) : g (D.fst e) ≤ w (D.snd e) := by
    have t := m.right _ he
    have z := (mem_filter.mp (u _ he)).2
    have e₀ := (mem_filter.mp (v _ he)).2
    have b := Quartz.pair (Z:=Z) M ((show C ⊆ Y from filter_subset ..).trans s)
      (s (m.left _ he)) (s t) (fun x => z.not_ge (mem_filter.mp x).2.le) (m.gap _ he)
      (fun _ hj => (fromGraph N).sym (m.linked hj t e₀.le))
    have eq : C.card+h=r+Z := by
      have x := partition_card D Y
      rw [ny,em,eh] at x
      simpa only [Nat.add_zero] using x
    have a := excess_nn mi _ (s (m.left _ he))
    have c := excess_nn mi _ (s t)
    unfold g R f loadAt w
    rw [max_le_iff,remMax]
    rify at eq
    push_cast
    exact ⟨c,by rcases max_choice (0:ℝ) (↑r+1-(↑Z+↑h)) with l|l <;>
      linarith only [a,b,c,l,eq,Nat.cast_nonneg (α:=ℝ) (Pool.holes (fromGraph N) C (D.fst e)).card]⟩
  have money : (∑ i ∈ T,2*gather D.E D.fst D.wt i*g i) ≤
      ∑ i ∈ C,2*gather D.E D.snd D.wt i*w i := by
    simp only [mul_assoc,← mul_sum,gather_sum u,gather_sum v]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (point e he) (m.pos.nn _ he)) (by norm_num)
  have x := sum_le_sum highpay
  have y := sum_le_sum lowpay
  have t := wc.resolve_left p.ne'
  rw [split_sum D Y,card_eq_zero.mp em,sum_empty,add_zero] at t
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at x
  change T.card=h at eh
  rw [eh] at x
  change h*R+1-I ≤ ∑ i ∈ T,f i
  have b : (↑(h*R):ℝ)< (I:ℝ) + ↑(∑ i ∈ T,f i) := by
    rw [Nat.cast_mul,Nat.cast_sum]
    linarith only [money,x,y,t]
  have e := Nat.cast_lt (α:=ℝ) |>.mp (by rw [Nat.cast_add]; exact b : ((h*R:ℕ):ℝ)< ↑(I+∑ i ∈ T,f i))
  omega


def rate (r : ℕ) := if r=17 then 1103 else 916
def toll (r t : ℕ) :=
  let j := min t 9
  (rate r*j-900)/(r+2+j)

def Good (r a : ℕ) := r=17 ∨ r=18 ∨ (r=19 ∧ 9 ≤ a)
def scout (r Z a : ℕ) := Z=2 ∧ Good r a

lemma prorate (lo : 17 ≤ r) (up : r ≤ 19) (t : ℕ) :
    (if t=0 then 0 else 900)+(r+2+t)*toll r t ≤ rate r*t := by
  by_cases e : t=0
  · simp [e,toll]
  have small : ∀ u : ℕ, 1 ≤ u → u ≤ 9 → 900+(r+2+u)*toll r u ≤ rate r*u := by
    have c : (List.range 10).all (fun u => decide (u=0 ∨ 900+(r+2+u)*toll r u ≤ rate r*u)) := by
      interval_cases r <;> decide +kernel
    rw [List.all_eq_true] at c
    intro i l v
    exact (of_decide_eq_true (c i (List.mem_range.mpr (by omega)))).resolve_left (by omega)
  rw [ite_eq_right e]
  by_cases h : t ≤ 9
  · exact small t (by omega) h
  have eq : toll r t=toll r 9 := by simp only [toll,min_eq_right (show 9 ≤ t by omega),min_self]
  rw [eq]
  have w : toll r 9 ≤ rate r := by interval_cases r <;> decide
  have : 9+(t-9)=t := by omega
  linarith only [small 9 (by decide) le_rfl,Nat.mul_le_mul_left (t-9) w,
    congrArg (rate r * ·) this,congrArg (· * toll r 9) this]

lemma cheap (l : 6 ≤ a) (z : 2*a < r) (g : Good r a) :
    rate r*Bloom.limit r 2 a < (a*r+1)*900 := by
  have k : a ≤ 9 := by unfold Good at g;omega
  rcases g with rfl|rfl|⟨rfl,p⟩ <;> interval_cases a <;> decide +kernel

def Survey (N : SimpleGraph V) (X Y : Finset V) (r Z a : ℕ) :=
  scout r Z a → (∑ i ∈ Y,toll r (tax N X r Z i)) < 900

lemma select_low (M : Core N r X a) (l : 6 ≤ a) (z : 2*a < r) (g : Good r a)
    (mi : ∀ i ∈ X,r+2 ≤ deg N X i+1) :
    ∃ x ∈ X,(block N X x).card=r+2 ∧ Survey N X (block N X x) r 2 a := by
  let t := tax N X r 2
  let w i := toll r (t i)
  let u i := if t i = 0 then 0 else 900
  have g' : 17 ≤ r ∧ r ≤ 19 := by unfold Good at g;omega
  have v : (∑ i ∈ X,(u i+∑ j ∈ block N X i,w j)) < ∑ _ ∈ X,900 := by
    rw [sum_add_distrib,Willow.double,← sum_add_distrib,sum_const,smul_eq_mul,M.n]
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_left _ (Willow.cost M mi)).trans_lt (cheap l z g))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show deg N X i+1=r+2+t i from (Nat.add_sub_of_le (mi i hi)).symm]
    exact prorate g'.1 g'.2 _
  obtain ⟨i,hi,b⟩ := exists_lt_of_sum_lt v
  have f : t i = 0 := by
    by_contra n
    rw [show u i=900 by simp [u,n]] at b
    omega
  refine ⟨i,hi,?_,fun _ => ?_⟩
  · rw [block_card]
    have := mi i hi
    dsimp [t,tax] at f
    omega
  exact lt_of_le_of_lt (Nat.le_add_left ..) b

lemma isolate (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) 
    (e : (high D Y).card = 0) :
    let k := (mid D Y).card
    2*(r-1)*Z+3*k ≤ k^2+2*a := by
  intro k
  let T := mid D Y
  let C := low D Y
  have dj : Disjoint C T := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  have z : cnt Nᶜ T C=0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← Pool.card_holes,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun j hj => (mem_filter.mp hj).2
      ((fromGraph N).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 (mem_filter.mp hi).2.le))
  have w : (C∪T).card=r+Z := by
    have y := partition_card D Y
    rw [ny,e] at y
    rw [card_union_of_disjoint dj]
    simpa only [Nat.add_zero] using y
  have v := M.pal.small_mass (C∪T)
  rw [w,mass_union _ dj,z,Launch.complement m.full] at v
  have l := floor_mass (M.cap.mono ((show T ⊆ Y from filter_subset ..).trans s)) 1
  have t := mass_compl N T
  change 2*(r-1)*Z+3*T.card ≤ T.card^2+2*a
  linarith only [t,v,l]


open Pool Jewel


def ban (r Z k h : ℕ) : Bool :=
  decide (Z=2 ∧ ((17 ≤ r ∧ r ≤ 19 ∧ k=9 ∧ h=0) ∨ (r=17 ∧ k=6 ∧ h=1)))

def bill (r p S : ℕ) := (List.range 10).all fun i => (List.range 10).all fun j =>
  decide (i+j < p ∨ S ≤ toll r i+toll r j)

lemma bill_ok (b : ban r Z k h) :
    ∃ t,1800 ≤ k*t ∧ r+1 ≤ 9+(Z+k+h) ∧ bill r (r+1-(Z+k+h)) t := by
  rw [ban,decide_eq_true_eq] at b
  rcases b with ⟨rfl,⟨l,u,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
  · refine ⟨200,by decide,by omega,?_⟩
    interval_cases r <;> decide +kernel
  exact ⟨300,by decide,by decide,by decide +kernel⟩

lemma owes {i j S p : ℕ} (v : bill r p S) (l : p ≤ 9) (a : p ≤ i+j) :
    S ≤ toll r i+toll r j := by
  simp only [bill,List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
  have h := (v (min i 9) (by omega) (min j 9) (by omega)).resolve_left (by omega)
  simpa only [toll,min_assoc,min_self] using h

open Jewel
lemma avoid (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (sv : Survey N X Y r Z a) (b : ban r Z k h) : False := by
  have go : scout r Z a := by
    rw [ban,decide_eq_true_eq] at b
    refine ⟨b.1,?_⟩
    rcases b with ⟨rfl,⟨l,u,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    · rcases show r=17 ∨ r=18 ∨ r=19 by omega with t|t|rfl
      · exact Or.inl t
      · exact Or.inr (Or.inl t)
      have := isolate m M s ny eh
      rw [em] at this
      exact Or.inr (Or.inr ⟨rfl,by norm_num at this;omega⟩)
    exact Or.inl rfl
  obtain ⟨t,u,w,v⟩ := bill_ok b
  let f i := (toll r (tax N X r Z i):ℝ)
  have highsum : (∑ i ∈ Y,f i)<900 := by unfold f; exact_mod_cast sv go
  have y := sum_le_sum (s:=Y) fun i hi =>
    mul_le_mul_of_nonneg_right (Willow.cap m i) (show 0 ≤ f i by dsimp [f]; positivity)
  rw [← mul_sum] at y
  have e : (k:ℝ)/4*t ≤ ∑ i ∈ Y,(core D).pay i*f i := by
    rw [← em,← core_total m,Arcs.total,sum_mul,Arcs.pay,(core_ready m).integrate]
    apply sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ ((core_ready m).pos.nn _ hi)
    obtain ⟨p₁,p₂⟩ := core_within m i hi
    have q := core_ready m
    have j := q.left _ hi
    have g := q.right _ hi
    let C := low D Y
    have l : C ⊆ Y := filter_subset ..
    have a := Quartz.pair (Z:=Z) M (l.trans s)
      (s j) (s g) (fun e => (mem_filter.mp e).2.ne (mem_filter.mp p₁).2)
      (q.gap _ hi) (fun _ e => (fromGraph N).sym (m.linked e g (mem_filter.mp p₂).2.le))
    have z : Pool.holes (fromGraph N) C ((core D).fst i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x e
      exact (mem_filter.mp e).2 ((fromGraph N).sym (m.linked (mem_filter.mp e).1 j (mem_filter.mp p₁).2.le))
    rw [z,card_empty,Nat.cast_zero] at a
    have d := partition_card D Y
    rw [ny,em,eh] at d
    have price (i) (hi : i ∈ Y) : excess N X r Z i = ↑(tax N X r Z i) := by
      unfold excess tax
      rw [Nat.cast_sub (mi i (s hi))]
      push_cast
      rfl
    rw [price _ j,price _ g] at a
    have c : r+1 ≤ tax N X r Z ((core D).fst i)+tax N X r Z ((core D).snd i)+(Z+k+h) := by
      change C.card+k+h=r+Z at d
      rify at d ⊢
      linarith only [a,d]
    unfold Arcs.cost f
    exact_mod_cast owes v (by omega) (by omega :
      r+1-(Z+k+h) ≤ tax N X r Z ((core D).fst i)+tax N X r Z ((core D).snd i))
  have p : (1800:ℝ) ≤ k*t := by exact_mod_cast u
  linarith only [highsum,y,e,p]


open Sprig Pool Wall
variable {n : ℕ} {o : Gem.State}

def full (r Z k h I : ℕ) :=
  if k=0 ∧ 0 < I then max (need r Z k h) (h*(r+1-(Z+h))+1-I) else need r Z k h

lemma full_ok (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (field : Arena D N Y r Z H k h) (wc : Local N X Y r Z I) :
    full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i := by
  unfold full
  split
  next e => exact max_le field.cost (save m M s ny mi (field.mid.trans e.1) field.high wc e.2)
  exact field.cost

def rescue (r Z k h I n : ℕ) (pay : Gate) :=
  let M := full r Z k h I
  let L := max (near r Z k h I) (M-(h-1)*n)
  decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n M (100000*Z+81500) && pay 81500 (base Z h L)

lemma rescue_ok [Fintype V] (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (paid : full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ loadAt D (fromGraph N) Y i)
    (nw : Nonneg Y w) (stop : Stop (fromGraph N) Y w δ Z pay)
    (nz : 0 < Z) (fu : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ n)
    (ok : rescue r Z k h I n pay) : False := by
  let L := max (near r Z k h I) (full r Z k h I-(h-1)*n)
  change (decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n (full r Z k h I) (100000*Z+81500) && pay 81500 (base Z h L)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,h₀,l₀⟩,c⟩,go⟩ := ok
  obtain ⟨hp,hb,LN,_,good⟩ := cover_ok c
  have lr := field.t
  have size := field.size
  have v : 1 ≤ r := by omega
  have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
  have sub : (low D Y).card ≤ r-1 := by omega
  have all : high D Y ∪ low D Y=Y := by
    simpa only [card_eq_zero.mp field.mid,empty_union,union_empty,union_comm] using (partition D Y).symm
  have b : Batch (fromGraph N) Y (high D Y) (low D Y) δ (r-1:ℕ) := by
    refine ⟨field.m.full,filter_subset ..,filter_subset ..,
      disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,
      pd,dr,?_,?_,Nat.cast_le.mpr sub⟩
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    rw [field.high]; exact Nat.cast_le.mpr hb
  have fl (i) (hi : i ∈ high D Y) : L ≤ loadAt D (fromGraph N) Y i :=
    max_le (lower i hi) (floor field.high paid fu hi)
  apply stop 81500 _ go
  apply Prize.weaken _ (compute h₀ l₀)
  rw [← field.high]
  refine win b ud all nw (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl _ hi))
    (fun i hi => Nat.cast_le.mpr (fu _ hi)) (M:=(full r Z 0 h I:ℝ)) ?_ (by unfold unit; positivity) ?_
  · have t := Nat.cast_le (α:=ℝ) |>.mpr paid
    rw [Nat.cast_sum] at t
    exact t
  rw [field.high]
  simpa using good

def done (r Z H k h A B I : ℕ) (pay : Gate) (o : State) : Bool :=
  let M := full r Z k h I
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (100000*Z+A) o ||
    (decide (B ≠ 0) && Gem.cover (r-1) k h o.L (if o.j=0 then o.c else n) M (100000*Z+B)) ||
    rescue r Z k h I (if o.j=0 then o.c else n) pay

def walk (r Z H k h A B I : ℕ) (pay : Gate) : ℕ → State → Bool
  | 0,o => done r Z H k h A B I pay o
  | d+1,o => done r Z H k h A B I pay o ||
    children o (100000*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B I pay d)

lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (paid : full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (Pine.raised r Z k h B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B I pay d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (full r Z k h I) (100000*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (full r Z k h I) (100000*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have cc := paid
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (Pine.raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply Pine.wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(full r Z k h I)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  have complete (o : State) (s : Ledger D (fromGraph N) Y o)
      (endp : done r Z H k h A B I pay o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with (((small|⟨v,f⟩)|reg)|⟨ne,c⟩)|aid
    · exact small.not_ge (s.budget field.m field.isolated field.size paid).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size paid reg)
    · exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
    exact rescue_ok pd ud rate field paid lower nw stop nz (s.upper field.m field.isolated field.size) aid
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  have top : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ r+Z-(k+h+1) := by
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  rcases run with (run|⟨ne,ok⟩)|aid
  case inr => exact rescue_ok pd ud rate field paid lower nw stop nz top aid
  case inl.inr => exact finalCase ne ok lower top
  induction d generalizing o with
  | zero => exact complete o s run
  | succ d ih =>
    rw [walk,Bool.or_eq_true] at run
    rcases run with r|r
    · exact complete o s r
    obtain ⟨a,sa,ta⟩ := children_ok s field.m field.isolated field.size lt r
    exact ih sa ta

def plan (r Z H U d k h I : ℕ) (pay : Gate) (p : ℕ × ℕ × ℕ × ℕ) :=
  let B := p.2.2.2
  let A := p.2.2.1
  let u := p.1
  let v := p.2.1
  pay u (strictBonus r Z k h U u) && pay v (strictBonus r Z k h u v) &&
    pay A (strictBonus r Z k h v A) && (decide (B=0) || pay B (Pine.raised r Z k h B)) &&
    (walk r Z H k h A B I pay d (origin h k) ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (full r Z k h I) (100000*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay)

def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 200000) && pay A (Pine.gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        ban r Z k h || decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h)))) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))

def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data

lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Local N X Y r Z I) (sv : Survey N X Y r Z a)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (Pine.reservoir m M s ny mi pd ud nz uu.1 l)
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+8 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 200000 := by exact_mod_cast uu.2
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+8 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (Pine.isolated_cost m M s ny nz za x.1)
  have q₀ := limit m M s mi ny rfl rfl wc
  have nb : ban r Z k h ≠ true := fun t => avoid m M s ny mi rfl rfl sv t
  have g := c.resolve_left (not_or.mpr ⟨nb,not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩⟩)
  have bound (L t : ℕ) (q : pay t (strictBonus r Z k h L t))
      (b : D.total ≤ unit (100000*Z+L)) :
      D.total < unit (100000*Z+t) := by
    by_contra! l
    exact stop t _ q (m.prize M s ny mi pd ud (by unfold unit; positivity) l _
      (Or.inr ⟨_,b,strict (by omega)⟩))
  let p := (data.getD k []).getD h (0,0,0,0)
  let A := p.2.2.1
  let B := p.2.2.2
  change plan r Z H U d k h I pay p = true at g
  simp only [plan,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨gu,gv⟩,ga⟩,gb⟩,gw⟩ := g
  have l := bound _ A ga (bound _ _ gv (bound _ _ gu lim.le).le).le
  have l' : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ) := by unfold unit at l; linarith only [l]
  have field : Arena D N Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gb
  exact complete pd ud rate field (full_ok m M s ny mi field wc) (Pine.middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl mi wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem first_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → Survey N X (block N X x) r Z a → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  intro wc sv
  let Y := block N X x
  have sub : Y ⊆ X := block_subset N hx
  obtain ⟨D,m⟩ := obtain_balanced (fromGraph N) Y
  have v : x ∈ Y := mem_insert_self ..
  have e : D.pay x=0 := m.center v (fun j hj =>
    (mem_filter.mp (show j ∈ Packet617.row (fromGraph N) X x by
      rw [fromGraph_row _ hx]; exact hj)).2)
  have l := P.core.cl (low D Y) ((filter_subset _ _).trans sub)
    (fun i hi j hj ne => (m.full i hi j hj).resolve_left ne)
  have u := partition_card D Y
  change Y.card=r+Z at ny
  rw [ny] at u
  have nr := P.core.hr
  by_cases large : Z+2 ≤ (mid D Y).card+(high D Y).card
  · exact (trial m P.core sub ny P.mi P.pd P.ud P.rate ⟨x,v,e⟩
      (fun A s => P.few A (s.trans sub)) P.nz za wc sv (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_,x,mem_filter.mpr ⟨v,by linarith⟩,ny,wc⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)


lemma first_clump [Fintype V] (lo : 6 ≤ a) (which : Z=2 → I=0) (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  by_cases go : scout r Z a
  · obtain ⟨rfl,g⟩ := go
    obtain ⟨i,hi,e,b⟩ := select_low P.core lo za g P.mi
    exact first_cluster P za ok hi e (Or.inl (which rfl)) b
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact first_cluster P za ok hx ny (Or.inl u) (fun z => (go z).elim)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact first_cluster P za ok hi j l (fun z => (go z).elim)



def enough (r Z H : ℕ) :=
  decide (H ≤ 3) || (decide (1 ≤ H) && (List.range (r/Z+1)).all fun a =>
    decide (a < 6 ∨ a < Z+3 ∨ r ≤ Z*a ∨ (H ≤ 4 ∧ 2*a+3 < r)) || Bloom.omitAt r Z a (H-1))

lemma enough_ok [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (lo : 6 ≤ a) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : enough r Z H) : Few N X r H := by
  simp only [enough,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at f
  rcases f with q|⟨p,v⟩
  · intro Y s t
    have e := M.three17 hr Y s t
    omega
  have u : a ≤ r/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm];exact za.le)
  rcases v a (List.mem_range.mpr (by omega)) with c|c
  · intro Y s t
    have e := M.four_missing (by omega) Y s t
    omega
  have w := Bloom.few M mi c
  rwa [Nat.sub_add_cancel p] at w

open Maple Larch

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, enough r Z H ∧ Trial r Z H I pay ∧ Willow.choice r Z I ∧ (Z=2 → I=0) ∧
    (∀ S T d E, Economy r Z I H S T d E → Support r Z H I S d E pay →
      Offer r Z H S d E pay)

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,h,c⟩ := ok
  have lo : 6 ≤ a := by
    have := M.lo
    by_contra! b
    obtain rfl : a=5 := by omega
    exact no_five_core M (by omega)
  have P := set H (enough_ok M hr lo nz za pa mi f)
  obtain ⟨C,h,l,wc⟩ := first_clump lo h P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,w,b,t,y,e,_⟩ := Larch.gather P h l wc hr za pa
  exact c S T d E e y P o.toOrbit s hi di w b t


theorem nine {S E : ℕ} (b : Support 20 3 H I S 9 E pay) (u0 : 9 ≤ E) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) u0
  obtain ⟨h,l⟩ := mem_sdiff.mp q.out
  exact Juniper.twentyNine B.P.core B.za B.pa (insert_subset_iff.mpr ⟨h,q.sub⟩)
    ((card_insert_of_notMem l).trans q.n) q.small q.mi (q.inner B.P.core)

end Sumac

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}


namespace Home
open Advanced Certificate

def dHome : Window := ⟨19,6,4,0,13,7,17,6⟩
def gHome : Grid := ⟨9,6,5,5⟩
def cHome_0 : Chart := ⟨⟨4,1,1,1⟩, 0x5d144450e42e08814000001945a13c430e02d084140240000000138420d82d084140240000000000000000000000000010000000000000000000000000000000000000000000000000000000000000e400088000000000000000430e02c070110000000000138420d82a07011024000000000000000000001102401000001243d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270641102400000000000000000000110240100000000000cc250640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def cHome_1 : Chart := ⟨⟨5,4,0,1⟩, 0x7b1a453000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000004f0000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c010000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000003c01⟩
def sheetsHome : List Chart := [cHome_0, cHome_1]


/- Check each value of b separately, so the kernel can discard temporary
   reductions after each row. -/
def chartRow (c : Chart) (b : ℕ) : Bool :=
  every (dHome.u+1) fun e =>
  every gHome.tmax fun x =>
  every gHome.ulen fun y =>
    let T := 1+x
    let U := gHome.ustart+y
    let n := rawValue dHome gHome c b e T U
    if n = 0 then true else Advanced.checkLine dHome c.L b e T U (n-1)

lemma rows_succ {f : ℕ → Bool} {n : ℕ} (a : every n f = true) (t : f n = true) :
    every (n+1) f = true := by
  change (f n && every n f) = true
  exact Bool.and_eq_true_iff.mpr ⟨t, a⟩

lemma rows_ten (c : Chart)
    (h0 : chartRow c 0 = true)
    (h1 : chartRow c 1 = true)
    (h2 : chartRow c 2 = true)
    (h3 : chartRow c 3 = true)
    (h4 : chartRow c 4 = true)
    (h5 : chartRow c 5 = true)
    (h6 : chartRow c 6 = true)
    (h7 : chartRow c 7 = true)
    (h8 : chartRow c 8 = true)
    (h9 : chartRow c 9 = true) :
    Advanced.checkChart dHome gHome c = true := by
  change every 10 (chartRow c) = true
  have e0 : every 0 (chartRow c) = true := rfl
  have e1 := rows_succ e0 h0
  have e2 := rows_succ e1 h1
  have e3 := rows_succ e2 h2
  have e4 := rows_succ e3 h3
  have e5 := rows_succ e4 h4
  have e6 := rows_succ e5 h5
  have e7 := rows_succ e6 h6
  have e8 := rows_succ e7 h7
  have e9 := rows_succ e8 h8
  exact rows_succ e9 h9

theorem home_0_0 : chartRow cHome_0 0 = true := by decide +kernel
theorem home_0_1 : chartRow cHome_0 1 = true := by decide +kernel
theorem home_0_2 : chartRow cHome_0 2 = true := by decide +kernel
theorem home_0_3 : chartRow cHome_0 3 = true := by decide +kernel
theorem home_0_4 : chartRow cHome_0 4 = true := by decide +kernel
theorem home_0_5 : chartRow cHome_0 5 = true := by decide +kernel
theorem home_0_6 : chartRow cHome_0 6 = true := by decide +kernel
theorem home_0_7 : chartRow cHome_0 7 = true := by decide +kernel
theorem home_0_8 : chartRow cHome_0 8 = true := by decide +kernel
theorem home_0_9 : chartRow cHome_0 9 = true := by decide +kernel

lemma sheet_0 : Advanced.checkChart dHome gHome cHome_0 = true :=
  rows_ten _ home_0_0 home_0_1 home_0_2 home_0_3 home_0_4
    home_0_5 home_0_6 home_0_7 home_0_8 home_0_9

theorem home_1_0 : chartRow cHome_1 0 = true := by decide +kernel
theorem home_1_1 : chartRow cHome_1 1 = true := by decide +kernel
theorem home_1_2 : chartRow cHome_1 2 = true := by decide +kernel
theorem home_1_3 : chartRow cHome_1 3 = true := by decide +kernel
theorem home_1_4 : chartRow cHome_1 4 = true := by decide +kernel
theorem home_1_5 : chartRow cHome_1 5 = true := by decide +kernel
theorem home_1_6 : chartRow cHome_1 6 = true := by decide +kernel
theorem home_1_7 : chartRow cHome_1 7 = true := by decide +kernel
theorem home_1_8 : chartRow cHome_1 8 = true := by decide +kernel
theorem home_1_9 : chartRow cHome_1 9 = true := by decide +kernel

lemma sheet_1 : Advanced.checkChart dHome gHome cHome_1 = true :=
  rows_ten _ home_1_0 home_1_1 home_1_2 home_1_3 home_1_4
    home_1_5 home_1_6 home_1_7 home_1_8 home_1_9

theorem charts : sheetsHome.all (Advanced.checkChart dHome gHome) = true := by
  simp only [sheetsHome, List.all_cons, sheet_0, sheet_1]
  rfl
theorem list : Advanced.allProfiles dHome gHome sheetsHome (eBudget dHome) = true := by decide +kernel

theorem nineteen (M : Core G 19 X a) (za : 3*a < 19) (pa : 6 ≤ a)
    (mi : ∀ i ∈ X,19+3 ≤ deg G X i+1) : False := by
  obtain rfl : a=6 := by omega
  have n : X.card=115 := M.n
  have f := M.four_missing (by decide)
  have m := M.pay
  have p : PairBound G X 76 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have low : ∀ i ∈ X,21 ≤ deg G X i := fun i hi => by have := mi _ hi;omega
  obtain ⟨I,sz,ec⟩ := econ_exists (u:=0) low M.cap
    (layers_avail low (M.strict (b:=5) (by decide)) (by omega))
  obtain ⟨F,h⟩ := realize_pick dHome M.pal M.cl f (by decide) p
    n (show mass G X ≤ 21*X.card+17 by omega) (by decide) (by simp [dHome,n])
    (by decide) (by decide) sz ec
  exact automatic (by decide) charts list (h.hard f M.cap
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))

end Home

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Hatch
open Gem Maple Ash
variable {Z : ℕ}

def scale := 0x186a0

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+0x5fa*T ≤ 0x402*L ∧
    scale*(X*(0x4f6*r*L+454*r*X)+T*((0x7d0*r+0x410)*L+890*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))


def gate (r Z : ℕ) : Gate := fun A E => price r Z A 0x61a80 E

lemma test17z1 : Sumac.Trial 17 1 3 0 (gate 17 1) := by
  refine ⟨0x182b8,0x12430,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd66d,0xb13e,0xa907,0),(0x9858,0x6793,0x5d1e,0),(0x6896,0x2f95,0x23a7,0)],
    [],
    [(0,0,0,0),(0xf52e,0xf4b4,0xf4b3,0),(0xd304,0xafae,0xa85b,0),(0x9873,0x6aef,0x61be,0),(0x6bd9,0x3722,0x2cb7,0)],
    [(0xddd8,0xdd0f,0xdd0e,0),(0xe297,0xd4d0,0xd200,0),(0xb442,0x8ce8,0x851d,0),(0x8274,0x530e,0x49e0,0),(0x5dd9,0x28e9,0x1ed6,0)],
    [(0xcd3a,0xcc1f,0xcc1d,0),(0xd2c7,0xb1e1,0xab7e,0),(0x9b90,0x71b9,0x69c9,0),(0x7202,0x41e6,0x38f0,0)],
    [(0xbff6,0xbe88,0xbe85,0),(0xb743,0x9339,0x8c89,0),(0x8895,0x5d82,0x55aa,0),(0x66e4,0x3709,0x2e73,0)],
    [(0xb5ef,0xb1e5,0xb128,0),(0xa1a6,0x7bd1,0x7516,0),(0x7b10,0x4fc9,0x4835,0)],
    [(0xaf0d,0x9a6f,0x96d8,0),(0x91a4,0x6b1e,0x648b,0),(0x72d0,0x4831,0x4102,0)],
    [(0xaab3,0x8919,0x8384,0),(0x8705,0x60b9,0x5a71,0)],
    [(0x9da2,0x7bcd,0x7669,0),(0x81a1,0x5c53,0x5670,0)],
    [(0x95e7,0x74a6,0x6f90,0)],
    [(0x9362,0x7364,0x6eb1,0)]],?_⟩
  decide +kernel

lemma test17z2 : Sumac.Trial 17 2 4 0 (gate 17 2) := by
  refine ⟨0x23668,0x11f1c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x107d2,0xd463,0xcb0d,0),(0xd8ae,0x9eb1,0x9458,0),(0xb7f9,0x79b0,0x6eb6,0),(0xa4b9,0x6402,0x58b0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xfb84,0xfa7a,0xfa79,0),(0xfc2d,0xcbbd,0xc3a4,0),(0xd0fc,0x9b1b,0x9238,0),(0xb3da,0x7a7c,0x711d,0),(0xa3ef,0x68b8,0x5f1b,0)],
    [(0,0,0,0),(0xe5d0,0xe437,0xe434,0),(0xeac9,0xe036,0xde7d,0),(0xe141,0xafd8,0xa7fa,0),(0xbf08,0x89a0,0x8136,0),(0xaa43,0x7286,0x69cd,0),(0xa25b,0x69c0,0x60eb,0)],
    [(0,0,0,0),(0xd717,0xd4ee,0xd4e9,0xe5f7),(0xdda3,0xc3e4,0xbfea,0xecb9),(0xcca9,0x9b62,0x93e7,0),(0xb2f8,0x7ee4,0x770b,0),(0xa64d,0x70e1,0x68dd,0)],
    [(0,0,0,0),(0xcbd5,0xc91c,0xc915,0xde0a),(0xd3ee,0xae7f,0xa904,0),(0xbe14,0x8dd1,0x86d3,0),(0xac99,0x7a8d,0x7355,0),(0xa7de,0x7558,0x6e12,0)],
    [(0,0,0,0),(0,0,0,0),(0xcb9f,0x9f4e,0x9925,0),(0xb543,0x86be,0x804f,0),(0xabca,0x7c5b,0x75d0,0)],
    [(0,0,0,0),(0xbf4c,0xaf9f,0xad84,0),(0xc051,0x9575,0x8fc8,0),(0xb20f,0x85e2,0x800d,0),(0xb07c,0x842a,0x7e50,0)],
    [(0,0,0,0),(0xbde0,0xa4b3,0xa17f,0),(0xbab1,0x91e7,0x8cc3,0),(0xb461,0x8b0a,0x85d6,0)],
    [(0,0,0,0),(0xbf9f,0x9faf,0x9bd7,0),(0xbaa1,0x9469,0x8fd4,0),(0xbc35,0x961e,0x918d,0)],
    [(0xb4c7,0xadf2,0xad28,0),(0xc33d,0xa040,0x9c45,0),(0xc014,0x9cd8,0x98d6,0)],
    [(0xbb3a,0xac84,0xaaea,0),(0xc64f,0xa60c,0xa293,0),(0xcb0e,0xab24,0xa7b5,0)],
    [(0xc4cf,0xb0af,0xaea1,0),(0xcee7,0xb1b2,0xaebc,0)],
    [(0xd190,0xba60,0xb82a,0),(0xdd11,0xc32b,0xc0b5,0)],
    [(0xe0e1,0xc987,0xc774,0)],
    [(0xf248,0xde27,0xdc7e,0)]],?_⟩
  decide +kernel

lemma test18z1 : Sumac.Trial 18 1 3 0 (gate 18 1) := by
  refine ⟨0x14c08,0x122a0,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xcc63,0xb20c,0xac86,0),(0x9076,0x6b15,0x6378,0),(0x613b,0x33c6,0x2abc,0)],
    [],
    [(0,0,0,0),(0xf555,0xf50e,0xf50d,0),(0xca1a,0xb0f0,0xabf7,0),(0x913d,0x6e40,0x6783,0),(0x64c6,0x3aa0,0x32ae,0)],
    [(0xdf41,0xdec2,0xdec2,0),(0xe371,0xd6ad,0xd431,0),(0xacb5,0x8f57,0x89c6,0),(0x7b98,0x564c,0x4f63,0),(0x563b,0x2b45,0x2374,0)],
    [(0xcf1c,0xce62,0xce61,0),(0xca97,0xb31a,0xaebc,0),(0x94a8,0x746e,0x6e91,0),(0x6ade,0x444f,0x3d6d,0)],
    [(0xc1f2,0xc0fa,0xc0f8,0),(0xb008,0x951a,0x904c,0),(0x81aa,0x5fb3,0x59c2,0),(0x5edc,0x37eb,0x3136,0)],
    [(0xb7a9,0xb485,0xb3f8,0),(0x9ab1,0x7d83,0x7883,0),(0x7383,0x50bf,0x4ae2,0)],
    [(0xb02b,0x9cd7,0x9998,0),(0x8a50,0x6be4,0x66e0,0),(0x6a05,0x473f,0x4197,0)],
    [(0xa355,0x896b,0x853e,0),(0x7eb4,0x5fe1,0x5afc,0)],
    [(0x958a,0x7acd,0x76a9,0),(0x77ba,0x5936,0x5489,0)],
    [(0x8c78,0x71ab,0x6dac,0)],
    [(0x8802,0x6dc7,0x6a03,0)]],?_⟩
  decide +kernel

lemma test18z2 : Sumac.Trial 18 2 4 0 (gate 18 2) := by
  refine ⟨0x1c908,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xf238,0xce37,0xc7ee,0),(0xc3ab,0x98f3,0x919f,0),(0xa1bf,0x7263,0x6a60,0),(0x8b96,0x5952,0x50e6,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf8cd,0xf826,0xf825,0),(0xe9a7,0xc73d,0xc1a9,0),(0xbe7b,0x9659,0x8ff1,0),(0x9fa3,0x739e,0x6cac,0),(0x8c5c,0x5e00,0x56bc,0)],
    [(0,0,0,0),(0xe434,0xe32b,0xe329,0),(0xe890,0xde73,0xdcda,0),(0xd02b,0xabe3,0xa645,0),(0xacd5,0x842f,0x7df7,0),(0x954c,0x69dc,0x6345,0),(0x8900,0x5c24,0x555d,0)],
    [(0,0,0,0),(0xd5bc,0xd44e,0xd44b,0xe337),(0xdb79,0xc28f,0xbed0,0),(0xbc2f,0x970e,0x918e,0),(0xa050,0x77f4,0x7207,0),(0x8fda,0x65a5,0x5f7c,0)],
    [(0,0,0,0),(0xca52,0xc87e,0xc87a,0xdace),(0xcdbf,0xac43,0xa777,0),(0xad70,0x884c,0x8307,0),(0x98c2,0x715a,0x6bcc,0),(0x8f35,0x66c8,0x611a,0)],
    [(0,0,0,0),(0xc1de,0xbf75,0xbf1f,0xd558),(0xbcb6,0x9ae7,0x9646,0),(0xa3bb,0x7f44,0x7a4f,0),(0x960a,0x7029,0x6b08,0)],
    [(0,0,0,0),(0xbc4c,0xad74,0xab7c,0),(0xb0cf,0x8f66,0x8b06,0),(0x9eeb,0x7bb7,0x7721,0),(0x9819,0x7439,0x6f8e,0)],
    [(0,0,0,0),(0xb98e,0xa0f4,0x9dd9,0),(0xa9de,0x8974,0x8565,0),(0x9eea,0x7d77,0x7949,0)],
    [(0,0,0,0),(0xb6e9,0x9962,0x95d6,0),(0xa7c7,0x88de,0x852b,0),(0xa3ae,0x8466,0x80a8,0)],
    [(0xaea3,0xa8d2,0xa826,0),(0xb2b5,0x966f,0x9332,0),(0xaa7b,0x8d7f,0x8a2e,0)],
    [(0xb2d3,0xa4c2,0xa337,0),(0xb356,0x98bd,0x95d7,0),(0xb1f7,0x9742,0x9458,0)],
    [(0xb9be,0xa5aa,0xa393,0),(0xb8c2,0xa033,0x9da7,0)],
    [(0xc19c,0xab47,0xa915,0),(0xc2fd,0xacc2,0xaa92,0)],
    [(0xc9c6,0xb587,0xb3a6,0)],
    [(0xd6c9,0xc4dc,0xc34b,0)]],?_⟩
  decide +kernel

lemma test19z1 : Sumac.Trial 19 1 3 0 (gate 19 1) := by
  refine ⟨0x14c08,0x120ac,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xce1c,0xb561,0xb073,0),(0x93d6,0x70d8,0x6a0f,0),(0x64fa,0x3a4e,0x323a,0)],
    [],
    [(0,0,0,0),(0xf5ce,0xf58f,0xf58f,0),(0xcc11,0xb45f,0xafe7,0),(0x9484,0x739b,0x6d8d,0),(0x6822,0x4059,0x392f,0)],
    [(0xe0e4,0xe074,0xe074,0),(0xe49f,0xd8a2,0xd667,0),(0xaf6a,0x93ba,0x8eb5,0),(0x7ed4,0x5b96,0x5556,0),(0x58d9,0x300e,0x28f5,0)],
    [(0xd142,0xd09f,0xd09e,0),(0xcc7e,0xb643,0xb24c,0),(0x978d,0x790d,0x73bb,0),(0x6d90,0x48eb,0x42a5,0)],
    [(0xc44a,0xc36f,0xc36e,0),(0xb25f,0x98cf,0x946d,0),(0x843d,0x63e8,0x5e79,0),(0x608c,0x3b48,0x351e,0)],
    [(0xb9e5,0xb751,0xb6e1,0),(0x9cee,0x8117,0x7c7f,0),(0x7546,0x53f4,0x4e8c,0)],
    [(0xb201,0x9f9b,0x9ca0,0),(0x8bf3,0x6eba,0x6a14,0),(0x6a81,0x48e7,0x43a2,0)],
    [(0xa4a3,0x8ba8,0x87c4,0),(0x7f44,0x6168,0x5cd3,0)],
    [(0x95f8,0x7bfc,0x7816,0),(0x76bd,0x58e5,0x5478,0)],
    [(0x8b8d,0x713f,0x6d70,0)],
    [(0x8544,0x6b39,0x6795,0)]],?_⟩
  decide +kernel

lemma test19z2 : Sumac.Trial 19 2 4 0 (gate 19 2) := by
  refine ⟨0x14c08,0x11f1c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xdbb2,0xc928,0xc60a,0),(0xae09,0x949b,0x9068,0),(0x8b82,0x6d21,0x6830,0),(0x735d,0x51a8,0x4c3c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf6d2,0xf68f,0xf68f,0),(0xd5af,0xc386,0xc0ab,0),(0xaaf0,0x92ca,0x8f0e,0),(0x8b16,0x6eaf,0x6a59,0),(0x7573,0x5643,0x518b,0)],
    [(0,0,0,0),(0xe32a,0xe2b3,0xe2b2,0xeccd),(0xe705,0xdd7f,0xdc0a,0),(0xbd99,0xa8cc,0xa5aa,0),(0x99c0,0x803b,0x7c70,0),(0x8058,0x639c,0x5f62,0),(0x70d8,0x5234,0x4db9,0)],
    [(0,0,0,0),(0xd4f0,0xd440,0xd43f,0xe16f),(0xd24b,0xc0f9,0xbe70,0),(0xaa57,0x93d6,0x9095,0),(0x8d14,0x72f0,0x6f33,0),(0x79e6,0x5d74,0x596a,0)],
    [(0,0,0,0),(0xc96f,0xc883,0xc881,0xd8b4),(0xbce4,0xa987,0xa6d0,0),(0x9baf,0x8444,0x8104,0),(0x84c3,0x6aa5,0x670c,0),(0x77a8,0x5c09,0x5840,0)],
    [(0,0,0,0),(0xc091,0xbf0e,0xbed9,0xd296),(0xac33,0x979e,0x94d9,0),(0x9175,0x79cb,0x76a3,0),(0x80b2,0x6727,0x63c3,0)],
    [(0,0,0,0),(0xba44,0xac75,0xaaa8,0),(0xa006,0x8aeb,0x8831,0),(0x8b8a,0x7432,0x7133,0),(0x80d0,0x6851,0x6530,0)],
    [(0,0,0,0),(0xb07d,0x9e0a,0x9bbd,0),(0x9837,0x832c,0x8091,0),(0x89d7,0x734e,0x7086,0)],
    [(0,0,0,0),(0xa6c0,0x941b,0x91e1,0),(0x94ad,0x8033,0x7dc4,0),(0x8c50,0x7702,0x747b,0)],
    [(0xaa26,0xa583,0xa4fa,0),(0xa157,0x8f04,0x8ceb,0),(0x9557,0x81dc,0x7fa3,0)],
    [(0xac85,0x9f66,0x9df4,0),(0xa02c,0x8e9c,0x8caf,0),(0x9a2e,0x8811,0x8615,0)],
    [(0xacd6,0x9d43,0x9ba1,0),(0xa335,0x92c8,0x910f,0)],
    [(0xae0c,0x9f62,0x9dea,0),(0xaa6f,0x9b77,0x99f7,0)],
    [(0xb378,0xa608,0xa4c0,0)],
    [(0xbd1c,0xb12d,0xb018,0)]],?_⟩
  decide +kernel

lemma test20z1 : Sumac.Trial 20 1 3 0 (gate 20 1) := by
  refine ⟨0x14c08,0x11f1c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xcfe5,0xb8a0,0xb434,0),(0x973c,0x7669,0x7056,0),(0x68e9,0x40cb,0x398b,0)],
    [],
    [(0,0,0,0),(0xf661,0xf629,0xf629,0),(0xce0d,0xb7b4,0xb3ab,0),(0x97d5,0x78d6,0x7360,0),(0x6bbb,0x4627,0x3fac,0)],
    [(0xe281,0xe21e,0xe21e,0),(0xe5da,0xda94,0xd892,0),(0xb224,0x9801,0x9377,0),(0x8238,0x60e5,0x5b3b,0),(0x5bed,0x3533,0x2ebd,0)],
    [(0xd35d,0xd2cd,0xd2cc,0),(0xce6d,0xb95c,0xb5c1,0xde33),(0x9a8d,0x7daa,0x78d3,0),(0x709b,0x4dc9,0x4810,0)],
    [(0xc69e,0xc5dc,0xc5db,0),(0xb4c9,0x9c83,0x9882,0),(0x8712,0x684f,0x6355,0),(0x62d7,0x3f39,0x398e,0)],
    [(0xbc30,0xba22,0xb9cc,0),(0x9f5f,0x84d3,0x809a,0),(0x7787,0x57a3,0x52a6,0)],
    [(0xb404,0xa286,0x9fc9,0),(0x8dff,0x71f8,0x6da9,0),(0x6bc9,0x4b68,0x4682,0)],
    [(0xa64a,0x8e43,0x8aa3,0),(0x8081,0x63ac,0x5f64,0)],
    [(0x96ff,0x7dd5,0x7a2b,0),(0x76c6,0x59ba,0x558e,0)],
    [(0x8b8a,0x71dc,0x6e40,0)],
    [(0x83d3,0x6a29,0x66ab,0)]],?_⟩
  decide +kernel

lemma test20z2 : Sumac.Trial 20 2 4 0 (gate 20 2) := by
  refine ⟨0x14c08,0x11bfc,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xda8d,0xc885,0xc59b,0),(0xad4e,0x94b3,0x90cb,0),(0x8a17,0x6c9f,0x6804,0),(0x703f,0x4f5a,0x4a46,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf5bf,0xf582,0xf582,0),(0xd531,0xc389,0xc0da,0),(0xaa8a,0x9318,0x8f98,0),(0x89b8,0x6e08,0x69f3,0),(0x721f,0x537f,0x4f07,0)],
    [(0,0,0,0),(0xe30e,0xe2a3,0xe2a3,0xeba4),(0xe67f,0xdd31,0xdbcf,0),(0xbd6f,0xa934,0xa640,0),(0x98fe,0x801a,0x7c85,0),(0x7dfb,0x61c7,0x5dc3,0),(0x6be7,0x4d8c,0x4943,0)],
    [(0,0,0,0),(0xd536,0xd498,0xd497,0xe059),(0xd22a,0xc146,0xbede,0),(0xaa02,0x9409,0x90f3,0),(0x8b81,0x71d7,0x6e48,0),(0x761b,0x59f1,0x5611,0)],
    [(0,0,0,0),(0xc9cd,0xc8fa,0xc8f8,0xd76b),(0xbccd,0xa9dc,0xa745,0),(0x9ab9,0x83b6,0x809a,0),(0x81f0,0x6814,0x649e,0),(0x7200,0x565c,0x52af,0)],
    [(0,0,0,0),(0xc0c1,0xbf65,0xbf37,0xd0d0),(0xabac,0x976a,0x94c1,0),(0x8f6e,0x77fb,0x74ed,0),(0x7c30,0x62a2,0x5f54,0)],
    [(0,0,0,0),(0xba03,0xac6d,0xaab0,0),(0x9e9c,0x89aa,0x8704,0),(0x8801,0x70a3,0x6db4,0),(0x7a2f,0x615e,0x5e44,0)],
    [(0,0,0,0),(0xaf83,0x9d29,0x9ae9,0),(0x957a,0x8062,0x7dd1,0),(0x845e,0x6d86,0x6ac2,0)],
    [(0,0,0,0),(0xa4a2,0x91e6,0x8fb0,0),(0x902d,0x7b65,0x78f6,0),(0x8476,0x6e89,0x6bf9,0)],
    [(0xa853,0xa3b2,0xa32b,0),(0x9da4,0x8b00,0x88e3,0),(0x8ea6,0x7a93,0x784f,0)],
    [(0xa95e,0x9bfa,0x9a83,0),(0x9a77,0x8853,0x8659,0),(0x90d9,0x7dd5,0x7bc4,0)],
    [(0xa7ef,0x97c9,0x9618,0),(0x9b0b,0x89c2,0x87f3,0)],
    [(0xa6df,0x9761,0x95d2,0),(0x9f5d,0x8f3d,0x8d9e,0)],
    [(0xa993,0x9b0c,0x99a5,0)],
    [(0xb008,0xa2bb,0xa181,0)]],?_⟩
  decide +kernel

lemma test20z3 : Sumac.Trial 20 3 8 11 (gate 20 3) := by
  refine ⟨0x23280,0x11d28,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10cb7,0xe8de,0xe42f,0),(0xeae5,0xc38e,0xbe77,0),(0xd336,0xa983,0xa428,0),(0xc530,0x9a20,0x949f,0),(0xc08c,0x950a,0x8f7c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xccb3,0xa5ec,0xa14f,0),(0xc11d,0x994e,0x9495,0),(0xbecf,0x96cb,0x920e,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc1af,0x9bbb,0x9767,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf4e0,0xe620,0xe53e,0)],
    [(0,0,0,0),(0xf270,0xe51b,0xe45e,0)],
    [(0xf108,0xe5dd,0xe54b,0),(0x104b4,0xfa38,0xf9b1,0)],
    [(0x102ee,0xf91e,0xf8ab,0)],
    [(0x10132,0xf9c0,0xf971,0)]],?_⟩
  decide +kernel

lemma test21z1 : Sumac.Trial 21 1 3 0 (gate 21 1) := by
  refine ⟨0x14c08,0x11d8c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd1b2,0xbbc2,0xb7c6,0),(0x9a9c,0x7bc1,0x764b,0),(0x6cec,0x4725,0x409c,0)],
    [],
    [(0,0,0,0),(0xf705,0xf6d3,0xf6d3,0),(0xd007,0xbae8,0xb741,0),(0x9b23,0x7de4,0x78f3,0),(0x6f76,0x4bed,0x460c,0)],
    [(0xe414,0xe3bc,0xe3bc,0),(0xe719,0xdc7e,0xdaad,0),(0xb4d8,0x9c23,0x9803,0),(0x85ad,0x6623,0x60fc,0),(0x5f4b,0x3a85,0x34a0,0)],
    [(0xd569,0xd4e8,0xd4e7,0),(0xd05a,0xbc5f,0xb915,0xdf34),(0x9d94,0x8233,0x7dc9,0),(0x73db,0x52c3,0x4d87,0)],
    [(0xc8e7,0xc83a,0xc839,0),(0xb739,0xa029,0x9c7f,0xd4db),(0x8a0d,0x6cc7,0x6837,0),(0x658a,0x4385,0x3e4e,0)],
    [(0xbe7e,0xbceb,0xbcac,0),(0xa1ed,0x889d,0x84ba,0),(0x7a1c,0x5b9c,0x5702,0)],
    [(0xb621,0xa582,0xa2ff,0),(0x904e,0x7573,0x7177,0),(0x6d9f,0x4e7b,0x49ed,0)],
    [(0xa82d,0x9117,0x8db8,0),(0x8237,0x6670,0x6271,0)],
    [(0x986f,0x8020,0x7cb1,0),(0x778d,0x5b60,0x5773,0)],
    [(0x8c31,0x7337,0x6fcd,0)],
    [(0x8358,0x6a31,0x66dc,0)]],?_⟩
  decide +kernel

lemma test21z2 : Sumac.Trial 21 2 4 0 (gate 21 2) := by
  refine ⟨0x14c08,0x119a4,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9f4,0xc87a,0xc5c1,0),(0xad3f,0x9581,0x91e0,0),(0x89a5,0x6d28,0x68de,0),(0x6e8d,0x4e99,0x49da,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf511,0xf4db,0xf4da,0),(0xd524,0xc406,0xc182,0),(0xaac3,0x9412,0x90ca,0),(0x8950,0x6e6d,0x6a98,0),(0x703e,0x5255,0x4e1e,0)],
    [(0,0,0,0),(0xe33e,0xe2de,0xe2dd,0xeaf3),(0xe656,0xdd4a,0xdbfd,0),(0xbdc1,0xaa23,0xa75d,0),(0x9901,0x80d2,0x7d73,0),(0x7cd3,0x6148,0x5d7d,0),(0x68c1,0x4ae7,0x46d3,0)],
    [(0,0,0,0),(0xd5c4,0xd538,0xd537,0xdfc6),(0xd26b,0xc1ff,0xbfb9,0),(0xaa48,0x94e9,0x91ff,0),(0x8aec,0x71da,0x6e7a,0),(0x73d4,0x5823,0x5471,0)],
    [(0,0,0,0),(0xca7d,0xc9c0,0xc9bf,0xd6b9),(0xbd2f,0xaab9,0xa844,0),(0x9a90,0x8410,0x811b,0),(0x8063,0x66f4,0x63a5,0),(0x6e3e,0x52d6,0x4f4c,0)],
    [(0,0,0,0),(0xc157,0xc02b,0xc003,0xcfc3),(0xabc8,0x97f2,0x9566,0),(0x8e74,0x7760,0x7471,0),(0x794f,0x5ff7,0x5cc6,0)],
    [(0,0,0,0),(0xba46,0xacfd,0xab53,0xcae0),(0x9e0f,0x896b,0x86dd,0),(0x85da,0x6ea9,0x6bd0,0),(0x759c,0x5cc1,0x59b9,0)],
    [(0,0,0,0),(0xaf3c,0x9d1c,0x9aed,0),(0x93e6,0x7ef0,0x7c70,0),(0x80ac,0x69c7,0x6710,0)],
    [(0,0,0,0),(0xa37c,0x90d4,0x8eaa,0),(0x8d36,0x785b,0x75f4,0),(0x7edc,0x689f,0x6612,0)],
    [(0xa765,0xa2db,0xa258,0),(0x9b41,0x8882,0x8669,0),(0x89ed,0x758b,0x7346,0)],
    [(0xa75d,0x99e0,0x9869,0),(0x9679,0x8403,0x8205,0),(0x8a00,0x766a,0x744f,0)],
    [(0xa486,0x940a,0x9252,0),(0x9514,0x833d,0x8162,0)],
    [(0xa1a4,0x9199,0x8ffd,0),(0x970d,0x861d,0x846b,0)],
    [(0xa227,0x92d7,0x915d,0)],
    [(0xa608,0x97b6,0x9662,0)]],?_⟩
  decide +kernel

lemma test21z3 : Sumac.Trial 21 3 9 12 (gate 21 3) := by
  refine ⟨0x1b198,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xf8e4,0xe21c,0xdf31,0),(0xd6c5,0xbc3b,0xb8df,0),(0xbdb1,0xa07d,0x9cd2,0),(0xad37,0x8e4e,0x8a72,0),(0xa50b,0x854e,0x815a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb92a,0x9da9,0x9a70,0),(0xaad8,0x8df8,0x8a9a,0),(0xa4c0,0x874c,0x83df,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0,0,0,0),(0xea19,0xe06e,0xdfe2,0)],
    [(0xea90,0xe1bf,0xe149,0)],
    [(0xfbfa,0xf4a3,0xf449,0)]],?_⟩
  decide +kernel

lemma test22z1 : Sumac.Trial 22 1 3 0 (gate 22 1) := by
  refine ⟨0x14c08,0x11c60,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd37c,0xbec3,0xbb29,0),(0x9deb,0x80db,0x7bed,0),(0x70f0,0x4d4f,0x4766,0)],
    [],
    [(0,0,0,0),(0xf7b3,0xf786,0xf786,0),(0xd1f6,0xbdf9,0xbaa7,0),(0x9e62,0x82c1,0x7e44,0),(0x733c,0x5199,0x4c3f,0)],
    [(0xe59b,0xe54c,0xe54c,0),(0xe858,0xde59,0xdcb4,0),(0xb77e,0xa01a,0x9c59,0),(0x8924,0x6b42,0x668f,0),(0x62d6,0x3fe5,0x3a81,0)],
    [(0xd762,0xd6ef,0xd6ee,0),(0xd241,0xbf46,0xbc43,0xe048),(0xa098,0x869d,0x8294,0),(0x7739,0x57c0,0x52f5,0)],
    [(0xcb20,0xca85,0xca84,0),(0xb9a5,0xa3b7,0xa05a,0xd5fe),(0x8d1b,0x713c,0x6d0b,0),(0x6882,0x4805,0x4337,0)],
    [(0xc0c6,0xbfa5,0xbf79,0),(0xa489,0x8c64,0x88cf,0),(0x7ce5,0x5fbc,0x5b7c,0)],
    [(0xb84a,0xa880,0xa630,0),(0x92c8,0x7911,0x755f,0),(0x6fd9,0x51ed,0x4db1,0)],
    [(0xaa34,0x940c,0x90e9,0),(0x8442,0x6986,0x65cd,0)],
    [(0x9a2a,0x82b8,0x7f81,0),(0x78de,0x5d99,0x59ea,0)],
    [(0x8d51,0x7518,0x71e0,0)],
    [(0x8394,0x6b06,0x67db,0)]],?_⟩
  decide +kernel

lemma test22z2 : Sumac.Trial 22 2 4 0 (gate 22 2) := by
  refine ⟨0x14c08,0x1174c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9c1,0xc8da,0xc650,0),(0xadae,0x96cf,0x9370,0),(0x89e9,0x6e6d,0x6a70,0),(0x6de8,0x4ef7,0x4a89,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf4b0,0xf47e,0xf47e,0),(0xd568,0xc4d8,0xc27d,0),(0xab6f,0x9583,0x9272,0),(0x899c,0x6f92,0x6bfb,0),(0x6f70,0x5257,0x4e60,0)],
    [(0,0,0,0),(0xe3a4,0xe34d,0xe34d,0xea9a),(0xe670,0xddad,0xdc74,0),(0xbe6c,0xab72,0xa8d7,0),(0x9993,0x8224,0x7ef9,0),(0x7c8f,0x61c3,0x5e2f,0),(0x66f3,0x49bc,0x45df,0)],
    [(0,0,0,0),(0xd687,0xd608,0xd607,0xdf93),(0xd2f2,0xc304,0xc0e0,0),(0xaaff,0x9643,0x9384,0),(0x8b10,0x72a9,0x6f78,0),(0x72b0,0x5797,0x5415,0)],
    [(0,0,0,0),(0xcb66,0xcabc,0xcabb,0xd677),(0xbde7,0xabf7,0xa9a4,0),(0x9afc,0x8510,0x8242,0),(0x7fc8,0x66e3,0x63bc,0),(0x6beb,0x50eb,0x4d87,0)],
    [(0,0,0,0),(0xc235,0xc13c,0xc11d,0xcf40),(0xac59,0x9900,0x9693,0),(0x8e43,0x77a6,0x74d9,0),(0x77a5,0x5eac,0x5b9b,0)],
    [(0,0,0,0),(0xbae8,0xadf8,0xac62,0xc9e8),(0x9e26,0x89e6,0x8773,0),(0x84bb,0x6ddb,0x6b1d,0),(0x7296,0x59e5,0x56f4,0)],
    [(0,0,0,0),(0xaf7a,0x9daa,0x9b8f,0),(0x9331,0x7e7e,0x7c12,0),(0x7e50,0x678d,0x64e9,0)],
    [(0,0,0,0),(0xa30f,0x909a,0x8e7f,0),(0x8b65,0x76a2,0x7449,0),(0x7af5,0x64a4,0x6221,0)],
    [(0xa722,0xa2be,0xa240,0),(0x99da,0x8728,0x8518,0),(0x86b1,0x7236,0x6ff8,0)],
    [(0xa639,0x98c3,0x9752,0),(0x93c8,0x8132,0x7f37,0),(0x850a,0x7123,0x6f07,0)],
    [(0xa23f,0x919c,0x8fe3,0),(0x90ca,0x7ea0,0x7cc1,0)],
    [(0x9de5,0x8d84,0x8be2,0),(0x90d8,0x7f5f,0x7da2,0)],
    [(0x9c9f,0x8cc7,0x8b40,0)],
    [(0x9e65,0x8f54,0x8def,0)]],?_⟩
  decide +kernel

lemma test22z3 : Sumac.Trial 22 3 10 13 (gate 22 3) := by
  refine ⟨0x14c08,0x11b34,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xe937,0xdd0e,0xdb88,0),(0xc700,0xb6e9,0xb4ea,0x11b56),(0xacec,0x99f0,0x979c,0x11b56),(0x9a95,0x859e,0x8310,0x11b56),(0x8fb0,0x7991,0x76e2,0x11b56)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xa9bb,0x97a8,0x9593,0),(0x9951,0x8596,0x8354,0),(0x9047,0x7ba7,0x794c,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0xe343,0xde17,0xddd0,0)]],?_⟩
  decide +kernel

lemma test23z1 : Sumac.Trial 23 1 3 0 (gate 23 1) := by
  refine ⟨0x14c08,0x11b98,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd53f,0xc1a2,0xbe5c,0),(0xa123,0x85b6,0x813e,0),(0x74ea,0x5341,0x4de4,0)],
    [],
    [(0,0,0,0),(0xf867,0xf83e,0xf83e,0),(0xd3da,0xc0e6,0xbdde,0),(0xa18e,0x8768,0x8351,0),(0x7700,0x571e,0x523c,0)],
    [(0xe714,0xe6cd,0xe6cd,0),(0xe993,0xe024,0xdea5,0),(0xba12,0xa3e5,0xa077,0),(0x8c91,0x7039,0x6bed,0),(0x6679,0x453f,0x404e,0)],
    [(0xd948,0xd8e0,0xd8df,0),(0xd41c,0xc20f,0xbf4c,0xe168),(0xa390,0x8ae2,0x8730,0),(0x7aa2,0x5cb0,0x5848,0)],
    [(0xcd47,0xccbb,0xccba,0),(0xbc07,0xa727,0xa40f,0xd734),(0x902e,0x75a1,0x71c5,0),(0x6ba4,0x4c9c,0x482e,0)],
    [(0xc304,0xc249,0xc22e,0),(0xa727,0x901d,0x8cce,0xceb4),(0x7fcf,0x63ed,0x5fff,0)],
    [(0xba76,0xab74,0xa954,0),(0x955b,0x7cbb,0x794d,0),(0x7257,0x559c,0x51ac,0)],
    [(0xac52,0x970e,0x9423,0),(0x8686,0x6cd1,0x6958,0)],
    [(0x9c17,0x857f,0x827d,0),(0x7a92,0x6039,0x5cc3,0)],
    [(0x8eca,0x7756,0x744e,0)],
    [(0x8458,0x6c70,0x6970,0)]],?_⟩
  decide +kernel

lemma test23z2 : Sumac.Trial 23 2 4 0 (gate 23 2) := by
  refine ⟨0x14c08,0x115bc,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9dc,0xc988,0xc72a,0),(0xae79,0x9876,0x9553,0),(0x8ab2,0x7037,0x6c82,0),(0x6e0c,0x5025,0x4c03,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf488,0xf45b,0xf45b,0),(0xd5e8,0xc5e7,0xc3b2,0),(0xac6d,0x9747,0x9469,0),(0x8a6b,0x713f,0x6de3,0),(0x6f71,0x5335,0x4f7c,0)],
    [(0,0,0,0),(0xe431,0xe3e3,0xe3e2,0xea84),(0xe6bb,0xde45,0xdd1f,0),(0xbf57,0xad01,0xaa90,0),(0x9a8d,0x83e3,0x80e9,0),(0x7cf4,0x62f2,0x5f94,0),(0x6628,0x49ac,0x4605,0)],
    [(0,0,0,0),(0xd76d,0xd6fa,0xd6fa,0xdfa6),(0xd3aa,0xc43d,0xc238,0),(0xac06,0x97f3,0x955d,0),(0x8bbd,0x740c,0x7109,0),(0x7266,0x57f9,0x54a6,0)],
    [(0,0,0,0),(0xcc78,0xcbde,0xcbdd,0xd688),(0xbedd,0xad78,0xab45,0xdac8),(0x9bd4,0x8688,0x83e0,0),(0x7fe3,0x6799,0x649b,0),(0x6aad,0x5032,0x4cf6,0)],
    [(0,0,0,0),(0xc346,0xc283,0xc26b,0xcf22),(0xad40,0x9a6c,0x981f,0),(0x8ea6,0x7892,0x75e7,0),(0x76e9,0x5e68,0x5b79,0)],
    [(0,0,0,0),(0xbbce,0xaf3f,0xadbe,0xc971),(0x9eb5,0x8aea,0x8893,0),(0x8463,0x6dee,0x6b4c,0),(0x70be,0x585b,0x5586,0)],
    [(0,0,0,0),(0xb018,0x9ea7,0x9ca2,0xc572),(0x9322,0x7ec9,0x7c75,0),(0x7cfa,0x667b,0x63ed,0)],
    [(0,0,0,0),(0xa32d,0x9101,0x8ef8,0),(0x8a74,0x75e9,0x73a1,0),(0x785c,0x6222,0x5faf,0)],
    [(0xa75e,0xa329,0xa2b3,0),(0x9932,0x86aa,0x84a8,0),(0x8499,0x702d,0x6dfb,0)],
    [(0xa5bc,0x9866,0x96fc,0),(0x9216,0x7f85,0x7d92,0),(0x8188,0x6d82,0x6b6b,0)],
    [(0xa0d7,0x902e,0x8e7a,0),(0x8dca,0x7b7a,0x799e,0)],
    [(0x9b4b,0x8abe,0x891b,0),(0x8c45,0x7a78,0x78b7,0)],
    [(0x988d,0x885f,0x86d3,0)],
    [(0x9897,0x8902,0x8791,0)]],?_⟩
  decide +kernel

lemma test23z3 : Sumac.Trial 23 3 10 13 (gate 23 3) := by
  refine ⟨0x14c08,0x11814,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xe6b4,0xda85,0xd907,0x11812),(0xc450,0xb447,0xb257,0x11812),(0xa95b,0x9668,0x9424,0x11812),(0x9575,0x806b,0x7dec,0x11812),(0x8857,0x71f4,0x6f50,0x11812)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x9455,0x8073,0x7e39,0),(0x88e6,0x73e9,0x7192,0)]],?_⟩
  decide +kernel

lemma plan17z1 : Sumac.Plan 17 1 (gate 17 1) := by
    refine ⟨3,0,by decide +kernel,test17z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=15) (by omega) (by omega) (by omega) ⟨0x10914,0xc350,0x15fb,0x5ba,0x115d94,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10553,0x6676,0x15891,0x131014,by decide +kernel⟩

lemma plan17z2 : Sumac.Plan 17 2 (gate 17 2) := by
    refine ⟨4,0,by decide +kernel,test17z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 11 ≤ d
    · exact afford (e:=0) (L:=11) (M:=33) (by omega) (by omega) (by omega) ⟨0x1133f,0x6a89,0x1a72,449,0x14712a,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 6
      · have red := crop (m:=17) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact best (e:=4) (m:=5) (by omega) (by omega) ⟨0xff4a,0xf2af,0x5a90,0x4b05,0x2038e,0x1e6cab,⟨0x93f1,0xc63,0x2cc6,0x688,0x373a,394⟩,by decide +kernel⟩
      by_cases cost7 : E ≤ 10
      · have red := crop (m:=18) (n:=6) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=6) (by omega) (by omega) ⟨0xf514,0xe85f,0x5d9e,0x4a41,0x1f1a0,0x23c0ab,⟨0x9e41,0xa42,0x33ee,0x722,0x39ec,383⟩,by decide +kernel⟩
      exact spear (e:=11) (by omega) ⟨0xd67f,0x6f9c,0x2254f,0x2ea28d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 9
      · have red := crop (m:=18) (n:=7) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=5) (m:=7) (by omega) (by omega) ⟨0xfffb,0xd595,0x4e7f,0x3e6e,0x1a82a,0x200355,⟨0xb10b,0x99d,0x3826,0x6e2,0x3c2f,458⟩,by decide +kernel⟩
      exact best (e:=10) (m:=8) (by omega) (by omega) ⟨0xf63b,0xcd47,0x5103,0x3ded,0x19889,0x28efdf,⟨0xb959,0x888,0x3f62,0x728,0x3ddd,452⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · exact lone (e:=0) (m:=2) (l:=9) (by omega) (by omega) (by omega) ⟨0x10d7f,0x56cf,0x211e5,0x16de01,by decide +kernel⟩
      exact best (e:=6) (m:=9) (by omega) (by omega) ⟨0xfb9e,0xbc0e,0x457d,0x3586,0x13f38,0x21b986,⟨0xca92,0x83c,0x4585,0x729,0x416b,496⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · exact afford (e:=0) (L:=7) (M:=35) (by omega) (by omega) (by omega) ⟨0x1133f,0xa76a,0x1fbd,570,0x14712a,by decide +kernel⟩
      exact afford (e:=7) (L:=7) (M:=29) (by omega) (by omega) (by omega) ⟨0xf709,0xa76a,0x13d6,0x3f1,0x20729a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=34) (by omega) (by omega) (by omega) ⟨0x1133f,0x927c,0x1cda,490,0x14712a,by decide +kernel⟩
      exact afford (e:=8) (L:=8) (M:=29) (by omega) (by omega) (by omega) ⟨0xefd0,0x927c,0x13d6,662,0x2390ac,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=33) (by omega) (by omega) (by omega) ⟨0x1133f,0x8236,0x1a72,449,0x14712a,by decide +kernel⟩
      exact afford (e:=9) (L:=9) (M:=29) (by omega) (by omega) (by omega) ⟨0xe8b3,0x8236,0x13d6,677,0x26a6dd,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=32) (by omega) (by omega) (by omega) ⟨0x1133f,0x7530,0x186a,414,0x14712a,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=30) (by omega) (by omega) (by omega) ⟨0xe1b2,0x7530,0x1528,782,0x29b59b,by decide +kernel⟩

lemma plan18z1 : Sumac.Plan 18 1 (gate 18 1) := by
    refine ⟨3,0,by decide +kernel,test18z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=16) (by omega) (by omega) (by omega) ⟨0x107c1,0xc350,0x158a,0x4d7,0x127b05,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10481,0x662a,0x158a3,0x142813,by decide +kernel⟩

lemma plan18z2 : Sumac.Plan 18 2 (gate 18 2) := by
    refine ⟨4,0,by decide +kernel,test18z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · exact afford (e:=0) (L:=10) (M:=31) (by omega) (by omega) (by omega) ⟨0x10e1b,0x7530,0x129b,790,0x15b37d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 11
      · have red := crop (m:=19) (n:=6) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=4) (m:=6) (by omega) (by omega) ⟨0xf9fa,0xef41,0x5ced,0x4a6d,0x205e6,0x203cda,⟨0x975f,0x9e1,0x2fb9,0x67b,0x35e8,337⟩,by decide +kernel⟩
      exact spear (e:=12) (by omega) ⟨0xd1e9,0x61a8,0x25889,0x339558,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · have red := crop (m:=18) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=6) (by omega) (by omega) ⟨0x10df1,0xe60a,0x4b8a,0x3f05,0x1d196,0x178801,⟨0xa096,0xabf,0x2d25,0x617,0x361a,346⟩,by decide +kernel⟩
      exact best (e:=8) (m:=8) (by omega) (by omega) ⟨0xfc6c,0xd4d9,0x5062,0x3e0d,0x1b4ea,0x277209,⟨0xb1c7,0x83d,0x39d2,0x64f,0x394d,395⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=19) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10c32,0xcb82,0x42fe,0x35f1,0x170f6,0x174693,⟨0xbb1e,0x8d2,0x3770,0x626,0x3b79,402⟩,by decide +kernel⟩
      exact afford (e:=10) (L:=6) (M:=31) (by omega) (by omega) (by omega) ⟨0xf0be,0xc350,0x12ec,0x415,0x241b13,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=19) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=32) (by omega) (by omega) (by omega) ⟨0x10e1b,0xa76a,0x11b7,0x462,0x15b37d,by decide +kernel⟩
      exact afford (e:=9) (L:=7) (M:=31) (by omega) (by omega) (by omega) ⟨0xef18,0xa76a,0x12ec,860,0x24ec60,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=37) (by omega) (by omega) (by omega) ⟨0x10e1b,0x927c,0x1d3e,600,0x15b37d,by decide +kernel⟩
      exact afford (e:=8) (L:=8) (M:=31) (by omega) (by omega) (by omega) ⟨0xef6a,0x927c,0x12ec,621,0x24c3f9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=36) (by omega) (by omega) (by omega) ⟨0x10e1b,0x8236,0x1ace,550,0x15b37d,by decide +kernel⟩
      exact afford (e:=9) (L:=9) (M:=31) (by omega) (by omega) (by omega) ⟨0xe933,0x8236,0x12ec,666,0x27dbc0,by decide +kernel⟩

lemma plan19z1 : Sumac.Plan 19 1 (gate 19 1) := by
    refine ⟨3,0,by decide +kernel,test19z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=17) (by omega) (by omega) (by omega) ⟨0x106e6,0xc350,0x146c,0x476,0x1390ae,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x1040c,0x65e7,0x158f7,0x153971,by decide +kernel⟩

lemma plan19z2 : Sumac.Plan 19 2 (gate 19 2) := by
    refine ⟨4,0,by decide +kernel,test19z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · exact afford (e:=0) (L:=7) (M:=33) (by omega) (by omega) (by omega) ⟨0x10a4e,0xa76a,0x1067,0x420,0x16f015,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=19) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=5) (l:=10) (by omega) (by omega) (by omega) ⟨0x10471,0x51c3,0x2caa5,0x1a2fba,by decide +kernel⟩
      exact spear (e:=9) (by omega) ⟨0xded7,0x56cf,0x290db,0x2f5a6d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=20) (n:=7) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=7) (by omega) (by omega) ⟨0x109ea,0xe3dd,0x4d88,0x3e9f,0x1d9ba,0x18d197,⟨0xa2c3,0x8f3,0x2f2e,0x571,0x3411,352⟩,by decide +kernel⟩
      exact spear (e:=12) (by omega) ⟨0xd914,0x6f9c,0x1b848,0x32a626,by decide +kernel⟩
    · exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x10934,0xcb80,0x44ab,0x35a9,0x18502,0x188b09,⟨0xbb20,0x7b3,0x38c1,0x5b1,0x37ea,377⟩,by decide +kernel⟩

lemma plan20z1 : Sumac.Plan 20 1 (gate 20 1) := by
    refine ⟨3,0,by decide +kernel,test20z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=18) (by omega) (by omega) (by omega) ⟨0x1065f,0xc350,0x136a,0x428,0x149ff0,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103d8,0x65ac,0x15974,0x16452f,by decide +kernel⟩

lemma plan20z2 : Sumac.Plan 20 2 (gate 20 2) := by
    refine ⟨4,0,by decide +kernel,test20z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=35) (by omega) (by omega) (by omega) ⟨0x1077a,0xc350,0x1088,0x3f6,0x1826c1,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x1024f,0x5190,0x2c94f,0x1b61b7,by decide +kernel⟩
    · exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10689,0xe25a,0x4f34,0x3e49,0x1e293,0x1a1dff,⟨0xa446,0x7b2,0x30e3,0x536,0x31f5,308⟩,by decide +kernel⟩

lemma plan20z3 : Sumac.Plan 20 3 (gate 20 3) := by
    refine ⟨8,11,by decide +kernel,test20z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 14 ≤ d
    · exact afford (e:=0) (L:=14) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x6f9c,0x1346,246,0x1e181d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 7
      · exact afford (e:=0) (L:=8) (M:=58) (by omega) (by omega) (by omega) ⟨0x1159f,0xc350,0x1607,533,0x1e181d,by decide +kernel⟩
      by_cases cost8 : E ≤ 8
      · have red := crop (m:=23) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=8) (m:=12) (by omega) (by omega) ⟨0xfc4a,0x9f49,0x3ae1,0x2978,0x1c192,0x30cb22,⟨0xe757,0x711,0x4f75,0x5be,0x505b,346⟩,by decide +kernel⟩
      have red := crop (m:=24) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
      exact best (e:=9) (m:=13) (by omega) (by omega) ⟨0xf4a0,0x9a93,0x3c65,0x2948,0x1b238,0x32f592,⟨0xec0d,0x689,0x559b,0x604,0x5181,342⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=57) (by omega) (by omega) (by omega) ⟨0x1159f,0xad9d,0x148c,528,0x1e181d,by decide +kernel⟩
      exact (Sumac.nine sup (by omega)).elim
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x9c40,0x122a,642,0x1e181d,by decide +kernel⟩
      exact best (e:=10) (m:=16) (by omega) (by omega) ⟨0xf045,0x7f16,0x31a6,0x221a,0xe4dd,0x34a113,⟨0x1078a,0x7c3,0x64b5,0x59e,0x543a,403⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=20) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x8e0c,0x1323,521,0x1e181d,by decide +kernel⟩
      exact afford (e:=5) (L:=11) (M:=55) (by omega) (by omega) (by omega) ⟨0x104da,0x8e0c,0x1223,521,0x28142d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 3
      · have red := crop (m:=20) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=12) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x8236,0x1346,461,0x1e181d,by decide +kernel⟩
      exact afford (e:=4) (L:=12) (M:=54) (by omega) (by omega) (by omega) ⟨0x1077d,0x8236,0x1121,542,0x267fef,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=17) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=13) (M:=56) (by omega) (by omega) (by omega) ⟨0x1159f,0x7832,0x1346,383,0x1e181d,by decide +kernel⟩
      by_cases cost3 : E ≤ 4
      · have red := crop (m:=22) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=3) (L:=13) (M:=54) (by omega) (by omega) (by omega) ⟨0x10a8f,0x7832,0x1121,533,0x24aa84,by decide +kernel⟩
      exact afford (e:=5) (L:=13) (M:=53) (by omega) (by omega) (by omega) ⟨0x1034c,0x7832,0x103b,551,0x290283,by decide +kernel⟩

lemma plan21z1 : Sumac.Plan 21 1 (gate 21 1) := by
    refine ⟨3,0,by decide +kernel,test21z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=19) (by omega) (by omega) (by omega) ⟨0x10614,0xc350,0x1280,1000,0x15a9cf,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103d3,0x6577,0x15a0e,0x174bf8,by decide +kernel⟩

lemma plan21z2 : Sumac.Plan 21 2 (gate 21 2) := by
    refine ⟨4,0,by decide +kernel,test21z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=37) (by omega) (by omega) (by omega) ⟨0x1055e,0xc350,0x109a,862,0x19579b,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x100c7,0x5162,0x2c87f,0x1c8e5a,by decide +kernel⟩
    · exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x10a8d,0xe864,0x4ea9,0x3e65,0x1f51a,0x1ad095,⟨0x9e3c,0x772,0x2d6a,0x4c8,0x2ef2,275⟩,by decide +kernel⟩

lemma plan21z3 : Sumac.Plan 21 3 (gate 21 3) := by
    refine ⟨9,12,by decide +kernel,test21z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · exact afford (e:=0) (L:=15) (M:=60) (by omega) (by omega) (by omega) ⟨0x11045,0x682b,0x1388,321,0x1f4e8e,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 8
      · exact afford (e:=0) (L:=9) (M:=61) (by omega) (by omega) (by omega) ⟨0x11045,0xad9d,0x14d5,496,0x1f4e8e,by decide +kernel⟩
      exact best (e:=9) (m:=15) (by omega) (by omega) ⟨0xf2d7,0x913a,0x3725,0x2547,0x16ccf,0x348a64,⟨0xf566,0x5d6,0x5ca4,0x584,0x4f61,346⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=60) (by omega) (by omega) (by omega) ⟨0x11045,0x9c40,0x1388,473,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=54) (by omega) (by omega) (by omega) ⟨0xf469,0x9c40,0xe34,703,0x3217c5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=59) (by omega) (by omega) (by omega) ⟨0x11045,0x8e0c,0x1261,460,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=54) (by omega) (by omega) (by omega) ⟨0xefc2,0x8e0c,0xe34,613,0x3544d1,by decide +kernel⟩
    · exact afford (e:=0) (L:=12) (M:=58) (by omega) (by omega) (by omega) ⟨0x11045,0x8236,0x115c,461,0x1f4e8e,by decide +kernel⟩
    · exact afford (e:=0) (L:=13) (M:=57) (by omega) (by omega) (by omega) ⟨0x11045,0x7832,0x1072,489,0x1f4e8e,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=23) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=14) (M:=57) (by omega) (by omega) (by omega) ⟨0x11045,0x6f9c,0x1072,302,0x1f4e8e,by decide +kernel⟩
      exact afford (e:=5) (L:=14) (M:=56) (by omega) (by omega) (by omega) ⟨0xff59,0x6f9c,0xfa0,355,0x2aac45,by decide +kernel⟩

lemma plan22z1 : Sumac.Plan 22 1 (gate 22 1) := by
    refine ⟨3,0,by decide +kernel,test22z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=20) (by omega) (by omega) (by omega) ⟨0x105f4,0xc350,0x11ab,945,0x16af26,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x103ef,0x6546,0x15abd,0x184e89,by decide +kernel⟩

lemma plan22z2 : Sumac.Plan 22 2 (gate 22 2) := by
    refine ⟨4,0,by decide +kernel,test22z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=39) (by omega) (by omega) (by omega) ⟨0x103cd,0xea60,0xfba,963,0x1a82d8,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0xffb0,0x5139,0x2c80c,0x1db601,by decide +kernel⟩

lemma plan22z3 : Sumac.Plan 22 3 (gate 22 3) := by
    refine ⟨10,13,by decide +kernel,test22z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · exact afford (e:=0) (L:=15) (M:=60) (by omega) (by omega) (by omega) ⟨0x10c10,0x682b,0xfcf,307,0x20865d,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=64) (by omega) (by omega) (by omega) ⟨0x10c10,0x9c40,0x13c3,452,0x20865d,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=57) (by omega) (by omega) (by omega) ⟨0xf2f1,0x9c40,0xdbf,646,0x33748c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=63) (by omega) (by omega) (by omega) ⟨0x10c10,0x8e0c,0x1299,415,0x20865d,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=57) (by omega) (by omega) (by omega) ⟨0xeebd,0x8e0c,0xdbf,561,0x36a7dd,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · exact afford (e:=0) (L:=12) (M:=62) (by omega) (by omega) (by omega) ⟨0x10c10,0x8236,0x1191,373,0x20865d,by decide +kernel⟩
      exact afford (e:=12) (L:=12) (M:=57) (by omega) (by omega) (by omega) ⟨0xea8e,0x8236,0xdbf,450,0x39d981,by decide +kernel⟩
    · exact afford (e:=0) (L:=13) (M:=61) (by omega) (by omega) (by omega) ⟨0x10c10,0x7832,0x10a4,324,0x20865d,by decide +kernel⟩
    · exact afford (e:=0) (L:=14) (M:=60) (by omega) (by omega) (by omega) ⟨0x10c10,0x6f9c,0xfcf,307,0x20865d,by decide +kernel⟩

lemma plan23z1 : Sumac.Plan 23 1 (gate 23 1) := by
    refine ⟨3,0,by decide +kernel,test23z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=21) (by omega) (by omega) (by omega) ⟨0x105f5,0xc350,0x10e9,896,0x17b05a,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10421,0x651b,0x15b70,0x194d96,by decide +kernel⟩

lemma plan23z2 : Sumac.Plan 23 2 (gate 23 2) := by
    refine ⟨4,0,by decide +kernel,test23z2,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=41) (by omega) (by omega) (by omega) ⟨0x102a5,0xea60,0xf55,885,0x1ba8e4,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0xfef0,0x5113,0x2c7e4,0x1ed8c8,by decide +kernel⟩

lemma plan23z3 : Sumac.Plan 23 3 (gate 23 3) := by
    refine ⟨10,13,by decide +kernel,test23z3,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 11 ≤ d
    · exact afford (e:=0) (L:=11) (M:=60) (by omega) (by omega) (by omega) ⟨0x108bc,0x8e0c,0xad9,781,0x21bdbe,by decide +kernel⟩
    interval_cases d
    · exact best (e:=0) (m:=16) (by omega) (by omega) ⟨0x10755,0x92f9,0x3176,0x221e,0x169ed,0x2343a4,⟨0xf3a7,0x927,0x4dd5,925,0x4936,313⟩,by decide +kernel⟩


theorem checked (hr : 17 ≤ r) (ur : r < 24) (p : 1 ≤ Z) (q : Z*6 < r) :
    Sumac.Plan r Z (gate r Z) ∨ r=19 ∧ Z=3 := by
  have u : Z ≤ 3 := by omega
  interval_cases r
  · have w : Z ≤ 2 := by omega
    interval_cases Z
    · exact Or.inl plan17z1
    · exact Or.inl plan17z2
  · have w : Z ≤ 2 := by omega
    interval_cases Z
    · exact Or.inl plan18z1
    · exact Or.inl plan18z2
  · interval_cases Z
    · exact Or.inl plan19z1
    · exact Or.inl plan19z2
    · exact Or.inr ⟨rfl,rfl⟩
  · interval_cases Z
    · exact Or.inl plan20z1
    · exact Or.inl plan20z2
    · exact Or.inl plan20z3
  · interval_cases Z
    · exact Or.inl plan21z1
    · exact Or.inl plan21z2
    · exact Or.inl plan21z3
  · interval_cases Z
    · exact Or.inl plan22z1
    · exact Or.inl plan22z2
    · exact Or.inl plan22z3
  · interval_cases Z
    · exact Or.inl plan23z1
    · exact Or.inl plan23z2
    · exact Or.inl plan23z3

end Hatch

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

namespace Forest
open Arcs Coast
open Cutset (Span)
open Glacier (cut_weights value)

variable {Q T Q' T' z m H M M' : ℝ}

def fare (a : ℕ) : ℝ :=
  if a ≤ 1 then 0 else if a = 2 then 0.8 else if a = 3 then 1.08 else 1.27
def quad (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.22 else 0.454
def tilt (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.865 else 0.89

def unit (a : ℕ) (Q T : ℝ) : ℝ := fare a+quad a*Q+tilt a*T
def phi (a : ℕ) (δ Q T : ℝ) : ℝ :=
  unit a Q T * Q + (2+1.04*δ+T)*T

lemma prices (a : ℕ) :
    0 ≤ fare a ∧ fare a ≤ 1.27 ∧ 0 ≤ quad a ∧ quad a ≤ 0.454 ∧
    0 ≤ tilt a ∧ tilt a ≤ 1.06 := by
  by_cases h : a ≤ 4
  · interval_cases a <;> norm_num [fare,quad,tilt]
  norm_num [fare,quad,tilt,show ¬a ≤ 2 by omega,show ¬a ≤ 1 by omega,
    show a ≠ 2 by omega,show a ≠ 3 by omega,show a ≠ 4 by omega]

lemma more (le : b ≤ a) (nq : 0 ≤ Q) (nt : 0 ≤ T) (ut : T ≤ 0.671) :
    unit b Q T ≤ unit a Q T := by
  have step : ∀ i : ℕ, unit i Q T ≤ unit (i+1) Q T := by
    intro i
    by_cases h : i ≤ 4
    · interval_cases i <;> norm_num [unit,fare,quad,tilt] <;> linarith only [nq,nt,ut]
    simp [unit,fare,quad,tilt,show ¬i ≤ 2 by omega,show ¬i ≤ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show ¬i+1 ≤ 2 by omega,show ¬i+1 ≤ 1 by omega,
      show i+1 ≠ 2 by omega,show i+1 ≠ 3 by omega,show i+1 ≠ 4 by omega]
  exact monotone_nat_of_le_succ step le

lemma unit_nn (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) : 0 ≤ unit a Q T :=
  add_nonneg (add_nonneg (prices a).1 (mul_nonneg (prices a).2.2.1 nq))
    (mul_nonneg (prices a).2.2.2.2.1 nt)

lemma unit_inc (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (ut : T' ≤ 0.671) :
    unit b Q' T' ≤ unit a Q T := by
  apply (more le nq nt ut).trans
  unfold unit
  exact add_le_add (by gcongr;exact (prices a).2.2.1)
    (mul_le_mul_of_nonneg_left lt (prices a).2.2.2.2.1)

lemma rise (d : Span δ) (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (ut : T' ≤ 0.671) :
    phi b δ Q' T' ≤ phi a δ Q T := by
  apply add_le_add (mul_le_mul (unit_inc le nq uq nt lt ut) uq nq
    (unit_nn a (nq.trans uq) (nt.trans lt)))
  exact mul_le_mul (by linarith only [lt]) lt nt (by linarith only [d.ld,nt,lt])

lemma cap (d : Span δ) (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) (top : Q+1.53*T ≤ 1.026) :
    phi a δ Q T ≤ 1.85 := by
  have u : unit a Q T ≤ 1.27+0.454*Q+1.06*T := by
    obtain ⟨_,i,_,j,_,k⟩ := prices a
    unfold unit
    linarith only [i,mul_le_mul_of_nonneg_right j nq,mul_le_mul_of_nonneg_right k nt]
  unfold phi
  linarith only [mul_le_mul_of_nonneg_right u nq,mul_le_mul_of_nonneg_right d.ud nt,
    mul_nonneg nq nt,mul_le_mul_of_nonneg_left top
      (show 0 ≤ 0.454*Q+0.656*T by positivity),sq_nonneg T,top,nq,nt]

def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  value G X w a+1.53*lengthCost X w l ≤ 1.026 ∧
    value G X w a+2.53*δ ≤ 1.026

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X,w i)-(a:ℝ) ≤ δ*phi a δ (value G X w a) (lengthCost X w l)

def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b →
      (b:ℝ) ≤ ∑ i ∈ Y, v i → Safe N Y v t δ b → Target N Y v t δ b


lemma unroll (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :
    value G X w a = sq G X w - ∑ i ∈ X,w i := by
  unfold value energy
  ring

lemma core_nn (h : System G X w l δ a) (pa : 0 < a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) : 0 ≤ value G X w a :=
  add_nonneg (h.energy_nn pa) (sub_nonneg.mpr ge)

lemma reduce (h : System G X w l δ a) (pa : 0 < a) (d : Span δ)
    (box : Box G X w l δ) (ir : Iris.Bound G X w l δ) (ok : Safe G X w l δ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Iris.Bound G X v l δ → Safe G X v l δ a →
      (a:ℝ) ≤ ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+1.98*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := d.pd
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+1.98*δ) with sm|lg
  · exact bound _ h box ir ok ge sm
  obtain ⟨v,t,b,e,y,u,sm⟩ := cut_weights h pa box (by linarith only [d.ud])
    (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l δ a := by
    unfold Safe value at *
    constructor <;> linarith only [ok.1,ok.2,y,u,lg,e]
  have ge' : (a:ℝ) ≤ ∑ i ∈ X, v i := by linarith only [e,pd]
  have z := bound _ t b (ir.shrink (Subset.refl _) sm) s ge' e.le
  have c := cap d a (core_nn t pa ge') (len_nonneg t.pos.nn t.len) s.1
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (d : Span δ) :
    Target G X w l δ 1 := by
  have j := Sharp.last h gap d.pd.le (by linarith only [d.ud] : δ ≤ 0.06) rfl
  simpa [Target,phi,unit,fare,quad,tilt] using sub_le_iff_le_add.mpr
    (by linarith only [j] : (∑ i ∈ X,w i) ≤
      δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l)+1)

lemma second (h : System G X w l δ 2) (gap : Sharp.Gap X l) (d : Span δ)
    (ge : ((2:ℕ):ℝ) ≤ ∑ i ∈ X,w i) (up : (∑ i ∈ X,w i) ≤ ((2:ℕ):ℝ)+1.98*δ)
    (s : Safe G X w l δ 2) : Target G X w l δ 2 := by
  by_contra bad
  have gm := core_nn h (by decide) ge
  have top := s.1
  have t : lengthCost X w l ≤ 0.67 := by
    by_contra! t
    have nt := len_nonneg h.pos.nn h.len
    have j := h.energy_nn (by decide : 0 < 2)
    have lo : 1 ≤ phi 2 δ (value G X w 2) (lengthCost X w l) := by
      unfold phi
      linarith only [mul_nonneg (unit_nn 2 gm nt) gm,mul_nonneg d.pd.le nt,
        sq_nonneg (lengthCost X w l),t]
    have m := lt_of_not_ge (show ¬(∑ i ∈ X,w i)-((2:ℕ):ℝ) ≤
      δ * phi 2 δ (value G X w 2) (lengthCost X w l) from bad)
    have le : δ ≤ value G X w 2 := by
      unfold value at *
      linarith only [j,m,mul_le_mul_of_nonneg_left lo d.pd.le]
    linarith only [le,d.ld,top,t]
  push_cast at ge up
  have h₂ := Cutset.Sage.two h gap d rfl (unroll G X w 2).symm rfl ge
    (by linarith only [up,d.ud]) top t
  apply bad
  unfold Target
  push_cast
  unfold Cutset.Sage.phi at h₂
  rw [show phi 2 δ (value G X w 2) (lengthCost X w l)=
    (2+1.04*δ+lengthCost X w l)*lengthCost X w l+0.8*value G X w 2 by
     simp only [phi,unit,fare,quad,tilt];norm_num;ring]
  exact h₂

lemma restore [Fintype W] {N : Web W} {Y : Finset W} {v u : W → ℝ}
    (p : Span δ) (le : b ≤ a) (safe : Safe G X w l δ a) (ge : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (j : Holds δ b) (pb : 0 < b)
    (h : System N Y v u δ b) (box : Box N Y v u δ) (gap : Sharp.Gap Y u) (ir : Iris.Bound N Y v u δ)
    (ae : energy N Y v b ≤ energy G X w a)
    (te : lengthCost Y v u ≤ lengthCost X w l)
    (me : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ Y,v i)-(b:ℝ)) : Target G X w l δ a := by
  obtain ⟨t,d,bx,e,y,f,sm⟩ := cut_weights (m:=(b:ℝ)+((∑ i ∈ X,w i)-(a:ℝ))) h pb box (by linarith only [p.ud])
    (le_add_of_nonneg_right (sub_nonneg.mpr ge)) (by linarith only [me])
  have s : Safe N Y t u δ b := by
    unfold Safe value at *
    constructor <;> linarith only [safe.1,safe.2,ae,te,y,f,e]
  have gem : (b:ℝ) ≤ ∑ i ∈ Y, t i := by linarith only [ge,e]
  have q := j d bx gap (ir.shrink (Subset.refl _) sm) pb gem s
  have nn := core_nn d pb gem
  have ut : lengthCost Y t u ≤ 0.671 := by linarith only [nn,s.1]
  have v : value N Y t b ≤ value G X w a := by unfold value;linarith only [y,ae,e]
  have g := rise p le nn v (len_nonneg d.pos.nn d.len) (f.trans te) ut
  unfold Target at *
  linarith only [e,q,mul_le_mul_of_nonneg_left g p.pd.le]

lemma skip [Fintype V] (j : Holds δ a) (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (safe : Safe G X w l δ (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Target G X w l δ (a+1) := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))

  refine restore p (by omega) safe ge j pa t (v.box box sub R) (gap.update v.toReady sub)
    (ir.step v.toReady sub h.len R) (by linarith only [s,sq_nonneg z]) (by linarith only [e,nd]) ?_
  rw [new_total (Arcs.empty V) sub,n,empty_total]
  push_cast
  linarith only [nz]



structure Board (δ H m T z Q : ℝ) (a : ℕ)  : Prop extends Cutset.Span δ where
  three : 3 ≤ a
  bm : (a:ℝ) ≤ m
  mb : m ≤ (a:ℝ)+1.98*δ
  nt : 0 ≤ T
  pz : 0 < z
  nh : 0 ≤ H
  eq : H+m*z=Q
  pal : Q ≤ δ*((m+T)^2-m)
  top : Q+1.53*T ≤ 1.026
  start : Q+2.53*δ ≤ 1.026
  fail : δ*phi a δ Q T < m-(a:ℝ)

namespace Board
variable (bd : Board δ H m T z Q a)
include bd

lemma pd : 0 < δ := bd.toSpan.pd

lemma floor : 3 ≤ m := (show (3:ℝ) ≤ a by exact_mod_cast bd.three).trans bd.bm

lemma mz : m*z ≤ Q := by linarith only [bd.eq,bd.nh]
lemma az : (a:ℝ)*z ≤ Q := (mul_le_mul_of_nonneg_right bd.bm bd.pz.le).trans bd.mz
lemma base : 3*z ≤ Q := (mul_le_mul_of_nonneg_right bd.floor bd.pz.le).trans bd.mz
lemma nq : 0 ≤ Q := by linarith only [bd.base,bd.pz]
lemma ut : T ≤ 0.671 := by linarith only [bd.top,bd.nq]
lemma uq : Q ≤ 0.917 := by linarith only [bd.start,bd.ld]
lemma slope {c : ℝ} (uc : T ≤ c*m) : z ≤ δ*(m-1+(2+c)*T) := by
  apply le_of_mul_le_mul_left _ (by linarith only [bd.floor] : 0 < m)
  linarith only [bd.pal,bd.mz,mul_nonneg (mul_nonneg bd.pd.le bd.nt) (sub_nonneg.mpr uc)]
lemma inc : m ≤ (a:ℝ)+0.117 := by linarith only [bd.mb,bd.ud]

lemma uz : z ≤ 0.202 := by
  by_contra! bad
  have f : a < 5 := by
    by_contra! f
    have u : (5:ℝ) ≤ a := by exact_mod_cast f
    linarith only [bd.uq,bad,bd.az,mul_le_mul_of_nonneg_right u bd.pz.le]
  have tr := bd.three
  have m' := bd.inc
  have u := bd.az
  interval_cases a
  · norm_num at m' u
    have t : T ≤ 0.275 := by linarith only [bd.top,u,bad]
    linarith only [bad,bd.ud,bd.slope (c:=0.1) (by linarith only [bd.floor,t]),
      mul_le_mul_of_nonneg_left (show m-1+(2+0.1)*T ≤ 2.7 by linarith only [m',t]) bd.pd.le]
  norm_num at m' u
  have t : T ≤ 0.143 := by linarith only [bd.top,u,bad]
  linarith only [bad,bd.ud,bd.slope (c:=0.05) (by linarith only [bd.floor,t]),
    mul_le_mul_of_nonneg_left (show m-1+(2+0.05)*T ≤ 3.414 by linarith only [m',t]) bd.pd.le]

lemma roof : Q ≤ δ*(((a:ℝ)+0.117+T)^2-((a:ℝ)+0.117)) := by
  linarith only [bd.pal,mul_nonneg (mul_nonneg bd.pd.le (sub_nonneg.mpr bd.inc))
    (show 0 ≤ (a:ℝ)+0.117+m+2*T-1 by linarith only [bd.inc,bd.floor,bd.nt])]

lemma pay : H+z*((a:ℝ)+δ*phi a δ Q T) ≤ Q := by
  linarith only [bd.eq,mul_le_mul_of_nonneg_left bd.fail.le bd.pz.le]

end Board

abbrev State (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ z : ℝ) :=
  Board δ (∑ i ∈ X,w i*surplus G X w z i) (∑ i ∈ X,w i)
    (lengthCost X w l) z (value G X w a) a

lemma state (d : Span δ) (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ba : 3 ≤ a) (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X,w i) ≤ (a:ℝ)+1.98*δ)
    (s : Safe G X w l δ a) (pz : 0 < z) (bad : ¬Target G X w l δ a) : State G X w l a δ z := by
  refine ⟨d,ba,ge,up,len_nonneg h.pos.nn h.len,pz,?_,?_,?_,s.1,s.2,lt_of_not_ge bad⟩
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · linarith only [Mast.excess G X w a z,show value G X w a =
      energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ)) by rfl]
  rw [unroll]
  linarith only [h.test]

end Forest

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

namespace Cherry
open Arcs Wall Hatch
open Cutset (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def full (δ Q T : ℝ) := (1.27+0.454*Q+0.89*T)*Q+(2+1.04*δ+T)*T

lemma high (a : ℕ) (la : 5 ≤ a) (δ Q T : ℝ) :
    Forest.phi a δ Q T = full δ Q T := by
  simp [Forest.phi,Forest.unit,Forest.fare,Forest.tilt,Forest.quad,full,
    show ¬a ≤ 1 by omega,show ¬a ≤ 2 by omega,show a ≠ 2 by omega,show a ≠ 3 by omega,
    show a ≠ 4 by omega]

lemma entry (p : Span δ) (nt : 0 ≤ t)
    (top : u+1.53*t ≤ 1.026) (s : full δ u t * δ ≤ t) : u+2.53*δ ≤ 1.026 := by
  by_contra! h
  have lu : 0.877 ≤ u := by linarith only [p.ud,h]
  have q : 1.461 + 2.78*t ≤ full δ u t := by
    unfold full
    linarith only [lu,nt,mul_le_mul_of_nonneg_right lu nt,
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.877) lu,
      mul_nonneg p.pd.le nt,sq_nonneg t]
  have f : 1.654 ≤ full δ u t := by
    linarith only [q,s,nt,mul_le_mul_of_nonneg_left p.ld
      (show 0 ≤ full δ u t by linarith only [q,nt])]
  linarith only [top,h,s,p.pd,mul_le_mul_of_nonneg_right f p.pd.le]

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : Hatch.scale*(X*(1270*r*L+454*r*X)+T*((2000*r+1040)*L+890*r*X+1000*r*T)) <
      (Hatch.scale+A)*(1000*r*L^2)) :
    full δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (show full δ u t ≤ full δ (X/L) t by
    have q := (le_div_iff₀' pl).mpr ux
    unfold full
    gcongr)
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit full
  unfold Hatch.scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.53*t ≤ 1.026 ∧ full δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := Hatch.scale*r
  let n := Hatch.scale*Z+A
  let L := Hatch.scale*b^2
  let T := n*Hatch.scale*b
  let X := Hatch.scale*(b^2+Hatch.scale^2)+c*n^2-(Hatch.scale*(b*(Hatch.scale*Z+n)+(Hatch.scale*Z)^2)+k*Hatch.scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b Hatch.scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n Hatch.scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((Hatch.scale+A)*Hatch.scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m Hatch.scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : Hatch.scale*(b^2+Hatch.scale^2)+c*n^2 ≤ X+(Hatch.scale*(b*(Hatch.scale*Z+n)+(Hatch.scale*Z)^2)+k*Hatch.scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold Hatch.scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (100000*((b:ℝ)*(100000*Z+n)+(100000*Z:ℝ)^2)+k*(100000:ℝ)^2) =
        100000*((b:ℝ)^2+100000^2)+c*(n:ℝ)^2 := by
      unfold L b n Hatch.scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+1530*T ≤ 1026*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.53*t ≤ 1.026
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2

theorem launch (cert : ∀ i, Forest.Holds δ i) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (la : 5 ≤ a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (nz : 1 ≤ Z) (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have pa : 0 < a := by omega
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := v.save_order
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have ge : (a:ℝ) ≤ ∑ i ∈ (X\row G X x).disjSum D.E,D.newW w i := by
    rw [D.new_total sub,size,n]
    linarith only [norm,show 0 ≤ (1+unit A)*δ by unfold unit;have := p.pd;positivity]
  have sm : full δ (energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      (1+unit A)*δ) D.total * δ ≤ D.total := by
    rw [eq] at *
    linarith only [mul_le_mul_of_nonneg_right uc.le p.pd.le,z0,
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Z by exact_mod_cast nz) p.pd.le]
  have claim := cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa ge (by
    unfold Forest.Safe Glacier.value
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨u,entry p v.total_nn u sm⟩)
  unfold Forest.Target Glacier.value at claim
  rw [line,D.new_total sub,size,n,norm,high a la] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])



open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}

def gate (r Z : ℕ) : Gate := fun A E => price r Z A 400000 E

lemma first (cert : ∀ i, Forest.Holds δ i) [Fintype V] (M : Core N r X (a+1)) (la : 5 ≤ a)
    (p : Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (gate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.ud
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine launch cert h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) (Iris.root M pd rate) la p rate en L size hx count nz rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 400000=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus




end Cherry
end
end Packet617

end Bounty
