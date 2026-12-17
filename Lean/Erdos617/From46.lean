import Erdos617.From56

/-! The range from 46 through 55. -/

namespace Bounty

/- X. The estimates for r from 46 to 55 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Shell
open Strong Strong.Sample Soft Track Infer

variable {c k z T Q b : ℝ} {h s : V → ℝ}

lemma weighted_cs (m : Positive X w) (h : V → ℝ) :
    (∑ i ∈ X,w i * h i)^2 ≤ (∑ i ∈ X,w i)*(∑ i ∈ X,w i * (h i)^2) := by
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e]
  have l := (div_le_iff₀ (sum_pos m ne)).mp (sq_sum_div_le_sum_sq_div X (weighted w h) m)
  rw [mul_comm]
  apply l.trans_eq
  congr 1
  exact sum_congr rfl fun i hi => by unfold weighted; have := m i hi; field_simp

lemma bill_sq (m : Sample G Y C w l h c k T) :
    let E := lengthCost C w l
    let a := ∑ i ∈ Y\C, weighted w h i
    let j := extra (Y\C) w l h
    (c+a+E+j)^2 ≤ c^2 + 2*(c+E)*a + (2*c+T)*E + 2*c*j +
      (k+T)*(∑ i ∈ Y\C,w i*l i*(h i)^2) := by
  intro E a j
  have pw := m.pos.mono (sdiff_subset (s:=Y) (t:=C))
  have pl : Positive (Y\C) (fun i => w i*l i) :=
    fun i hi => mul_pos (pw i hi) (by linarith only [m.len _ (mem_sdiff.mp hi).1])
  have n : 0 ≤ ∑ i ∈ Y\C,w i*l i*(h i)^2 :=
    sum_nonneg fun i hi => mul_nonneg (pl.nn i hi) (sq_nonneg _)
  have leq : (∑ i ∈ Y\C,w i*l i) = k+lengthCost (Y\C) w l := by
    rw [← m.other,lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have m0 : E+lengthCost (Y\C) w l ≤ T := by
    rw [add_comm]
    exact (sum_sdiff m.sub).le.trans m.up
  have m1 : a+j = ∑ i ∈ Y\C,w i*l i*h i := by
    unfold a j extra
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold weighted; ring
  have m2 : 2*j ≤ lengthCost (Y\C) w l + ∑ i ∈ Y\C,w i*l i*(h i)^2 := by
    unfold j lengthCost extra
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_nonneg (mul_nonneg (pw.nn i hi) (sub_nonneg.mpr (m.len _ (mem_sdiff.mp hi).1)))
      (sq_nonneg (1-h i)),mul_nonneg (pw.nn i hi) (sq_nonneg (h i))]
  have g := weighted_cs pl h
  rw [← m1,leq] at g
  have ne : 0 ≤ E := m.bounds.2.1
  linarith only [g,mul_le_mul_of_nonneg_left m2 ne,mul_le_mul_of_nonneg_right m0 (add_nonneg ne n)]

def rate (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*(k+T))*x-δ*(2*c+(k+T)*x)*t)

lemma square (m : Sample G Y C w l h c k T) (p : Pal G Y w l δ) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * rate δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q := by
  have t := p _ m.pn
  rw [m.weight,m.form,m.norm] at t
  have r := bill_sq m
  dsimp only at r
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*c)*extra (Y\C) w l h - δ*(k+T)*(∑ i ∈ Y\C,w i*l i*(h i)^2))
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold rate weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd]

lemma study {z E₀ ρ : ℝ} (m : Survey G X Y w l t δ c k b T)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t s c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * rate δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := square j (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x


variable {γ ν β e E P J H F R S m : ℝ}
def cost (δ γ c k T E S m u f x : ℝ) :=
  S*rate δ c k T E f u x 0 + m*γ*u
def bound (δ γ c _k T E S m : ℝ) :=
  S*((1-δ)*c*(1-c)+δ*(2*c+T)*E) + m*γ*(T-E)
def Claim (δ z γ c k e T E P F J R S m : ℝ) :=
  0 ≤ S ∧ 0 ≤ m ∧ ∀ u h f r, Point δ z γ 0 0 c k e P (γ*E) F J u h f r →
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧
      k*(r-cost δ γ c k T E S m u f x) + bound δ γ c k T E S m ≤ R+(k-z)+P+γ*E

section
open Arcs
variable (p : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include p

lemma total {x : V → ℝ} (n : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (ns : 0 ≤ S) (nm : 0 ≤ m) :
    (∑ i ∈ tail Y t,rem w t i*cost δ γ c k T E S m (l i-1) (Track.front G Y w t i) (x i)) ≤
        bound δ γ c k T E S m := by
  have b : Bonus G X Y w t (fun _ => 0) c (1+e) z 0 := ⟨le_rfl,fun i _ => by simp⟩
  have g := study p.survey n u b p.len
  rw [zero_mul,add_zero] at g
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left g ns)
    (mul_le_mul_of_nonneg_left p.length (mul_nonneg nm p.nγ)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by unfold cost; rw [front_eq p.book.cut]; ring)

theorem apply_claim (pk : 0 < k)
    (c₀ : Claim δ z γ c k e T E (P+ν*J) (variance Y w t) J R S m) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x nx ux done using fun i (hi : i ∈ tail Y t) =>
    c₀.2.2 _ _ _ _ (Fold.discount (p.point hi) p.nν p.nβ p.nJ)
  let cap := bound δ γ c k T E S m
  let fee i := cost δ γ c k T E S m (l i-1) (Track.front G Y w t i) (x i)
  have pc : (∑ i ∈ tail Y t,rem w t i * fee i) ≤ cap := total p nx ux c₀.1 c₀.2.1
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-fee i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+(P+ν*J)+γ*E) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (p.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := p.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,p.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-fee i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * fee i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← p.survey.other]
      conv_rhs => rhs; lhs; rw [← p.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]

end

end Shell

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

namespace Quartz
open Arcs Pool
variable {u : V × V → ℝ} {e : V × V} {c : ℝ}

def raw (G : Web V) (Y : Finset V) (u : V × V → ℝ) : Arcs V (V × V) :=
  ⟨edges G Y Y,Prod.fst,Prod.snd,u⟩

def score (G : Web V) (Y : Finset V) (u : V × V → ℝ) :=
  2*(raw G Y u).total - ∑ i ∈ Y,(raw G Y u).pay i ^ 2

def Tame (u : V × V → ℝ) := ∀ e, 0 ≤ u e ∧ u e ≤ 1

lemma best [Fintype V] (G : Web V) (Y : Finset V) :
    ∃ u, Tame u ∧ ∀ v, Tame v → score G Y v ≤ score G Y u := by
  have t : Continuous (score G Y) := by
    unfold score total pay both gather raw
    have mul (b : Prop) [Decidable b] (x : ℝ) : (if b then x else 0) = (if b then 1 else 0)*x := by split <;> simp
    simp only [Pi.add_apply,show ∀ (b : Prop) [Decidable b] (u : V × V → ℝ) (i : V × V), (if b then u i else 0) = (if b then 1 else 0)*u i from fun b _ u i => mul _ _]
    fun_prop
  obtain ⟨u,hu,h⟩ := (isCompact_Icc (a := (0:V × V → ℝ)) (b:=fun _ => 1)).exists_isMaxOn
    ⟨0,le_rfl,fun _ => zero_le_one⟩ t.continuousOn
  exact ⟨u,fun i => ⟨hu.1 i,hu.2 i⟩,fun v hv =>
    h ⟨fun i => (hv i).1,fun i => (hv i).2⟩⟩

def vary (u : V × V → ℝ) (e : V × V) (c : ℝ) (j : V × V) :=
  u j + if j = e then c else 0

lemma tame_vary (t : Tame u) (low : 0 ≤ u e+c) (high : u e+c ≤ 1) : Tame (vary u e c) := by
  intro j
  by_cases he : j=e
  · simp only [vary,he,ite_true]; exact ⟨low,high⟩
  simpa only [vary,ite_eq_right he,add_zero] using t j

lemma charges (u : V × V → ℝ) (e : V × V) (he : e ∈ edges G Y Y)
    (c : ℝ) (f : V × V → V) (i : V) :
    gather (edges G Y Y) f (vary u e c) i =
    gather (edges G Y Y) f u i + if f e=i then c else 0 := by
  unfold gather
  rw [show (if f e=i then c else 0) =
    ∑ j ∈ edges G Y Y, if j=e then (if f j=i then c else 0) else 0 by
      rw [sum_ite_eq',ite_eq_left he],← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold vary; split_ifs <;> simp_all


lemma vary_score (u : V × V → ℝ) (e : V × V) (he : e ∈ edges G Y Y) (c : ℝ) :
    score G Y (vary u e c) = score G Y u +
      2*c*(1-(raw G Y u).pay e.1-(raw G Y u).pay e.2-c) := by
  obtain ⟨hy,hz,g⟩ := edges_mem he
  have ne : e.1 ≠ e.2 := fun t => g (by rw [t]; exact G.diag _)
  let d := raw G Y u
  let a := raw G Y (vary u e c)
  let p := fun (i j : V) => if j = i then 2*c*d.pay j+c^2 else 0
  have eq : (∑ i ∈ Y,(a.pay i)^2) =
      (∑ i ∈ Y,(d.pay i)^2)+(∑ i ∈ Y,p e.1 i)+(∑ i ∈ Y,p e.2 i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [p,a,d,pay,both,Pi.add_apply,raw,charges u e he c]
    by_cases h : i=e.1
    · rw [h]; simp only [ite_true,ite_eq_right ne.symm,ite_eq_right ne]; ring
    by_cases j : i=e.2
    · rw [j]; simp only [ite_true,ite_eq_right ne.symm,ite_eq_right ne]; ring
    simp [h,j,Ne.symm h,Ne.symm j]
  have tot : a.total=d.total+c := by
    simp only [total,a,d,raw,vary,sum_add_distrib,sum_ite_eq',ite_eq_left he]
  change 2*a.total - _ = 2*d.total - _ + 2*c*(1-d.pay e.1-d.pay e.2-c)
  unfold p at eq
  rw [sum_ite_eq',sum_ite_eq',ite_eq_left hy,ite_eq_left hz] at eq
  change 2*a.total - (∑ i ∈ Y,(a.pay i)^2) = _
  rw [tot,eq]
  ring

lemma cover (t : Tame u) (op : ∀ v, Tame v → score G Y v ≤ score G Y u)
    (he : e ∈ edges G Y Y) :
    1 ≤ (raw G Y u).pay e.1+(raw G Y u).pay e.2 := by
  have n : 0 ≤ (raw G Y u).pay e.2 := both_nn (D:=raw G Y u) (fun i _ => (t i).1) _
  have a : u e ≤ (raw G Y u).pay e.1 := by
    have h : 0 ≤ gather (edges G Y Y) Prod.snd u e.1 :=
      gather_nn _ (fun i _ => (t i).1) _
    refine le_trans ?_ (le_add_of_nonneg_right h)
    unfold gather
    apply le_trans _ (single_le_sum (f:=fun j : V × V => if j.1=e.1 then u j else 0) (s:=edges G Y Y) (fun i _ => ?_) he)
    · simp
    split <;> [exact (t i).1; exact le_rfl]
  by_contra! l
  let c := (1-(raw G Y u).pay e.1-(raw G Y u).pay e.2)/2
  have pc : 0 < c := by unfold c; linarith
  have g := op _ (tame_vary t (e:=e) (c:=c) (add_nonneg (t e).1 pc.le) (by unfold c; linarith))
  rw [vary_score u e he] at g
  linarith only [g,mul_pos (show 0<2*c by positivity)
    (show 0 < 1-(raw G Y u).pay e.1-(raw G Y u).pay e.2-c by unfold c; linarith)]


lemma tight (t : Tame u) (op : ∀ v, Tame v → score G Y v ≤ score G Y u)
    (he : e ∈ edges G Y Y) (pu : 0 < u e) :
    (raw G Y u).pay e.1+(raw G Y u).pay e.2 = 1 := by
  refine le_antisymm ?_ (cover t op he)
  by_contra! hh
  let c := min (u e) (((raw G Y u).pay e.1+(raw G Y u).pay e.2-1)/2)
  have pc : 0 < c := lt_min pu (by linarith)
  have g := op _ (tame_vary t (e:=e) (c:=-c) (by have : c ≤ u e := min_le_left ..; linarith)
    (by linarith only [(t e).2,pc]))
  rw [vary_score u e he] at g
  have ce : c ≤ ((raw G Y u).pay e.1+(raw G Y u).pay e.2-1)/2 := min_le_right ..
  linarith only [g,mul_pos pc (show 0 < (raw G Y u).pay e.1+(raw G Y u).pay e.2-1-c by linarith)]

structure Balanced (D : Arcs V W) (G : Web V) (Y : Finset V) : Prop extends D.Ready G Y where
  bound : ∀ i ∈ Y, ∀ j ∈ Y, ¬G.link i j → 1 ≤ D.pay i+D.pay j
  exact : ∀ e ∈ D.E, D.pay (D.fst e)+D.pay (D.snd e)=1
  order : ∀ e ∈ D.E, D.pay (D.snd e) ≤ D.pay (D.fst e)

def assign (G : Web V) (Y : Finset V) (u : V × V → ℝ) : Arcs V (V × V) where
  E := (edges G Y Y).filter (fun e => 0 < u e)
  fst e := if (raw G Y u).pay e.2 ≤ (raw G Y u).pay e.1 then e.1 else e.2
  snd e := if (raw G Y u).pay e.2 ≤ (raw G Y u).pay e.1 then e.2 else e.1
  wt := u

lemma agree (t : Tame u) (G : Web V) (Y : Finset V) :
    (assign G Y u).pay=(raw G Y u).pay := by
  ext i
  simp only [pay,both,Pi.add_apply,gather,assign,raw,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : 0 < u j
  · rw [ite_eq_left h]
    split <;> simp_all [add_comm]
  simp [le_antisymm (le_of_not_gt h) (t j).1]

theorem obtain_balanced [Fintype V] (G : Web V) (Y : Finset V) :
    ∃ D : Arcs V (V × V), Balanced D G Y := by
  obtain ⟨u,t,op⟩ := best G Y
  let D := assign G Y u
  have h : D.pay=(raw G Y u).pay := agree t _ _
  refine ⟨D,⟨fun i hi => (mem_filter.mp hi).2,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,_⟩ := edges_mem (mem_filter.mp hi).1
    dsimp only [D,assign]; split <;> assumption
  · intro i hi
    obtain ⟨a,b,_⟩ := edges_mem (mem_filter.mp hi).1
    dsimp only [D,assign]; split <;> assumption
  · intro i hi
    have g := (edges_mem (mem_filter.mp hi).1).2.2
    dsimp only [D,assign]; split
    · exact g
    exact fun b => g (G.sym b)
  · intro i hi j hj g
    rw [h]
    exact cover t op (e:=(i,j)) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,g⟩)
  · intro i hi
    have g := tight t op (mem_filter.mp hi).1 (mem_filter.mp hi).2
    rw [h]
    dsimp only [D,assign]
    split <;> linarith only [g]
  intro i _
  rw [h]
  dsimp only [D,assign]
  split <;> linarith


lemma spend (a : D.Ready G Y) (u : W → ℝ) (i : V) :
    let v e := (u e)^2/D.wt e
    (D.both u i)^2 ≤ D.both v i*D.pay i := by
  intro v
  rcases eq_or_lt_of_le (a.pay_nn i) with h|h
  · simp [← h,a.no_load h.symm]
  let x := D.both u i/D.pay i
  have eq : D.pay i*x=D.both u i := mul_div_cancel₀ _ h.ne'
  have t : 2*x*D.both u i ≤ D.both v i + x^2*D.pay i := by
    simp only [pay,both,Pi.add_apply,gather,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have p : 2*x*u j ≤ v j+x^2*D.wt j := by
      unfold v
      rw [← sub_le_iff_le_add,le_div_iff₀ (a.pos _ hj)]
      linarith only [sq_nonneg (u j-x*D.wt j)]
    split_ifs <;> linarith only [p]
  rw [← eq] at t ⊢
  linarith only [mul_le_mul_of_nonneg_right t h.le]

lemma scaled (a : D.Ready G Y)
    (tight : ∀ e ∈ D.E, D.pay (D.fst e)+D.pay (D.snd e) ≤ 1)
    (pd : 0 < δ) (ud : δ ≤ 1) :
    (D.scale δ).Valid G Y (fun _ => δ) δ := by
  refine ⟨⟨fun i hi => mul_pos pd (a.pos i hi),a.left,a.right,a.gap⟩,?_,?_⟩
  · intro i hi
    rw [scale_pay]
    apply mul_le_of_le_one_right pd.le
    rcases eq_or_ne (D.pay i) 0 with b|b
    · linarith only [b]
    by_contra! l
    have t : D.pay i = 0 := by
      rw [pay,both,Pi.add_apply,gather,gather]
      have s (e : W) (he : e ∈ D.E) : D.fst e ≠ i ∧ D.snd e ≠ i := by
        constructor <;> intro eq
        · have := tight _ he
          rw [eq] at this
          linarith only [l,this,a.pay_nn (D.snd e)]
        · have := tight _ he
          rw [eq] at this
          linarith only [l,this,a.pay_nn (D.fst e)]
      rw [sum_eq_zero fun e he => ite_eq_right (s e he).1,
        sum_eq_zero fun e he => ite_eq_right (s e he).2,add_zero]
    exact b t
  intro v n
  let u e := v e ^ 2/D.wt e
  have s : (∑ i ∈ Y, (D.both v i)^2) ≤ ∑ e ∈ D.E,u e := by
    apply le_trans (sum_le_sum fun i _ => spend a v i)
    change (∑ i ∈ Y,D.both u i * D.pay i) ≤ _
    rw [a.integrate]
    exact sum_le_sum fun e he => mul_le_of_le_one_right
      (div_nonneg (sq_nonneg _) (a.pos.nn _ he)) (tight _ he)
  have e : normCost (D.scale δ).E (D.scale δ).wt v = (∑ e ∈ D.E,u e)/δ := by
    rw [normCost,sum_div]
    exact sum_congr rfl fun _ _ => by dsimp only [scale,u]; ring
  rw [e,normCost,← sum_div]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s pd.le)
    (sub_nonneg.mpr ud)) (rect_nn G (fun _ _ => gather_nn _ n _) (fun _ _ => gather_nn _ n _))


def low (D : Arcs V W) (Y : Finset V) := Y.filter (fun i => D.pay i < 1/2)
def mid (D : Arcs V W) (Y : Finset V) := Y.filter (fun i => D.pay i = 1/2)
def high (D : Arcs V W) (Y : Finset V) := Y.filter (fun i => 1/2 < D.pay i)

lemma partition (D : Arcs V W) (Y : Finset V) :
    Y=(low D Y∪mid D Y)∪high D Y := by
  ext i
  simp only [low,mid,high,mem_union,mem_filter]
  rcases lt_trichotomy (D.pay i) (1/2) with l|l|l <;> tauto

lemma split_sum (D : Arcs V W) (Y : Finset V) (w : V → ℝ) :
    (∑ i ∈ Y,w i)=(∑ i ∈ low D Y,w i)+(∑ i ∈ mid D Y,w i)+(∑ i ∈ high D Y,w i) := by
  conv_lhs => rw [partition D Y]
  rw [sum_union, sum_union]
  · exact disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  exact disjoint_left.mpr fun i hi hj => by
    have t : 1/2 < D.pay i := (mem_filter.mp hj).2
    rcases mem_union.mp hi with h|h
    · exact t.not_ge (mem_filter.mp h).2.le
    · exact t.ne' (mem_filter.mp h).2

lemma partition_card (D : Arcs V W) (Y : Finset V) :
    (low D Y).card+(mid D Y).card+(high D Y).card=Y.card := by
  have h := split_sum D Y (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm

lemma weighted_sum (D : Arcs V W) (Y : Finset V) (v : V → ℝ) (P : V → Prop) [DecidablePred P] :
    (∑ i ∈ Y.filter P,D.pay i*v i) = ∑ i ∈ Y,D.pay i*(if P i then v i else 0) := by
  simp [sum_filter,mul_ite]

namespace Balanced
variable {i j : V} (m : Balanced D G Y)
include m

lemma up {e : W} (he : e ∈ D.E) : 1/2 ≤ D.pay (D.fst e) := by
  linarith only [m.exact _ he,m.order _ he]

lemma down {e : W} (he : e ∈ D.E) : D.pay (D.snd e) ≤ 1/2 := by
  linarith only [m.exact _ he,m.order _ he]

lemma fst_pos {e : W} (he : e ∈ D.E) : 0 < D.pay (D.fst e) := by
  linarith only [m.up he]

lemma snd_pos {e : W} (he : e ∈ D.E) : 0 < D.pay (D.snd e) := by
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (gather_nn D.fst m.pos.nn _))
  unfold gather
  exact (show 0 < (if D.snd e=D.snd e then D.wt e else 0) from by simpa using m.pos e he).trans_le
    (single_le_sum (f:=fun j => if D.snd j=D.snd e then D.wt j else 0)
      (fun j hj => by split; exact m.pos.nn j hj; exact le_rfl) he)

lemma incident (hi : D.pay i ≠ 0) : ∃ e ∈ D.E, D.fst e=i ∨ D.snd e=i := by
  by_contra! f
  apply hi
  rw [pay,both,Pi.add_apply,gather,gather]
  rw [sum_eq_zero fun e he => ite_eq_right (f e he).1,
    sum_eq_zero fun e he => ite_eq_right (f e he).2,add_zero]

lemma cap (i : V) : D.pay i < 1 := by
  rcases eq_or_ne (D.pay i) 0 with h|h
  · linarith only [h]
  obtain ⟨e,he,h|h⟩ := m.incident h
  · rw [← h]
    linarith only [m.snd_pos he,m.exact _ he]
  rw [← h]
  linarith only [m.fst_pos he,m.exact _ he]

lemma linked (hi : i ∈ low D Y) (hj : j ∈ Y) (dj : D.pay j ≤ 1/2) : G.link i j := by
  obtain ⟨u,g⟩ := mem_filter.mp hi
  by_contra a
  linarith only [m.bound i u j hj a,g,dj]

lemma full : Full G (low D Y) :=
  fun _ hi _ hj => m.linked hi (mem_filter.mp hj).1 (mem_filter.mp hj).2.le

lemma center (hi : i ∈ Y) (li : ∀ j ∈ Y,G.link i j) : D.pay i=0 := by
  by_contra h
  obtain ⟨e,he,eq|eq⟩ := m.incident h
  · exact m.gap _ he (eq.symm ▸ li _ (m.right _ he))
  · exact m.gap _ he (G.sym (eq.symm ▸ li _ (m.left _ he)))


lemma pay_low :
    (∑ i ∈ low D Y,D.pay i)=(∑ i ∈ high D Y,D.pay i) := by
  let L (i) := if D.pay i < 1/2 then (1:ℝ) else 0
  let H (i) := if 1/2 < D.pay i then (1:ℝ) else 0
  have a : (∑ i ∈ low D Y,D.pay i)=∑ i ∈ Y,D.both D.wt i * L i := by
    simp [pay,low,L,sum_filter,mul_ite]
  have b : (∑ i ∈ high D Y,D.pay i)=∑ i ∈ Y,D.both D.wt i * H i := by
    simp [pay,high,H,sum_filter,mul_ite]
  rw [a,b,m.integrate,m.integrate]
  refine sum_congr rfl fun e he => ?_
  simp only [cost,L,H]
  have t := m.exact _ he
  rw [ite_eq_right (m.up he).not_gt,ite_eq_right (m.down he).not_gt]
  split_ifs <;> norm_num <;> linarith

lemma pay_mid : (∑ i ∈ mid D Y,D.pay i)=(mid D Y).card/2 := by
  rw [sum_congr (s₁:=mid D Y) (f:=D.pay) rfl (g:=fun _ => (1:ℝ)/2) (fun _ hi => (mem_filter.mp hi).2),
    sum_const,nsmul_eq_mul]
  ring

lemma total :
    D.total = (mid D Y).card/4+∑ i ∈ high D Y,D.pay i := by
  have p := m.paid
  rw [split_sum D Y,m.pay_mid,m.pay_low] at p
  linarith only [p]

lemma bound_total :
    (mid D Y).card/4+(high D Y).card/2 ≤ D.total := by
  rw [m.total]
  refine add_le_add le_rfl (le_trans ?_ (sum_le_sum (s:=high D Y) (f:=fun _ => (1:ℝ)/2)
    fun i hi => (mem_filter.mp hi).2.le))
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma mid_size : (mid D Y).card ≠ 1 := by
  intro h
  obtain ⟨i,h⟩ := card_eq_one.mp h
  have hi : i ∈ mid D Y := h.symm ▸ mem_singleton_self _
  have p : D.pay i = 1/2 := (mem_filter.mp hi).2
  obtain ⟨e,he,hi⟩ := m.incident (i:=i) (by linarith only [p])
  have a : D.pay (D.fst e)=1/2 ∧ D.pay (D.snd e)=1/2 := by
    rcases hi with f|f <;> rw [← f] at p <;> constructor <;> linarith only [p,m.exact _ he]
  have u : D.fst e ∈ mid D Y := mem_filter.mpr ⟨m.left _ he,a.1⟩
  have v : D.snd e ∈ mid D Y := mem_filter.mpr ⟨m.right _ he,a.2⟩
  rw [h,mem_singleton] at u v
  exact m.gap _ he (by rw [u,v]; exact G.diag _)

lemma zero_fst (hi : D.pay i < 1/2) (u : W → ℝ) : gather D.E D.fst u i = 0 := by
  exact sum_eq_zero fun e he => ite_eq_right fun (eq : D.fst e=i) => hi.not_ge (eq ▸ m.up he)

lemma zero_snd (hi : 1/2 < D.pay i) (u : W → ℝ) : gather D.E D.snd u i = 0 := by
  exact sum_eq_zero fun e he => ite_eq_right fun (eq : D.snd e=i) => hi.not_ge (eq ▸ m.down he)

lemma fst_high (hi : 1/2 < D.pay i) : gather D.E D.fst D.wt i=D.pay i := by
  rw [pay,both,Pi.add_apply,m.zero_snd hi,add_zero]

lemma snd_low (hi : D.pay i < 1/2) : gather D.E D.snd D.wt i=D.pay i := by
  rw [pay,both,Pi.add_apply,m.zero_fst hi,zero_add]

lemma group (v : ℝ) (lv : 1/2 < v) :
    let A := Y.filter (fun i => D.pay i=v)
    let B := Y.filter (fun i => D.pay i=1-v)
    (A.card:ℝ)*v=(B.card:ℝ)*(1-v) := by
  intro A B
  have w (x : ℝ) :
      ((Y.filter (fun i => D.pay i=x)).card:ℝ)*x =
        ∑ e ∈ D.E,D.wt e * D.cost (fun j => if D.pay j=x then 1 else 0) e := by
    rw [← m.integrate,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    change (if D.pay i=x then x else 0)=D.pay i*(if D.pay i=x then 1 else 0)
    split <;> simp_all
  dsimp [A,B]
  rw [w,w]
  refine sum_congr rfl fun e he => ?_
  have t := m.exact _ he
  simp only [cost,ite_eq_right (show D.pay (D.snd e) ≠ v from (lt_of_le_of_lt (m.down he) lv).ne),
    ite_eq_right (show D.pay (D.fst e) ≠ 1-v by linarith only [m.up he,lv]),zero_add,add_zero]
  have w : D.pay (D.fst e)=v ↔ D.pay (D.snd e)=1-v := by constructor <;> intro u <;> linarith only [u,t]
  simp only [w]

lemma send (hi : 1/2 < D.pay i) {S : Finset V}
    (k : ∀ e ∈ D.E,D.fst e=i → D.snd e ∈ S) : D.pay i ≤ ∑ j ∈ S,D.pay j := by
  have a : D.pay i ≤ ∑ j ∈ S,gather D.E D.snd D.wt j := by
    rw [← m.fst_high hi,gather]
    unfold gather
    rw [sum_comm (s:=S)]
    refine sum_le_sum fun e he => ?_
    split
    next h =>
      simp only [sum_ite_eq,ite_eq_left (k e he h),le_refl]
    exact sum_nonneg fun _ _ => by split; exact m.pos.nn _ he; exact le_rfl
  exact a.trans (sum_le_sum fun j _ => le_add_of_nonneg_left (gather_nn _ m.pos.nn _))

lemma degree (hi : 1/2 < D.pay i) :
    D.pay i ≤ ((Pool.holes G (low D Y) i).card:ℝ)*(1-D.pay i) := by
  let S := Pool.holes G (low D Y) i
  let A := S.filter (fun j => D.pay j=1-D.pay i)
  have s (e : W) (he : e ∈ D.E) (t : D.fst e=i) : D.snd e ∈ A := by
    have h := m.exact _ he
    rw [t] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m.right _ he,by linarith⟩,
      by rw [← t]; exact m.gap _ he⟩,by linarith⟩
  refine (m.send hi s).trans ?_
  rw [sum_congr (s₁:=A) (f:=D.pay) rfl (g:=fun _ => 1-D.pay i) (fun _ h => (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (sub_nonneg.mpr (m.cap i).le)
end Balanced
end Quartz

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

namespace Quartz
open Arcs

def ash (D : Arcs V W) (G : Web V) (Y : Finset V) (i : V) :=
  ∑ j ∈ low D Y,(1-D.pay j)*(1-G.hit i j)

def bank (D : Arcs V W) (G : Web V) (i j : V) :=
  if D.pay j < 1/2 then (1-D.pay i)*(1-D.pay j)*(1-G.hit i j) else 0

def kept (D : Arcs V W) (i : V) := if D.pay i ≤ 1/2 then D.pay i else 0

namespace Balanced
variable {i j : V} (m : Balanced D G Y)
include m

lemma kept_sum :
    (∑ i ∈ Y,kept D i)=D.total+(mid D Y).card/4 := by
  have a : (∑ i ∈ low D Y,kept D i) = ∑ i ∈ low D Y,D.pay i :=
    sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2.le
  have b : (∑ i ∈ mid D Y,kept D i) = ∑ i ∈ mid D Y,D.pay i :=
    sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2.le
  have c : (∑ i ∈ high D Y,kept D i) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (mem_filter.mp hi).2.not_ge
  rw [split_sum D Y,a,b,c,m.pay_mid,m.pay_low,m.total]
  ring

lemma reserve {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) (hi : i ∈ Y) (hj : j ∈ Y) :
    d*(gather D.E D.snd D.wt i*kept D j) + bank D G i j + bank D G j i ≤
      d*(gather D.E D.snd D.wt i*D.pay j*G.hit i j)+(1-D.pay i)*(1-D.pay j)*(1-G.hit i j) := by
  have si : gather D.E D.snd D.wt i ≤ D.pay i :=
    le_add_of_nonneg_left (gather_nn _ m.pos.nn _)
  have ns := gather_nn D.snd m.pos.nn i
  have s := mul_le_of_le_one_left ns ud
  have a := sub_nonneg.mpr (m.cap i).le
  have b := sub_nonneg.mpr (m.cap j).le
  have w := mul_nonneg a b
  unfold bank kept
  rw [G.flip j i]
  by_cases l : G.link i j
  · rw [G.on l]
    have r := mul_nonneg nd (mul_nonneg ns (m.pay_nn j))
    split_ifs <;> linarith only [r]
  rw [G.off l]
  have f := m.bound i hi j hj l
  rcases lt_trichotomy (D.pay i) (1/2) with u|u|u
  · have t : 1/2 < D.pay j := by linarith only [u,f]
    rw [ite_eq_right t.not_ge,ite_eq_right t.le.not_gt,ite_eq_left u]
    exact le_of_eq (by ring)
  · have t : 1/2 ≤ D.pay j := by linarith only [u,f]
    rw [ite_eq_right t.not_gt,ite_eq_right u.not_lt]
    split
    next h =>
      rw [u] at si
      rw [le_antisymm h t,u]
      linarith only [si,s]
    linarith only [w]
  rw [m.zero_snd u,ite_eq_right u.le.not_gt]
  split_ifs <;> linarith only [w]


lemma reserve_total {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) :
    d*(D.total*(D.total+(mid D Y).card/4)) +
        2*(∑ i ∈ Y,(1-D.pay i)*ash D G Y i) ≤
      d*D.returned G Y + gone G Y (fun i => 1-D.pay i) := by
  have b : (∑ i ∈ Y,(1-D.pay i)*ash D G Y i)=∑ i ∈ Y, ∑ j ∈ Y, bank D G i j := by
    simp only [ash,low,bank,mul_sum,sum_filter,mul_ite,mul_zero,mul_assoc]
  have k : D.total*(D.total+(mid D Y).card/4) =
      ∑ i ∈ Y,∑ j ∈ Y,gather D.E D.snd D.wt i * kept D j := by
    simp only [← mul_sum,← sum_mul,gather_total m.right,m.kept_sum,Arcs.total]
  rw [b,k,two_mul,← add_assoc, sum_comm (f:=fun i j => bank D G i j) (s:=Y) (t:=Y)]
  conv_lhs =>
    lhs; rhs; rw [sum_comm]
  rw [returned,rect,gone_rows]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => m.reserve nd ud hi hj

lemma ash_nn (i : V) : 0 ≤ ash D G Y i :=
  sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (m.cap j).le) (sub_nonneg.mpr (G.ub _ _))

lemma ash_bound (i : V) :
    ((Pool.holes G (low D Y) i).card:ℝ) ≤ ash D G Y i + ∑ j ∈ high D Y,D.pay j := by
  rw [← m.pay_low,ash,← sum_add_distrib,← mul_one (((Pool.holes G (low D Y) i).card:ℝ)),
    ← nsmul_eq_mul,← sum_const,Pool.holes,sum_filter]
  refine sum_le_sum fun j hj => ?_
  by_cases t : G.link i j
  · simpa [t,G.on t] using m.pay_nn j
  simp only [ite_eq_left t,G.off t]
  linarith

lemma ash_zero (hi : i ∈ Y) (p : D.pay i ≤ 1/2) : ash D G Y i=0 := by
  exact sum_eq_zero fun j hj => by rw [G.on (G.sym (m.linked hj hi p))]; ring


lemma allocation (nw : Nonneg Y w) {R L : ℝ}
    (pair : ∀ e ∈ D.E, (if D.pay (D.fst e) = 1/2 then R else L) ≤ D.cost w e) :
    (mid D Y).card/4*R+((high D Y).card-∑ i ∈ high D Y,D.pay i)*L ≤
    ∑ i ∈ Y,(1-D.pay i)*w i := by
  let r i := (1-D.pay i)/D.pay i
  let f i := if D.pay i=1/2 then R/2 else if 1/2 < D.pay i then r i * L else 0
  have eq : (∑ i ∈ Y,D.pay i * f i) =
      (mid D Y).card/4*R+((high D Y).card-∑ i ∈ high D Y,D.pay i)*L := by
    rw [split_sum D Y]
    have l : (∑ i ∈ low D Y,D.pay i * f i) = 0 := sum_eq_zero fun i hi => by
      have g := (mem_filter.mp hi).2
      simp only [f,g.ne,g.not_gt,ite_false,mul_zero]
    have b : (∑ i ∈ mid D Y,D.pay i * f i) = (mid D Y).card/4*R := by
      rw [sum_congr rfl (g:=fun _ => R/4) (fun i hi => by
        have e : D.pay i=1/2 := (mem_filter.mp hi).2
        rw [show f i=R/2 from ite_eq_left e,e]
        ring),sum_const,nsmul_eq_mul]
      ring
    rw [l,b,zero_add]
    congr 1
    rw [sum_congr rfl (g:=fun i => (1-D.pay i)*L) (fun i hi => ?_)]
    · rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    have p : 1/2 < D.pay i := (mem_filter.mp hi).2
    rw [show f i=r i*L by simp only [f,p,p.ne',ite_false,ite_true],← mul_assoc]
    unfold r
    rw [mul_div_cancel₀ _ (by linarith : D.pay i ≠ 0)]
  let g i := r i*w i
  have k : (∑ i ∈ Y,D.pay i*g i) ≤ ∑ i ∈ Y,(1-D.pay i)*w i := by
    refine sum_le_sum fun i hi => ?_
    rcases eq_or_ne (D.pay i) 0 with p|p
    · simpa [p] using nw i hi
    unfold g r
    rw [← mul_assoc,mul_div_cancel₀ _ p]
  apply le_trans _ k
  rw [← eq,pay,m.integrate,m.integrate]
  refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (m.pos.nn e he)
  have u := pair _ he
  have t := m.exact _ he
  have p := m.fst_pos he
  have q := m.snd_pos he
  have a : 0 ≤ r (D.fst e) := div_nonneg (sub_nonneg.mpr (m.cap _).le) p.le
  rcases eq_or_lt_of_le (m.up he) with h|h
  · have v : D.pay (D.snd e)=1/2 := by linarith only [t,h]
    simp only [cost,f,g,r,v,← h,ite_true] at *
    linarith only [u]
  have v : D.pay (D.snd e)<1/2 := by linarith only [t,h]
  have w₁ : r (D.fst e) ≤ 1 := (div_le_one p).mpr (by linarith)
  have w₂ : 1 ≤ r (D.snd e) := (one_le_div q).mpr (by linarith)
  rw [ite_eq_right h.ne'] at u
  unfold cost at u
  simp only [cost,f,h,h.ne',v.ne,v.not_gt,ite_true,ite_false,add_zero,g]
  linarith only [mul_le_mul_of_nonneg_left u a,
    mul_le_mul_of_nonneg_right (w₁.trans w₂) (nw _ (m.right _ he))]

lemma hall {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) (nw : Nonneg Y w) {R : ℝ}
    (pair : ∀ e ∈ D.E, R ≤ D.cost w e + ((Pool.holes G (low D Y) (D.fst e)).card:ℝ)) :
    let k := (mid D Y).card
    let h := (high D Y).card
    let Q := ∑ i ∈ high D Y,D.pay i
    d*(D.total*(D.total+k/4)) + 2*(k/4*max 0 R+(h-Q)*max 0 (R-Q)) ≤
    d*D.returned G Y + gone G Y (fun i => 1-D.pay i) + 2*(∑ i ∈ Y,(1-D.pay i)*w i) := by
  intro k h Q
  let v i := w i + ash D G Y i
  have nv : Nonneg Y v := fun i hi => add_nonneg (nw i hi) (m.ash_nn i)
  have h₁ : (k:ℝ)/4*max 0 R+((h:ℝ)-Q)*max 0 (R-Q) ≤
      ∑ i ∈ Y,(1-D.pay i)*v i := by
    refine m.allocation nv (R:=max 0 R) (L:=max 0 (R-Q)) fun e he => ?_
    have nn : 0 ≤ D.cost v e := add_nonneg (nv _ (m.left _ he)) (nv _ (m.right _ he))
    have t := pair e he
    have r : D.cost w e + ash D G Y (D.fst e) ≤ D.cost v e := by
      unfold cost v
      linarith only [m.ash_nn (D.snd e)]
    split
    next p =>
      have eq : Pool.holes G (low D Y) (D.fst e)=∅ := eq_empty_iff_forall_notMem.mpr
        (fun j hj => (mem_filter.mp hj).2 (G.sym (m.linked (mem_filter.mp hj).1
          (m.left _ he) p.le)))
      rw [eq,card_empty,Nat.cast_zero,add_zero] at t
      exact max_le nn (by linarith only [t,r,m.ash_nn (D.fst e)])
    exact max_le nn (by unfold Q; linarith only [t,r,m.ash_bound (D.fst e)])
  simp only [v,mul_add,sum_add_distrib] at h₁
  dsimp only [k,h,Q] at *
  linarith only [h₁,m.reserve_total nd ud]

end Balanced

open Local617
variable {N : SimpleGraph V} {i j : V} {Z : ℕ}

def excess (N : SimpleGraph V) (X : Finset V) (r Z : ℕ) (i : V) :=
  ((deg N X i:ℝ)+1) - ((r:ℝ)+Z)

lemma excess_nn (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    Nonneg X (excess N X r Z) := by
  intro i hi
  exact sub_nonneg.mpr (by exact_mod_cast mi i hi)

lemma pair (M : Core N r X a) (s : C ⊆ X) (hi : i ∈ X) (hj : j ∈ X)
    (ni : i ∉ C) (miss : ¬(fromGraph N).link i j)
    (full : ∀ t ∈ C,(fromGraph N).link j t) :
    (C.card:ℝ)+1-2*Z ≤ excess N X r Z i + excess N X r Z j +
      ((Pool.holes (fromGraph N) C i).card:ℝ) := by
  let A := Packet617.row (fromGraph N) C i
  have sub : A ⊆ X := (row_sub _ _ _).trans s
  have u : A.card+(Pool.holes (fromGraph N) C i).card=C.card := card_filter_add_card_filter_not ..
  have e : i ≠ j := fun t => miss (Or.inl t)
  have pi : i ∉ A := fun h => ni (row_sub _ _ _ h)
  have pj : j ∉ A := fun h => miss (mem_filter.mp h).2
  have r₀ : N.IsIndepSet (↑({i,j} : Finset V) : Set V) :=
    indep_insert (fun _ h _ k ne => by simp at h k; exact (ne (by rw [h,k])).elim)
      fun y h => by simp at h; subst y; exact fun t => miss (Or.inr t)
  have v := Garden.cover M sub (I:={i,j})
    (insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hi,pi⟩,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hj,pj⟩)⟩)
    r₀ (by simp)
  simp only [card_insert_of_notMem (show i ∉ ({j} : Finset V) by simp [e]),
    card_singleton,sum_insert (show i ∉ ({j} : Finset V) by simp [e]),sum_singleton] at v
  have d (x : V) (nx : x ∉ A) (px : ∀ t ∈ A,(fromGraph N).link x t) :
      deg N (X\A) x + A.card = deg N X x := by
    have l : A.filter (N.Adj x)=A := filter_eq_self.mpr fun y hy =>
      (px y hy).resolve_left (fun a => nx (a.symm ▸ hy))
    have h : deg N A x=A.card := congrArg Finset.card l
    have g := deg_split N sub x
    omega
  have p := d i pi (fun y hy => (mem_filter.mp hy).2)
  have q := d j pj (fun y hy => full y (row_sub _ _ _ hy))
  unfold excess
  rify at u v p q
  linarith only [u,v,p,q]


def windfall (d : ℝ) (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) :=
  d*D.returned G Y + gone G Y (fun i => 1-D.pay i) + 2*(∑ i ∈ Y,(1-D.pay i)*w i)

def expected (d : ℝ) (r Z k h : ℕ) (q : ℝ) :=
  let R := (r:ℝ)+1-Z-k-h
  d*(q*(q+k/4))+2*((k:ℝ)/4*max 0 R+(h-(q-k/4))*max 0 (R-(q-k/4)))

theorem Balanced.earns {d : ℝ} (nd : 0 ≤ d) (ud : d ≤ 1) (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    expected d r Z (mid D Y).card (high D Y).card D.total ≤
    windfall d D (fromGraph N) Y (excess N X r Z) := by
  have e : ((low D Y).card:ℝ)+1-2*Z = (r:ℝ)+1-Z-(mid D Y).card-(high D Y).card := by
    have w := partition_card D Y
    rw [ny] at w
    rify at w
    linarith only [w]
  have p (i : W) (hi : i ∈ D.E) : ((low D Y).card:ℝ)+1-2*Z ≤
      D.cost (excess N X r Z) i + ((Pool.holes (fromGraph N) (low D Y) (D.fst i)).card:ℝ) :=
    pair M ((filter_subset _ _).trans s) (s (m.left _ hi)) (s (m.right _ hi))
      (fun h => (m.up hi).not_gt (mem_filter.mp h).2) (m.gap _ hi)
      (fun _ h => (fromGraph N).sym (m.linked h (m.right _ hi) (m.down hi)))
  have g := m.hall nd ud ((excess_nn mi).mono s) p
  have u : (∑ i ∈ high D Y,D.pay i) = D.total - (mid D Y).card/4 := by
    linarith only [m.total]
  dsimp only at g
  rw [e,u] at g
  exact g

lemma excess_eq (rate : (r:ℝ)*δ=1) (hi : i ∈ X) :
    surplus (fromGraph N) X (fun _ => δ) (Z*δ) i = δ*excess N X r Z i := by
  rw [surplus,← row_sum,fromGraph_row N hi,sum_const,nsmul_eq_mul,block_card,excess]
  push_cast
  linarith only [rate]


def Prize (G : Web V) (Y : Finset V) (w : V → ℝ) (δ q b : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), D.Valid G Y (fun _ => δ) δ ∧ D.total=δ*q ∧
    δ^2*b ≤ D.returned G Y + gone G Y ((fun _ => δ)-D.pay) +
      2*D.margin Y (fun _ => δ) (fun i => δ*w i)

lemma Prize.weaken {u p b : ℝ} (g : Prize G Y w δ u p) (v : b ≤ p) :
    Prize G Y w δ u b := by
  obtain ⟨W,i,D,h,e,a⟩ := g
  exact ⟨W,i,D,h,e,(mul_le_mul_of_nonneg_left v (sq_nonneg δ)).trans a⟩

lemma scaled_return (D : Arcs V W) (G : Web V) (Y : Finset V) (d : ℝ) :
    (D.scale d).returned G Y=d^2*D.returned G Y := by
  have r (i : V) : gather (D.scale d).E (D.scale d).snd (D.scale d).wt i=
      d*gather D.E D.snd D.wt i := by
    change gather D.E D.snd (fun e => d*D.wt e) i = _
    simp [gather,mul_sum,mul_ite]
  simp only [returned,rect,mul_sum,scale_pay,r]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma scaled_gone (G : Web V) (Y : Finset V) (v : V → ℝ) (d : ℝ) :
    gone G Y (fun i => d*v i)=d^2*gone G Y v := by
  simp only [gone_rows,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma scaled_total {s : ℝ} (v : D.Ready G Y) (nw : Nonneg Y w)
    (cap : ∀ i ∈ Y,D.pay i ≤ 1) (pd : 0 < δ) (us : s ≤ 1) :
    let E := (D.scale δ).scale s
    δ^2*windfall (s^2) D G Y w ≤ E.returned G Y + gone G Y ((fun _ => δ)-E.pay) +
      2*E.margin Y (fun _ => δ) (fun i => δ*w i) := by
  intro E
  have g (i) : δ*(1-D.pay i) ≤ δ-E.pay i := by
    rw [show E.pay i=s*(δ*D.pay i) by rw [show E=(D.scale δ).scale s from rfl,scale_pay,scale_pay]]
    linarith only [mul_le_of_le_one_left (mul_nonneg pd.le (v.pay_nn i)) us]
  have h : δ^2*gone G Y (fun i => 1-D.pay i) ≤ gone G Y ((fun _ => δ)-E.pay) := by
    rw [← scaled_gone]
    exact gone_mono G (fun i hi => mul_nonneg pd.le (sub_nonneg.mpr (cap i hi))) fun i _ => g i
  have t : δ^2*(∑ i ∈ Y,(1-D.pay i)*w i) ≤ E.margin Y (fun _ => δ) (fun i => δ*w i) := by
    rw [margin,mul_sum]
    exact sum_le_sum fun i hi => by
      linarith only [mul_le_mul_of_nonneg_right (g i) (mul_nonneg pd.le (nw _ hi))]
  have e : E.returned G Y=s^2*(δ^2*D.returned G Y) := by
    dsimp only [E]
    rw [scaled_return,scaled_return]
  unfold windfall
  linarith only [e,h,t]

def floorBonus (r Z k h : ℕ) (p u : ℝ) :=
  let R := (r:ℝ)+1-Z-k-h
  p^2*(1+k/(4*u))+2*((k:ℝ)/4*max 0 R+max 0 (h-(u-k/4))*max 0 (R-(u-k/4)))

theorem Balanced.prize [Fintype W] (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) {p : ℝ} (pp : 0 < p) (lp : p ≤ D.total) :
    let k := (mid D Y).card
    let h := (high D Y).card
    ∀ b : ℝ, (b ≤ p^2 ∨ ∃ u, D.total ≤ u ∧ b ≤ floorBonus r Z k h p u) →
      Prize (fromGraph N) Y (excess N X r Z) δ p b := by
  intro k h b ok
  have pw := pp.trans_le lp
  let d := p/D.total
  have nd : 0 < d := div_pos pp pw
  have cd : d ≤ 1 := (div_le_one pw).mpr lp
  have eq : d*D.total=p := div_mul_cancel₀ _ pw.ne'
  have g := scaled m.toReady (fun i hi => (m.exact i hi).le) pd ud
  have b₀ := m.earns (sq_nonneg d) (by nlinarith : d^2 ≤ 1) M s ny mi
  refine ⟨W,inferInstance,_,g.scale_of ud nd cd,?_,?_⟩
  · rw [scale_total,scale_total,mul_left_comm,eq]
  refine le_trans ?_ (scaled_total m.toReady ((excess_nn mi).mono s)
    (fun _ _ => (m.cap _).le) pd cd)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ b₀) (sq_nonneg δ)
  have hq : D.total-(k:ℝ)/4 ≤ h := by
    rw [m.total]
    have l : (∑ i ∈ high D Y,D.pay i) ≤ (h:ℝ) := by
      apply le_trans (sum_le_sum fun i _ => (m.cap i).le)
      simp [h]
    exact (show (k:ℝ)/4+_-(k:ℝ)/4 ≤ h by linarith only [l])
  let R := (r:ℝ)+1-Z-k-h
  change b ≤ d^2*(D.total*(D.total+k/4))+
    2*((k:ℝ)/4*max 0 R+((h:ℝ)-(D.total-k/4))*max 0 (R-(D.total-k/4)))
  rcases ok with l|⟨u,v,t⟩
  · have a := mul_nonneg (sub_nonneg.mpr hq) (le_max_left (0:ℝ) (R-(D.total-k/4)))
    have w : 0 ≤ (k:ℝ)/4*max 0 R := by positivity
    have y : d^2*D.total^2=p^2 := by rw [← mul_pow,eq]
    linarith only [l,y,w,a,show 0 ≤ d^2*D.total*k by positivity]
  apply t.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul (max_le (sub_nonneg.mpr hq) (by linarith only [v])) (max_le_max le_rfl
      (by linarith only [v])) (le_max_left _ _) (sub_nonneg.mpr hq))) (by norm_num))
  have pu := pw.trans_le v
  rw [← eq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) k)]
end Quartz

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

namespace Jewel
open Arcs Pool Quartz

variable {B s u p L N M : ℝ} {i : V}

def core (D : Arcs V W) : Arcs V W :=
  {D with E:=D.E.filter (fun e => D.pay (D.fst e)=1/2)}

lemma core_within (v : Balanced D G Y) :
    Within (core D) (mid D Y) := by
  intro e he
  obtain ⟨h,g⟩ := mem_filter.mp he
  exact ⟨mem_filter.mpr ⟨v.left _ h,g⟩,
    mem_filter.mpr ⟨v.right _ h,by change D.pay (D.snd e)=1/2; linarith only [g,v.exact _ h]⟩⟩

lemma core_ready (v : Balanced D G Y) : (core D).Ready G Y :=
  ⟨fun _ he => v.pos _ (mem_filter.mp he).1,fun _ he => v.left _ (mem_filter.mp he).1,
    fun _ he => v.right _ (mem_filter.mp he).1,fun _ he => v.gap _ (mem_filter.mp he).1⟩

lemma core_pay (v : Balanced D G Y) (hi : D.pay i=1/2) : (core D).pay i=1/2 := by
  refine Eq.trans (b:=D.pay i) ?_ hi
  rw [pay,pay,both,both,Pi.add_apply,Pi.add_apply]
  simp only [gather,core,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun e he => ?_
  split
  · rfl
  next h =>
    have a : D.fst e ≠ i := fun q => h (by rw [q,hi])
    have b : D.snd e ≠ i := fun q => h (by
      have g := v.exact _ he
      rw [q,hi] at g
      linarith only [g])
    simp [a,b]

lemma core_total (v : Balanced D G Y) : (core D).total = (mid D Y).card/4 := by
  have n := core_within v
  have r : (core D).Ready G (mid D Y) := ⟨(core_ready v).pos,fun _ h => (n _ h).1,
    fun _ h => (n _ h).2,(core_ready v).gap⟩
  have g := r.paid
  rw [sum_congr (s₁:=mid D Y) (f:=(core D).pay) rfl (g:=fun _ => (1:ℝ)/2) (fun i hi => core_pay v (mem_filter.mp hi).2),
    sum_const,nsmul_eq_mul] at g
  linarith only [g]

lemma core_valid (v : Balanced D G Y) (pd : 0 < δ) (ud : δ ≤ 1) :
    ((core D).scale δ).Valid G Y (fun _ => δ) δ := by
  apply scaled (core_ready v) _ pd ud
  intro e he
  obtain ⟨a,b⟩ := core_within v _ he
  rw [core_pay v (mem_filter.mp a).2,core_pay v (mem_filter.mp b).2]
  norm_num

def chord (B h L N M : ℝ) :=
  let c := 1-h/B
  h*(M+c*L*N)/((h+c*L)*(h+c*N))

lemma strand {h c f : ℝ} (ph : 0 < h) (nc : 0 ≤ c) (l : 0 ≤ L) (fl : L ≤ f) (fn : f ≤ N) :
    (h*f+c*L*N)/((h+c*L)*(h+c*N)) ≤ f/(h+c*f) := by
  have nf := l.trans fl
  have nn := nf.trans fn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ph.le nc)
    (mul_nonneg (sub_nonneg.mpr fl) (sub_nonneg.mpr fn))]


lemma fee (v : Batch G Y F C δ B) (L0 : 0 ≤ L) (NN : L ≤ N)
    (hl : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ)) (hu : ∀ i ∈ F,((Pool.holes G C i).card:ℝ) ≤ N)
    (m : M ≤ ∑ i ∈ F,((Pool.holes G C i).card:ℝ)) :
    δ*chord B F.card L N M ≤ (outer G F C δ B).total := by
  let h := (F.card:ℝ)
  let c := 1-h/B
  let d := (h+c*L)*(h+c*N)
  have ph : 0 < h := v.nz
  have pc : 0 ≤ c := sub_nonneg.mpr v.reduce
  have nn := L0.trans NN
  have pd : 0 < d := by unfold d; positivity
  let f i := ((Pool.holes G C i).card:ℝ)
  have l : chord B F.card L N M ≤ ∑ i ∈ F,(h*f i+c*L*N)/d := by
    rw [← sum_div,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    refine div_le_div_of_nonneg_right ?_ pd.le
    change h*(M+c*L*N) ≤ h*(∑ i ∈ F,f i)+(F.card:ℝ)*(c*L*N)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left m ph.le) le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left l v.pd.le)
  rw [mul_sum,total,outer]
  dsimp only
  rw [edges_sum]
  refine sum_le_sum fun i hi => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (strand ph pc L0 (hl i hi) (hu i hi)) v.pd.le)
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  unfold unitCost
  dsimp only [h,c]
  exact le_of_eq (by ring)

lemma packed [Fintype W] [Fintype V] (m : Balanced D G Y)
    (v : Batch G Y (high D Y) (low D Y) δ B) (ud : δ ≤ 1)
    (nw : Nonneg Y w) (pp : 0 < p)
    (enough : δ*p ≤ δ*((mid D Y).card/4)+(outer G (high D Y) (low D Y) δ B).total) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)) := by
  let C := low D Y
  let T := (core D).scale δ
  let A := outer G (high D Y) C δ B
  have t := core_valid m v.pd ud
  have a := v.valid
  have eq : T.total=δ*((mid D Y).card/4) := by unfold T; rw [scale_total,core_total m]
  have l : δ*p ≤ T.total+A.total := by rw [eq]; exact enough
  have pd := v.pd
  have pos := (mul_pos pd pp).trans_le l
  let r := δ*p/(T.total+A.total)
  have pr : 0 < r := by unfold r; positivity
  have ur : r ≤ 1 := (div_le_one pos).mpr l
  have tc : (T.scale r).Valid G Y (fun _ => δ) δ := t.scale_of ud pr ur
  have ac : (A.scale r).Valid G Y (fun _ => δ) δ := a.scale_of ud pr ur
  have wt : Within (T.scale r) (mid D Y) := core_within m
  have wa : Within (A.scale r) (high D Y ∪ C) := outer_within (B:=B) (δ:=δ)
  have sep : Disjoint (mid D Y) (high D Y ∪ C) := by
    apply disjoint_left.mpr
    intro i hi u
    have k : D.pay i=1/2 := (mem_filter.mp hi).2
    rcases mem_union.mp u with h|h
    · exact (mem_filter.mp h).2.ne' k
    exact (mem_filter.mp h).2.ne k
  let R := join (T.scale r) (A.scale r)
  have h := join_valid tc ac wt wa sep
  have z : R.total=δ*p := by
    unfold R
    rw [join_total,scale_total T,scale_total A,← mul_add]
    exact div_mul_cancel₀ _ pos.ne'
  have f (e) (he : e ∈ (A.scale r).E) (i) (hi : i ∈ R.E) :
      G.link ((A.scale r).snd e) (R.snd i) := by
    have j : (A.scale r).snd e ∈ C := (edges_mem he).2.1
    cases i with
    | inl i =>
      have q : R.snd (Sum.inl i) ∈ mid D Y :=
        (wt i (by simpa only [R,join,inl_mem_disjSum] using hi)).2
      exact m.linked j (mem_filter.mp q).1 (mem_filter.mp q).2.le
    | inr i =>
      have q : R.snd (Sum.inr i) ∈ C :=
        (edges_mem (G:=G) (F:=high D Y) (e:=i) (by simpa only [R,join,inr_mem_disjSum,A,scale,outer] using hi)).2.1
      exact m.full _ j _ q
  have ret : (A.scale r).total*R.total ≤ R.returned G Y := bonus tc.toReady ac.toReady f
  have tr : δ*(p-(mid D Y).card/4) ≤ (A.scale r).total := by
    have x := z
    unfold R at x
    rw [join_total,scale_total] at x
    linarith only [x,mul_le_of_le_one_left t.total_nn ur,eq]
  have gn : 0 ≤ gone G Y ((fun _ => δ)-R.pay) := sub_nonneg.mpr (sq_upper _ h.residual)
  have pm : 0 ≤ R.margin Y (fun _ => δ) (fun i => δ*w i) :=
    h.margin_nn (fun i hi => mul_nonneg pd.le (nw _ hi))
  refine ⟨_,inferInstance,R,h,z,?_⟩
  rw [z] at ret
  linarith only [ret,gn,pm,mul_le_mul_of_nonneg_right tr (mul_pos pd pp).le]

lemma caseBatch [Fintype W] [Fintype V] (m : Balanced D G Y)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : 1-δ=δ*B)
    (hp : 0 < ((high D Y).card:ℝ)) (hc : ((high D Y).card:ℝ) ≤ B)
    (lc : ((low D Y).card:ℝ) ≤ B)
    (nw : Nonneg Y w) (pp : 0 < p)
    (L0 : 0 ≤ L) (NN : L ≤ N)
    (hl : ∀ i ∈ high D Y,L ≤ ((Pool.holes G (low D Y) i).card:ℝ))
    (hu : ∀ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ) ≤ N)
    (sum : M ≤ ∑ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ))
    (enough : p ≤ (mid D Y).card/4 + chord B (high D Y).card L N M) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)) := by
  have v : Batch G Y (high D Y) (low D Y) δ B :=
    ⟨m.full,filter_subset ..,filter_subset ..,disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,pd,rate,hp,hc,lc⟩
  refine packed m v ud nw pp ?_
  linarith only [mul_le_mul_of_nonneg_left enough pd.le,fee v L0 NN hl hu sum]

end Jewel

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

namespace Gem
open Arcs Quartz

variable {d v : ℝ} {n Z h H : ℕ} {i j : V}

def left (D : Arcs V W) (Y : Finset V) (d : ℝ) := Y.filter (fun i => d < D.pay i)
def past (D : Arcs V W) (Y : Finset V) (d : ℝ) := high D Y \ left D Y d
def used (D : Arcs V W) (Y : Finset V) (d : ℝ) :=
  (low D Y).filter (fun i => 1-d ≤ D.pay i)

def deep (D : Arcs V W) (Y : Finset V) (d : ℝ) :=
  Y.filter (fun i => 0 < D.pay i ∧ D.pay i < 1-d)

def loadAt (D : Arcs V W) (G : Web V) (Y : Finset V) (i : V) :=
  (Pool.holes G (low D Y) i).card

lemma left_high (D : Arcs V W) (Y : Finset V) (pd : 1/2 ≤ d) :
    left D Y d ⊆ high D Y := by
  intro _ hi
  obtain ⟨u,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨u,pd.trans_lt t⟩

lemma in_past :
    i ∈ past D Y d ↔ i ∈ high D Y ∧ D.pay i ≤ d := by
  rw [past,mem_sdiff,left,mem_filter]
  exact ⟨fun u => ⟨u.1,le_of_not_gt fun t => u.2 ⟨(mem_filter.mp u.1).1,t⟩⟩,
    fun u => ⟨u.1,fun w => u.2.not_gt w.2⟩⟩

lemma count_used (pd : 1/2 ≤ d) (ud : d < 1)
    (isolated : ∃ i ∈ Y,D.pay i=0) :
    (used D Y d).card+(deep D Y d).card+1 ≤ (low D Y).card := by
  obtain ⟨x,hx,q⟩ := isolated
  have sub : used D Y d∪deep D Y d ⊆ (low D Y).erase x := by
    intro i hi
    refine mem_erase.mpr ⟨?_,?_⟩
    · rintro rfl
      rcases mem_union.mp hi with t|t
      · linarith only [(mem_filter.mp t).2,q,ud]
      · exact (mem_filter.mp t).2.1.ne q.symm
    rcases mem_union.mp hi with t|t
    · exact (mem_filter.mp t).1
    exact mem_filter.mpr ⟨(mem_filter.mp t).1,by linarith only [(mem_filter.mp t).2.2,pd]⟩
  have k := card_le_card sub
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h g =>
    (mem_filter.mp g).2.2.not_ge (mem_filter.mp h).2)] at k
  apply le_trans (Nat.add_le_add_right k 1)
  exact (card_erase_add_one (mem_filter.mpr ⟨hx,by linarith only [q]⟩ : x ∈ low D Y)).le

lemma past_bound (m : Balanced D G Y) (hi : i ∈ Y) (di : D.pay i ≤ d) :
    loadAt D G Y i ≤ (used D Y d).card := by
  apply card_le_card
  intro j hj
  obtain ⟨u,t⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨u,by linarith only [di,m.bound i hi j (mem_filter.mp u).1 t]⟩

lemma counted (m : Balanced D G Y) (pd : 1/2 ≤ d) :
    (∑ i ∈ deep D Y d,D.pay i) = ∑ i ∈ left D Y d,D.pay i := by
  let L (i) := if 0 < D.pay i ∧ D.pay i < 1-d then (1:ℝ) else 0
  let H (i) := if d < D.pay i then (1:ℝ) else 0
  have a : (∑ i ∈ deep D Y d,D.pay i)=∑ i ∈ Y,D.both D.wt i * L i := by
    rw [deep,sum_filter]
    exact sum_congr rfl fun i _ => by unfold L; split_ifs <;> simp [pay]
  have b : (∑ i ∈ left D Y d,D.pay i)=∑ i ∈ Y,D.both D.wt i * H i := by
    rw [left,sum_filter]
    exact sum_congr rfl fun i _ => by unfold H; split_ifs <;> simp [pay]
  rw [a,b,m.integrate,m.integrate]
  refine sum_congr rfl fun e he => ?_
  have t := m.exact _ he
  have a : ¬(0 < D.pay (D.fst e) ∧ D.pay (D.fst e) < 1-d) := by
    rintro ⟨_,u⟩
    linarith only [u,pd,m.up he]
  have g : (0 < D.pay (D.snd e) ∧ D.pay (D.snd e) < 1-d) ↔ d < D.pay (D.fst e) :=
    ⟨fun h => by linarith only [t,h.2],fun h => ⟨m.snd_pos he,by linarith only [t,h]⟩⟩
  simp only [cost,L,H,a,g,ite_false,ite_eq_right ((m.down he).trans pd).not_gt,zero_add,add_zero]


lemma inside (m : Balanced D G Y) (hi : i ∈ Y) (di : d ≤ D.pay i) :
    (1-d)*(loadAt D G Y i:ℝ) ≤
    (1-d)*(used D Y d).card+(∑ j ∈ deep D Y d,D.pay j)+(deep D Y d).card*(D.pay i-d) := by
  let H := Pool.holes G (low D Y) i
  let A := H \ used D Y d
  have sub : A ⊆ deep D Y d := by
    intro j hj
    obtain ⟨u,w⟩ := mem_sdiff.mp hj
    obtain ⟨t,g⟩ := mem_filter.mp u
    have a : D.pay j < 1-d := lt_of_not_ge fun l => w (mem_filter.mpr ⟨t,l⟩)
    have b := (mem_filter.mp t).1
    exact mem_filter.mpr ⟨b,by linarith only [m.cap i,m.bound _ hi _ b g],a⟩
  have z : (1-d)*A.card ≤ (∑ j ∈ deep D Y d, (D.pay j+(D.pay i-d))) := by
    have n := (show A ⊆ deep D Y d from sub)

    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg n (fun j _ _ =>
      add_nonneg (m.pay_nn j) (sub_nonneg.mpr di)))
    have u : (1-d)*A.card=∑ _j ∈ A,(1-d) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [u]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,g⟩ := mem_filter.mp (mem_sdiff.mp hj).1
    linarith only [m.bound _ hi _ (mem_filter.mp hj).1 g]
  have c : H.card ≤ A.card + (used D Y d).card := by
    have e : H ⊆ A ∪ used D Y d := by intro j hj; by_cases t : j ∈ used D Y d; exact mem_union_right _ t; exact mem_union_left _ (mem_sdiff.mpr ⟨hj,t⟩)
    exact (card_le_card e).trans (card_union_le _ _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at z
  have ud := di.trans (m.cap i).le
  have k := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c) (sub_nonneg.mpr ud)
  rw [Nat.cast_add] at k
  change (1-d)*(H.card:ℝ) ≤ _
  linarith only [z,k]

structure State where
  j : ℕ
  c : ℕ
  a : ℕ
  b : ℕ
  L : ℕ
  S : ℕ
  P : ℕ

def State.level (o : State) : ℝ := (o.b:ℝ)/((o.a:ℝ)+o.b)

def origin (h k : ℕ) : State := ⟨h,0,1,1,2,0,25000*k⟩

def step (o : State) (x y : ℕ) : State :=
  ⟨o.j-x,o.c+y,x,y,if o.a=o.b then (y+x-1)/x else o.L,
   o.S+x*(o.c+y),o.P+100000*x*y/(x+y)⟩

structure Ledger (D : Arcs V W) (G : Web V) (Y : Finset V) (o : State) : Prop where
  pa : 0 < o.a
  ge : o.a ≤ o.b
  size : (left D Y o.level).card=o.j
  count : (used D Y o.level).card=o.c
  lower : ∀ i ∈ high D Y, o.L ≤ loadAt D G Y i
  seen : (∑ i ∈ past D Y o.level,loadAt D G Y i) ≤ o.S
  due : (o.P:ℝ) + 100000*(∑ i ∈ left D Y o.level,D.pay i) ≤ 100000*D.total

variable {o : State}

lemma start (m : Balanced D G Y) :
    Ledger D G Y (origin (high D Y).card (mid D Y).card) := by
  have a (h k) : (origin h k).level=1/2 := by norm_num [origin,State.level]
  refine ⟨Nat.one_pos,le_rfl,?_,?_,?_,?_,?_⟩
  · rw [a]; rfl
  · rw [a]
    have b : used D Y (1/2)=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨g,f⟩ := mem_filter.mp hi
      linarith only [f,(mem_filter.mp g).2]
    rw [b]; rfl
  · intro i hi
    have p : 1/2 < D.pay i := (mem_filter.mp hi).2
    have l := m.degree p
    change 2 ≤ loadAt D G Y i
    by_contra! no
    have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (show loadAt D G Y i ≤ 1 by omega)) (sub_nonneg.mpr (m.cap i).le)
    unfold loadAt at c
    rw [Nat.cast_one] at c
    linarith only [c,p,l]
  · rw [a]
    have b : past D Y (1/2)=∅ := by simp [past,high,left]
    rw [b,sum_empty]; exact Nat.zero_le _
  rw [a,m.total]
  change ((25000*(mid D Y).card:ℕ):ℝ) + 100000*(∑ i ∈ high D Y,D.pay i) ≤ _
  push_cast
  exact le_of_eq (by ring)

namespace Ledger
variable (s : Ledger D G Y o)
include s
lemma pos : (0:ℝ) < o.a := Nat.cast_pos.mpr s.pa
lemma sum_pos : 0 < (o.a:ℝ)+o.b := by have := s.pos; positivity

lemma lower_d : 1/2 ≤ o.level := by
  rw [State.level,le_div_iff₀ s.sum_pos]
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.ge]

lemma upper_d : o.level < 1 := by
  rw [State.level,div_lt_iff₀ s.sum_pos]
  linarith only [s.pos]

lemma lower_mass :
    (o.j:ℝ)*o.level ≤ ∑ i ∈ left D Y o.level,D.pay i := by
  apply le_trans _ (sum_le_sum (f:=fun _ => o.level) fun i hi => (mem_filter.mp hi).2.le)
  rw [sum_const,nsmul_eq_mul,s.size]


lemma admissible (m : Balanced D G Y) (hj : 0 < o.j) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ o.j ∧ x*o.b < y*o.a ∧
      (o.P:ℝ)+100000*o.j*((y:ℝ)/((x:ℝ)+y)) ≤ 100000*D.total ∧
      Ledger D G Y (step o x y) := by
  obtain ⟨t,ht,least⟩ := (left D Y o.level).exists_min_image D.pay
    (card_pos.mp (s.size.symm ▸ hj))
  let v := D.pay t
  have lt : o.level < v := (mem_filter.mp ht).2
  have hv := s.lower_d.trans_lt lt
  have uv : v < 1 := m.cap _
  let A := Y.filter (fun i => D.pay i=v)
  let B := Y.filter (fun i => D.pay i=1-v)
  let x := A.card
  let y := B.card
  have px : 0 < x := card_pos.mpr ⟨t,mem_filter.mpr ⟨(mem_filter.mp ht).1,rfl⟩⟩
  have p : 0 < (x:ℝ) := Nat.cast_pos.mpr px
  have n : 0 < (x:ℝ)+y := by positivity
  have g : (x:ℝ)*v=y*(1-v) := m.group v hv
  have eq : v=(y:ℝ)/((x:ℝ)+y) := (eq_div_iff n.ne').mpr (by linarith only [g])
  have lev : (step o x y).level=v := eq.symm
  have xy : x < y := by
    rw [eq,lt_div_iff₀ n] at hv
    exact_mod_cast (by linarith only [hv] : (x:ℝ)<y)
  have ax : x*o.b < y*o.a := by
    rw [State.level,eq,div_lt_div_iff₀ s.sum_pos n] at lt
    exact_mod_cast (by linarith only [lt] : (x:ℝ)*o.b < y*o.a)
  have sa : A ⊆ left D Y o.level := by
    intro i hi
    obtain ⟨u,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,h.symm ▸ lt⟩
  have lx : x ≤ o.j := (card_le_card sa).trans_eq s.size
  have pay : (o.j:ℝ)*v ≤ ∑ i ∈ left D Y o.level,D.pay i := by
    apply le_trans _ (sum_le_sum (f:=fun _ => v) least)
    rw [sum_const,nsmul_eq_mul,s.size]
  have nextLeft : left D Y v = left D Y o.level \ A := by
    ext i
    simp only [left,mem_filter,mem_sdiff,A]
    constructor
    · exact fun ⟨u,w⟩ => ⟨⟨u,lt.trans w⟩,fun z => w.ne' z.2⟩
    rintro ⟨⟨u,w⟩,z⟩
    exact ⟨u,lt_of_le_of_ne (least i (mem_filter.mpr ⟨u,w⟩)) (fun q => z ⟨u,q.symm⟩)⟩
  have ub : used D Y v=used D Y o.level∪B := by
    ext i
    constructor
    · intro hi
      obtain ⟨u,gi⟩ := mem_filter.mp hi
      rcases le_total (1-o.level) (D.pay i) with b|b
      · exact mem_union_left _ (mem_filter.mpr ⟨u,b⟩)
      by_cases r : 1-o.level = D.pay i
      · exact mem_union_left _ (mem_filter.mpr ⟨u,r.le⟩)
      have ip : D.pay i ≠ 0 := by linarith only [gi,uv]
      obtain ⟨e,he,w|w⟩ := m.incident ip
      · have a := m.up he
        rw [w] at a
        exact (a.not_gt (mem_filter.mp u).2).elim
      have z := m.exact e he
      rw [w] at z
      have l : D.fst e ∈ left D Y o.level := mem_filter.mpr
        ⟨m.left _ he,by linarith only [z,lt_of_le_of_ne b (Ne.symm r)]⟩
      have rt : v ≤ D.pay (D.fst e) := least _ l
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp u).1,
        by linarith only [z,gi,rt]⟩)
    intro hi
    rcases mem_union.mp hi with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,by linarith only [lt,(mem_filter.mp h).2]⟩
    obtain ⟨u,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,by linarith only [k,hv]⟩,k.ge⟩
  have dj : Disjoint (used D Y o.level) B := disjoint_left.mpr
    fun _ hi hj => by linarith only [lt,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  have count : (used D Y v).card = o.c+y := by rw [ub,card_union_of_disjoint dj,s.count]
  refine ⟨x,y,px,lx,ax,?_,px,xy.le,?_,?_,?_,?_,?_⟩
  · rw [← eq]
    linarith only [s.due,pay]
  · rw [lev,nextLeft,card_sdiff_of_subset sa,s.size]
    rfl
  · rw [lev]; exact count
  · intro i hi
    change (if o.a=o.b then (y+x-1)/x else o.L) ≤ _
    split
    next h =>
      have w : o.level=1/2 := by
        rw [State.level,div_eq_iff s.sum_pos.ne']
        rw [h]
        ring
      have j : v ≤ D.pay i := least _ (by rw [w]; exact hi)
      have e := m.degree (mem_filter.mp hi).2
      change D.pay i ≤ (loadAt D G Y i:ℝ)*(1-D.pay i) at e
      have c : v ≤ (loadAt D G Y i:ℝ)*(1-v) :=
        j.trans (e.trans (mul_le_mul_of_nonneg_left (by linarith only [j]) (by positivity)))
      have q : (y:ℝ) ≤ (loadAt D G Y i:ℝ)*x := by
        rw [eq] at c
        field_simp at c
        linarith only [c]
      have d : y ≤ (loadAt D G Y i)*x := by exact_mod_cast q
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul px).mpr (by rw [Nat.succ_mul]; omega))
    exact s.lower _ hi
  · have b : past D Y v=past D Y o.level∪A := by
      ext i
      rw [in_past,mem_union,in_past]
      constructor
      · rintro ⟨u,e⟩
        rcases le_or_gt (D.pay i) o.level with a|a
        · exact .inl ⟨u,a⟩
        have g : v ≤ D.pay i := least i (mem_filter.mpr ⟨(mem_filter.mp u).1,a⟩)
        exact .inr (mem_filter.mpr ⟨(mem_filter.mp u).1,e.antisymm g⟩)
      rintro (⟨u,w⟩|l)
      · exact ⟨u,w.trans lt.le⟩
      obtain ⟨u,w⟩ := mem_filter.mp l
      exact ⟨mem_filter.mpr ⟨u,w.symm ▸ hv⟩,w.le⟩
    have dj : Disjoint (past D Y o.level) A := disjoint_left.mpr fun _ hi hj =>
      (in_past.mp hi).2.not_gt ((mem_filter.mp hj).2.symm ▸ lt)
    rw [lev,b,sum_union dj]
    refine Nat.add_le_add s.seen ?_
    exact sum_le_card_nsmul _ _ _ (fun i hi =>
      (past_bound m (mem_filter.mp hi).1 (mem_filter.mp hi).2.le).trans_eq count)
  · have t : (∑ i ∈ left D Y o.level,D.pay i) =
        (∑ i ∈ left D Y v,D.pay i)+(x:ℝ)*v := by
      rw [nextLeft,← sum_sdiff (f:=D.pay) sa]
      rw [sum_congr (s₁:=A) (f:=D.pay) rfl (g:=fun _ => v) (fun _ hi => (mem_filter.mp hi).2),
        sum_const,nsmul_eq_mul]
    have q := Nat.div_mul_le_self (100000*x*y) (x+y)
    have k : ((100000*x*y/(x+y):ℕ):ℝ)*((x:ℝ)+y) ≤ 100000*x*y := by exact_mod_cast q
    have l : ((100000*x*y/(x+y):ℕ):ℝ) ≤ 100000*(x:ℝ)*v := by
      rw [eq,← mul_div_assoc,le_div_iff₀ n]
      exact k
    rw [lev]
    dsimp only [step]
    rw [Nat.cast_add]
    linarith only [t,s.due,l]


lemma fits (isolated : ∃ i ∈ Y,D.pay i=0) (nlow : (low D Y).card=n+1) :
    o.c+(deep D Y o.level).card ≤ n := by
  have u := count_used s.lower_d s.upper_d isolated
  rw [s.count,nlow] at u
  omega

lemma upper (m : Balanced D G Y) (isolated : ∃ i ∈ Y,D.pay i=0)
    (nlow : (low D Y).card=n+1) :
    ∀ i ∈ high D Y, loadAt D G Y i ≤ if o.j=0 then o.c else n := by
  intro i hi
  split
  next z =>
    have l : D.pay i ≤ o.level := by
      by_contra! a
      have g := card_pos.mpr (show (left D Y o.level).Nonempty from
        ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,a⟩⟩)
      rw [s.size,z] at g
      omega
    exact (past_bound m (mem_filter.mp hi).1 l).trans_eq s.count
  obtain ⟨j,hj,q⟩ := isolated
  have sub : Pool.holes G (low D Y) i ⊆ (low D Y).erase j := by
    intro t ht
    obtain ⟨u,k⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨?_,u⟩
    intro t
    subst t
    linarith only [m.bound _ (mem_filter.mp hi).1 _ hj k,m.cap i,q]
  have z := card_le_card sub
  have a := card_erase_add_one (mem_filter.mpr ⟨hj,by linarith only [q]⟩ : j ∈ low D Y)
  change ((low D Y).erase j).card + 1 = (low D Y).card at a
  rw [nlow] at a
  unfold loadAt
  omega

lemma budget {M : ℕ} (m : Balanced D G Y) (isolated : ∃ i ∈ Y,D.pay i=0)
    (nlow : (low D Y).card=n+1)
    (total : M ≤ ∑ i ∈ high D Y,loadAt D G Y i) :
    M ≤ o.S+n*o.j ∧
    (o.a:ℝ)*M+(n-o.c:ℕ)*(o.j:ℝ)*o.b ≤
      (o.a:ℝ)*(o.S+(o.j:ℝ)*o.c) +
        ((o.a:ℝ)+o.b)*((o.j:ℝ)+(n-o.c:ℕ))*(∑ i ∈ left D Y o.level,D.pay i) := by
  let F := left D Y o.level
  let N := n-o.c
  have co := s.fits isolated nlow
  have z : (deep D Y o.level).card ≤ N := by unfold N; omega
  have t : M ≤ o.S+∑ i ∈ F,loadAt D G Y i := by
    apply total.trans
    rw [← sum_sdiff (f:=loadAt D G Y) (left_high D Y s.lower_d)]
    exact Nat.add_le_add_right s.seen _
  constructor
  · have c : (∑ i ∈ F,loadAt D G Y i) ≤ F.card*n := by
      refine sum_le_card_nsmul _ _ _ (fun i hi => ?_)
      have a := s.upper m isolated nlow i (left_high D Y s.lower_d hi)
      split at a <;> omega
    rw [show F.card=o.j from s.size,mul_comm] at c
    omega
  let q := ∑ i ∈ F,D.pay i
  have a (i) (hi : i ∈ F) :
      (1-o.level)*(loadAt D G Y i:ℝ) ≤
      ((1-o.level)*o.c+q)+(N:ℝ)*(D.pay i-o.level) := by
    have w := inside m (mem_filter.mp hi).1 (mem_filter.mp hi).2.le
    rw [counted m s.lower_d,s.count] at w
    exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z)
      (sub_nonneg.mpr (mem_filter.mp hi).2.le)))
  have sum := sum_le_sum a
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
     sum_const,nsmul_eq_mul,show F.card=o.j from s.size] at sum
  rify at t
  have u : (1-o.level)*(M:ℝ)+(N:ℝ)*o.j*o.level ≤
      (1-o.level)*(o.S+(o.j:ℝ)*o.c)+((o.j:ℝ)+N)*q := by
    unfold q at *
    linarith only [sum,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr s.upper_d.le)]
  rw [State.level] at u
  have a₀ := s.sum_pos
  field_simp at u
  change (o.a:ℝ)*M+(N:ℝ)*o.j*o.b ≤
      (o.a:ℝ)*(o.S+(o.j:ℝ)*o.c)+((o.a:ℝ)+o.b)*((o.j:ℝ)+N)*q
  linarith only [u]

end Ledger

open Local617
variable {K : SimpleGraph V}

lemma miss_cap (m : Balanced D (fromGraph K) Y) (sub : A ⊆ high D Y) :
    let T := mid D Y ∪ A
    let C := low D Y
    Disjoint C T ∧ T.card=(mid D Y).card+A.card ∧
      mass Kᶜ (C∪T)+T.card ≤ T.card^2+2*(∑ i ∈ A, loadAt D (fromGraph K) Y i) := by
  intro T C
  have dj : Disjoint C T := by
    refine disjoint_left.mpr fun i hi ht => ?_
    have l : D.pay i < 1/2 := (mem_filter.mp hi).2
    rcases mem_union.mp ht with h|h
    · exact l.ne (mem_filter.mp h).2
    exact l.not_ge (mem_filter.mp (sub h)).2.le
  have ma : Disjoint (mid D Y) A := disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp (sub hj)).2.ne' (mem_filter.mp hi).2
  have w : cnt Kᶜ T C=∑ i ∈ A,loadAt D (fromGraph K) Y i := by
    rw [cnt,show T=mid D Y∪A from rfl,sum_union ma]
    have e (i) (hi : i ∈ mid D Y) : deg Kᶜ C i=0 := by
      rw [← Pool.card_holes,card_eq_zero,eq_empty_iff_forall_notMem]
      exact fun j hj => (mem_filter.mp hj).2
        ((fromGraph K).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 (mem_filter.mp hi).2.le))
    rw [sum_eq_zero e,zero_add]
    exact sum_congr rfl (fun i _ => (Pool.card_holes K C i).symm)
  refine ⟨dj,card_union_of_disjoint ma,?_⟩
  rw [mass_union _ dj,w,Launch.complement m.full]
  linarith only [mass_upper Kᶜ T]

def need (r Z k h : ℕ) := ((2*(r-1)*Z+(k+h)+1)-(k+h)^2)/2

lemma total (m : Balanced D (fromGraph K) Y) (P : Palette K r) (ny : Y.card=r+Z) :
    need r Z (mid D Y).card (high D Y).card ≤
      ∑ i ∈ high D Y,loadAt D (fromGraph K) Y i := by
  obtain ⟨dj,n,v⟩ := miss_cap m (Subset.rfl)
  have b := P.small_mass (low D Y∪(mid D Y∪high D Y))
  rw [card_union_of_disjoint dj,n,← add_assoc,partition_card D Y,ny] at b
  rw [n] at v
  unfold need
  have w := show 2*(r-1)*(r+Z)=2*(r-1)*r+2*(r-1)*Z by ring
  omega

lemma Ledger.few (s : Ledger D (fromGraph K) Y o) (m : Balanced D (fromGraph K) Y)
    (f : Few K Y r H) (ny : Y.card=r+Z) (z : o.j=Z) :
    let t := (mid D Y).card+(high D Y).card-Z
    2*H+t ≤ t^2+2*o.S := by
  intro t
  have sub : past D Y o.level ⊆ high D Y := sdiff_subset
  obtain ⟨dj,n,v⟩ := miss_cap m sub
  let T := mid D Y ∪ past D Y o.level
  have h := card_le_card (left_high D Y s.lower_d)
  rw [s.size,z] at h
  have g : T.card=t := by
    rw [show T=mid D Y∪past D Y o.level from rfl,n,past,card_sdiff_of_subset (left_high D Y s.lower_d),
       s.size,z]
    dsimp only [t]
    omega
  have pl : (low D Y).card + (mid D Y).card + (high D Y).card = r+Z :=
    (partition_card D Y).trans ny
  have k : (low D Y∪T).card=r := by
    rw [card_union_of_disjoint dj,g]
    unfold t
    omega
  have a := f (low D Y ∪ T) (union_subset (filter_subset ..)
    (union_subset (filter_subset ..) (sub.trans (filter_subset ..)))) k
  change mass Kᶜ (low D Y∪T) + T.card ≤ T.card^2+2*_ at v
  rw [g] at v
  have b := s.seen
  omega
end Gem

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

namespace Gem
open Quartz Arcs Wall

abbrev Gate := ℕ → ℕ → Bool

def Stop (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) (Z : ℕ) (pay : Gate) :=
  ∀ A E : ℕ, pay A E → Prize G Y w δ (unit (100000*Z+A)) (unit E) → False

def baseBonus (Z U : ℕ) := (100000*Z+U)^2/100000

def strictBonus (r Z k h U A : ℕ) :=
  let R := r+1-(Z+k+h)
  let u := 100000*Z+U
  let p := 100000*Z+A
  p^2/100000+k*p^2/(4*u) + (50000*k*R) +
    (2*(100000*h+25000*k-u)*(100000*(r+1)+25000*k-(100000*(Z+k+h)+u)))/100000

def looseBonus (Z k B : ℕ) :=
  let p := 100000*Z+B
  p*(p-25000*k)/100000

variable {Z H k h U A B M t L n l : ℕ} {o : State} {pay : Gate}

lemma div_le (m n : ℕ) : ((m/n:ℕ):ℝ)*(n:ℝ) ≤ m := by
  exact_mod_cast Nat.div_mul_le_self m n

lemma base : unit (baseBonus Z U) ≤ (unit (100000*Z+U))^2 := by
  unfold unit baseBonus
  have g := div_le ((100000*Z+U)^2) 100000
  push_cast at *
  linarith only [g]

lemma loose (v : 25000*k ≤ 100000*Z+B) :
    unit (looseBonus Z k B) ≤ unit (100000*Z+B)*(unit (100000*Z+B)-k/4) := by
  let p := 100000*Z+B
  have g := div_le (p*(p-25000*k)) 100000
  unfold unit looseBonus
  rw [Nat.cast_mul,Nat.cast_sub v] at g
  norm_num only [Nat.cast_ofNat,Nat.cast_mul] at g
  unfold p at g
  linarith only [g]

lemma remMax (m n : ℕ) :
    ((m-n:ℕ):ℝ) = max 0 ((m:ℝ)-n) := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]

lemma strict (p : 0 < 100000*Z+U) :
    unit (strictBonus r Z k h U A) ≤
      floorBonus r Z k h (unit (100000*Z+A)) (unit (100000*Z+U)) := by
  let R := (r:ℝ)+1-Z-k-h
  let x := 100000*Z+A
  let y := 100000*Z+U
  let a := 100000*h+25000*k-y
  let b := 100000*(r+1)+25000*k-(100000*(Z+k+h)+y)
  have g : 0 < (y:ℝ) := Nat.cast_pos.mpr p
  have j := div_le (x^2) 100000
  have c := div_le (k*x^2) (4*y)
  have z := div_le (2*a*b) 100000
  have a₀ : (a:ℝ)=100000*max 0 ((h:ℝ)-(unit y-k/4)) := by
    rw [show a=100000*h+25000*k-y from rfl,remMax,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000)]
    unfold unit
    push_cast
    rw [mul_zero]
    exact congrArg (max 0) (by ring)
  have b₀ : (b:ℝ)=100000*max 0 (R-(unit y-k/4)) := by
    dsimp only [b]
    rw [remMax,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000)]
    unfold unit R
    push_cast
    rw [mul_zero]
    exact congrArg (max 0) (by ring)
  have r₁ : ((r+1-(Z+k+h):ℕ):ℝ)=max 0 R := by
    rw [remMax]
    push_cast
    unfold R
    exact congrArg (max 0) (by ring)
  have u : ((k*x^2/(4*y):ℕ):ℝ) ≤ 100000*(unit x)^2*(k/(4*unit y)) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at c
    unfold unit
    norm_num only [Nat.cast_ofNat] at c
    field_simp
    linarith only [c]
  rw [Nat.cast_mul,Nat.cast_mul] at z
  rw [Nat.cast_pow] at j
  norm_num only [Nat.cast_ofNat] at j z
  rw [a₀,b₀] at z
  change unit (x^2/100000+k*x^2/(4*y)+50000*k*(r+1-(Z+k+h))+(2*a*b)/100000) ≤
    (unit x)^2*(1+k/(4*unit y))+2*((k:ℝ)/4*max 0 R+max 0 (h-(unit y-k/4))*max 0 (R-(unit y-k/4)))
  rw [unit,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul (50000*k),Nat.cast_mul 50000,r₁]
  norm_num only [Nat.cast_ofNat]
  have v : (unit x)^2 = (x:ℝ)^2/100000^2 := by unfold unit; ring
  linarith only [u,v,z,j]


def rigid (n M t : ℕ) (o : State) : Bool :=
  let s := o.a+o.b
  let N := n-o.c
  decide (s*t ≤ o.P*s+100000*o.j*o.b ∨
    (0 < o.j ∧ t*(s*(o.j+N))+100000*o.a*(o.S+o.j*o.c) ≤
      o.P*(s*(o.j+N))+100000*(o.a*M+N*o.j*o.b)))

def cover (b k h L N M t : ℕ) : Bool :=
  let d := (b*h+(b-h)*L)*(b*h+(b-h)*N)
  decide (0 < h ∧ h ≤ b ∧ L ≤ N ∧ 25000*k ≤ t ∧
    t*d ≤ 25000*k*d+100000*h*b*(b*M+(b-h)*L*N))

lemma rigid_ok (s : Ledger D G Y o) (m : Balanced D G Y)
    (isolated : ∃ i ∈ Y,D.pay i=0) (nlow : (low D Y).card=n+1)
    (total : M ≤ ∑ i ∈ high D Y,loadAt D G Y i) (ok : rigid n M t o) :
    (t:ℝ) ≤ 100000*D.total := by
  let q := ∑ i ∈ left D Y o.level,D.pay i
  let N := n-o.c
  have a : (o.j:ℝ)*o.b ≤ q*((o.a:ℝ)+o.b) := by
    have b := s.lower_mass
    rw [State.level,← mul_div_assoc,div_le_iff₀ s.sum_pos] at b
    exact b
  have b : (o.P:ℝ)+100000*q ≤ 100000*D.total := s.due
  unfold rigid at ok
  rcases of_decide_eq_true ok with l|⟨p,l⟩
  · rify at l
    apply le_of_mul_le_mul_left _ s.sum_pos
    linarith only [l,a,mul_le_mul_of_nonneg_right b s.sum_pos.le]
  change t*((o.a+o.b)*(o.j+N))+100000*o.a*(o.S+o.j*o.c) ≤
      o.P*((o.a+o.b)*(o.j+N))+100000*(o.a*M+N*o.j*o.b) at l
  rify at l
  have u : 0 < (o.j:ℝ)+N := by have := Nat.cast_pos (α:=ℝ) |>.mpr p; positivity
  have g := mul_pos s.sum_pos u
  have w := (s.budget m isolated nlow total).2
  dsimp only [q,N] at *
  apply le_of_mul_le_mul_left _ g
  linarith only [l,w,mul_le_mul_of_nonneg_right b g.le]

lemma cover_ok {b N : ℕ} (ok : cover b k h L N M t) :
    0 < h ∧ h ≤ b ∧ L ≤ N ∧ 25000*k ≤ t ∧
    unit t ≤ k/4+Jewel.chord b h L N M := by
  unfold cover at ok
  obtain ⟨p,g,v,i,w⟩ := of_decide_eq_true ok
  refine ⟨p,g,v,i,?_⟩
  have ph : 0 < (h:ℝ) := Nat.cast_pos.mpr p
  have pb := ph.trans_le (Nat.cast_le.mpr g)
  rify [g] at w
  have n : 0 ≤ (b:ℝ)-h := sub_nonneg.mpr (Nat.cast_le.mpr g)
  have z : 0 ≤ 1-(h:ℝ)/b := sub_nonneg.mpr ((div_le_one pb).mpr (Nat.cast_le.mpr g))
  unfold unit Jewel.chord
  dsimp only
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  field_simp
  linarith only [w]

def children (o : State) (t n : ℕ) (f : State → Bool) : Bool :=
  decide (0 < o.j) && (List.range (o.j+1)).all fun x =>
    decide (x=0) || (List.range (n-o.c+1)).all fun y =>
      decide (y*o.a ≤ x*o.b ∨ t*(x+y) ≤ o.P*(x+y)+100000*o.j*y) ||
        f (step o x y)

lemma children_ok {f : State → Bool} (s : Ledger D G Y o) (m : Balanced D G Y)
    (isolated : ∃ i ∈ Y,D.pay i=0) (nlow : (low D Y).card=n+1) (lt : 100000*D.total < (t:ℝ))
    (ok : children o t n f) :
    ∃ u : State, Ledger D G Y u ∧ f u := by
  rw [children,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨x,y,p,q,v,w,c⟩ := s.admissible m ok.1
  have a := ok.2 x (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have a := a.resolve_left p.ne'
  rw [List.all_eq_true] at a
  have u : o.c + y ≤ n := by
    have k := c.fits isolated nlow
    dsimp only [step] at k
    omega
  have a := a y (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  refine ⟨_,c,a.resolve_left ?_⟩
  rintro (h|h)
  · exact v.not_ge h
  rify at h
  have l := w.trans_lt lt
  have e : 0 < (x:ℝ)+y := by have := Nat.cast_pos (α:=ℝ) |>.mpr p; positivity
  field_simp at l
  linarith only [h,l]

def done (r Z H k h A B : ℕ) (o : State) : Bool :=
  let M := need r Z k h
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (100000*Z+A) o ||
    (decide (B ≠ 0) && cover (r-1) k h o.L (if o.j=0 then o.c else n) M (100000*Z+B))

def walk (r Z H k h A B : ℕ) : ℕ → State → Bool
  | 0,o => done r Z H k h A B o
  | d+1,o => done r Z H k h A B o ||
    children o (100000*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B d)

open Local617
variable {K : SimpleGraph V}

structure Arena (D : Arcs V W) (K : SimpleGraph V) (Y : Finset V) (r Z H k h : ℕ) : Prop where
  m : Balanced D (fromGraph K) Y
  isolated : ∃ i ∈ Y,D.pay i=0
  pal : Palette K r
  few : Few K Y r H
  ny : Y.card=r+Z
  mid : (Quartz.mid D Y).card=k
  high : (Quartz.high D Y).card=h
  t : Z+1 ≤ k+h

namespace Arena
variable (field : Arena D K Y r Z H k h)
include field
lemma size : (low D Y).card=r+Z-(k+h+1)+1 := by
  have e := partition_card D Y
  rw [field.mid,field.high,field.ny] at e
  obtain ⟨i,hi,l⟩ := field.isolated
  have g : 0 < (low D Y).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by linarith only [l]⟩⟩
  omega

lemma cost : need r Z k h ≤ ∑ i ∈ Quartz.high D Y,loadAt D (fromGraph K) Y i := by
  have g := total field.m field.pal field.ny
  rwa [field.mid,field.high] at g


lemma run [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1) (nw : Nonneg Y w)
    (stop : Stop (fromGraph K) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (looseBonus Z k B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph K) Y o)
    (run : walk r Z H k h A B d o) : False := by
  have complete (o : State) (s : Ledger D (fromGraph K) Y o)
      (endp : done r Z H k h A B o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with ((small|⟨v,f⟩)|reg)|⟨ne,c⟩
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have a := s.upper field.m field.isolated field.size
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)) _ (loose hk)
    rw [← field.mid]
    apply Jewel.caseBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p
      (Nat.cast_nonneg o.L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (s.lower i hi))
      (fun i hi => Nat.cast_le.mpr (a i hi)) (M:=↑(need r Z k h)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  induction d generalizing o with
  | zero => exact complete o s run
  | succ d ih =>
    rw [walk,Bool.or_eq_true] at run
    rcases run with r|r
    · exact complete o s r
    obtain ⟨a,sa,ta⟩ := children_ok s field.m field.isolated field.size lt r
    exact ih sa ta

end Arena

def process (r Z H U d k h : ℕ) (pay : Gate) (t : ℕ × ℕ) : Bool :=
  let A := t.1
  let B := t.2
  (pay A (strictBonus r Z k h U A)) &&
    (decide (B=0) || pay B (looseBonus Z k B)) &&
    walk r Z H k h A B d (origin h k)

def ballot (r Z H U d : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ))) : Bool :=
  decide (U ≤ 100000) && pay U (baseBonus Z U) &&
    (List.range (4*Z+4)).all fun k =>
      decide (k=1) || (List.range (2*Z+2)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+4 ≤ k+2*h) ||
          process r Z H U d k h pay ((data.getD k []).getD h (U,0))

def Trial (r Z H : ℕ) (pay : Gate) :=
  ∃ U d data, ballot r Z H U d pay data

lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph K) Y)
    (M : Core K r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg K X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few K Y r H) (nz : 0 < Z)
    (stop : Stop (fromGraph K) Y (excess K X r Z) δ Z pay)
    (ok : Trial r Z H pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop U _ base_ok (m.prize M s ny mi pd ud (by unfold unit; positivity) l _
      (Or.inl base))
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+4 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 100000 := by exact_mod_cast uu
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+4 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,kh.not_ge⟩)
  let A := ((data.getD k []).getD h (U,0)).1
  let B := ((data.getD k []).getD h (U,0)).2
  change pay A (strictBonus r Z k h U A) &&
    (decide (B=0) || pay B (looseBonus Z k B)) &&
    walk r Z H k h A B d (origin h k) = true at g
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  have l : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ) := by
    by_contra! l
    have v : unit (100000*Z+A) ≤ D.total := by unfold unit; linarith only [l]
    exact stop A _ g.1.1 (m.prize M s ny mi pd ud (by unfold unit; positivity) v _
      (Or.inr ⟨_,lim.le,strict (by omega)⟩))
  have field : Arena D K Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  exact field.run pd ud rate ((excess_nn mi).mono s) stop nz (fun z => g.1.2.resolve_left z)
    l d (start m) g.2
end Gem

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

namespace Almond
open Gem Quartz

def rate (r Z : ℕ) : Gate := fun A E => Torch.price r Z A 0x61a80 E

lemma test46z1 : Trial 46 1 3 (rate 46 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10488,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x1041c,0)],
    [(0x14438,0),(0x11362,0),(0xf262,0)],
    [(0x14438,0),(0x10425,0)],
    [(0x14438,0),(0xf2e5,0)]],?_⟩
  decide +kernel

lemma test46z2 : Trial 46 2 4 (rate 46 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x102a7,0),(0xe1d3,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x1018b,0),(0xe13a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf0d0,0),(0xd1fc,0)],
    [(0x14438,0),(0x14438,0),(0x100e5,0),(0xe113,0)],
    [(0x14438,0),(0x14438,0),(0xf0a5,0),(0xd24c,0)],
    [(0x14438,0),(0x14438,0),(0xe160,0)],
    [(0x14438,0),(0x14438,0),(0xd30e,0)]],?_⟩
  decide +kernel

lemma test46z3 : Trial 46 3 7 (rate 46 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10294,0),(0xe45d,0),(0xc88a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100c6,0),(0xe314,0),(0xc7c1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf106,0),(0xd4c7,0),(0xbad6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe240,0),(0xc769,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf02d,0),(0xd46c,0),(0xbaf4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe1e0,0),(0xc784,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd483,0),(0xbb81,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc80f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbc7f,0)],
    [(0x14438,0),(0x14438,0),(0xc90b,0)],
    [(0x14438,0),(0x14438,0),(0xbdec,0)]],?_⟩
  decide +kernel

lemma test46z4 : Trial 46 4 12 (rate 46 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10455,0),(0xe8b6,0),(0xcf67,0),(0xb84e,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101d2,0),(0xe6bc,0),(0xcdef,0),(0xb753,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf30a,0),(0xd95d,0),(0xc1ea,0),(0xac9a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe537,0),(0xccea,0),(0xb6c9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd853,0),(0xc15d,0),(0xac84,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe428,0),(0xcc58,0),(0xb6af,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd7bd,0),(0xc140,0),(0xacdd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcc38,0),(0xb706,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc195,0),(0xada5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcc8b,0),(0xb7cd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc25a,0),(0xaedc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb903,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb082,0)],
    [(0x14438,0),(0x14438,0),(0xbaaa,0)],
    [(0x14438,0),(0x14438,0),(0xb297,0)],
    [],
    [(0x14438,0),(0xb51b,0)]],?_⟩
  decide +kernel

lemma test46z5 : Trial 46 5 16 (rate 46 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x107ef,0),(0xeee8,0),(0xd81e,0),(0xc379,0),(0xb0e6,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x104b4,0x12991),(0xec38,0),(0xd5f3,0),(0xc1ce,0),(0xafb5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf6e1,0),(0xdfc6,0),(0xcad4,0),(0xb7f5,0),(0xa717,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xea00,0),(0xd43d,0),(0xc095,0),(0xaef6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xde0b,0),(0xc997,0),(0xb733,0),(0xa6cb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd2fb,0),(0xbfcf,0),(0xaea7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdcc4,0),(0xc8cd,0),(0xb6e1,0),(0xa6ee,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd22e,0),(0xbf7b,0),(0xaec8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdbf2,0),(0xc876,0),(0xb700,0),(0xa780,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd1d3,0),(0xbf98,0),(0xaf59,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc890,0),(0xb78f,0),(0xa881,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc025,0),(0xb059,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb88f,0),(0xa9f0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc124,0),(0xb1c8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb9fe,0),(0xabcf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb3a7,0)],
    [(0x14438,0),(0x14438,0),(0xbbdd,0),(0xae1c,0)],
    [(0x14438,0),(0x14438,0),(0xb5f5,0)],
    [(0x14438,0),(0x14438,0),(0xb0d8,0)],
    [(0x14438,0),(0xb8b3,0)],
    [(0x14438,0),(0xb404,0)],
    [(0xb635,0)],
    [(0xb64e,0)]],?_⟩
  decide +kernel

lemma test47z1 : Trial 47 1 3 (rate 47 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x103ec,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10385,0)],
    [(0x14438,0),(0x11278,0),(0xf22a,0)],
    [(0x14438,0),(0x1038e,0)],
    [(0x14438,0),(0xf2a6,0)]],?_⟩
  decide +kernel

lemma test47z2 : Trial 47 2 4 (rate 47 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101f9,0),(0xe1c6,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x100ea,0),(0xe133,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf083,0),(0xd238,0)],
    [(0x14438,0),(0x14438,0),(0x1004c,0),(0xe10e,0)],
    [(0x14438,0),(0x14438,0),(0xf05a,0),(0xd284,0)],
    [(0x14438,0),(0x14438,0),(0xe157,0)],
    [(0x14438,0),(0x14438,0),(0xd33d,0)]],?_⟩
  decide +kernel

lemma test47z3 : Trial 47 3 7 (rate 47 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101c0,0),(0xe40b,0),(0xc8a1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10007,0),(0xe2d2,0),(0xc7e1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf090,0),(0xd4be,0),(0xbb20,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe207,0),(0xc78d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xefc1,0),(0xd466,0),(0xbb3b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe1ac,0),(0xc7a6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd47c,0),(0xbbc3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc82b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbcb5,0)],
    [(0x14438,0),(0x14438,0),(0xc91c,0)],
    [(0x14438,0),(0x14438,0),(0xbe12,0)]],?_⟩
  decide +kernel

lemma test47z4 : Trial 47 4 12 (rate 47 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10344,0),(0xe80b,0),(0xcf09,0),(0xb825,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100df,0),(0xe628,0),(0xcda2,0),(0xb735,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf255,0),(0xd8f8,0),(0xc1bd,0),(0xac8f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe4b6,0),(0xcca9,0),(0xb6b1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd7fb,0),(0xc136,0),(0xac79,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe3b3,0),(0xcc1e,0),(0xb699,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd76b,0),(0xc11b,0),(0xacce,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcc00,0),(0xb6ec,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc16c,0),(0xad8d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcc4e,0),(0xb7aa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc228,0),(0xaeb6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8d2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb049,0)],
    [(0x14438,0),(0x14438,0),(0xba66,0)],
    [(0x14438,0),(0x14438,0),(0xb246,0)],
    [],
    [(0x14438,0),(0xb4ad,0)]],?_⟩
  decide +kernel

lemma test47z5 : Trial 47 5 16 (rate 47 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1068b,0),(0xedcd,0),(0xd733,0),(0xc2a8,0),(0xb018,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10377,0x127a5),(0xeb3d,0),(0xd522,0),(0xc111,0),(0xaef6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf5d8,0),(0xdeef,0),(0xca19,0),(0xb741,0),(0xa654,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe91f,0x128f5),(0xd381,0),(0xbfe7,0),(0xae40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdd49,0),(0xc8eb,0),(0xb687,0),(0xa60b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd24e,0),(0xbf2a,0),(0xadf5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdc12,0),(0xc82b,0),(0xb639,0),(0xa62d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd18a,0),(0xbeda,0),(0xae15,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdb4a,0),(0xc7d7,0),(0xb657,0),(0xa6b8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd134,0),(0xbef5,0),(0xae9f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc7f1,0),(0xb6e0,0),(0xa7ad,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbf7d,0),(0xaf93,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb7d4,0),(0xa90c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc070,0),(0xb0f2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb932,0),(0xaad5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb2bb,0)],
    [(0x14438,0),(0x14438,0),(0xbafc,0),(0xad07,0)],
    [(0x14438,0),(0x14438,0),(0xb4ee,0)],
    [(0x14438,0),(0x14438,0),(0xafa3,0)],
    [(0x14438,0),(0xb78c,0)],
    [(0x14438,0),(0xb2aa,0)],
    [(0xb4e6,0)],
    [(0xb4c8,0)]],?_⟩
  decide +kernel

lemma test48z1 : Trial 48 1 3 (rate 48 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10357,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x102f5,0)],
    [(0x14438,0),(0x11199,0),(0xf1f4,0)],
    [(0x14438,0),(0x102fe,0)],
    [(0x14438,0),(0xf26b,0)]],?_⟩
  decide +kernel

lemma test48z2 : Trial 48 2 4 (rate 48 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10155,0),(0xe1bb,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10052,0),(0xe12f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xf03b,0),(0xd274,0)],
    [(0x14438,0),(0x14438,0),(0xffbc,0),(0xe10c,0)],
    [(0x14438,0),(0x14438,0),(0xf014,0),(0xd2bd,0)],
    [(0x14438,0),(0x14438,0),(0xe152,0)],
    [(0x14438,0),(0x14438,0),(0xd36e,0)]],?_⟩
  decide +kernel

lemma test48z3 : Trial 48 3 7 (rate 48 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100f9,0),(0xe3c3,0),(0xc8bf,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff54,0),(0xe297,0),(0xc807,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf023,0),(0xd4ba,0),(0xbb6e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe1d6,0),(0xc7b7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef5d,0),(0xd466,0),(0xbb89,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe17e,0),(0xc7cf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd47b,0),(0xbc0a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc84e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbcf1,0)],
    [(0x14438,0),(0x14438,0),(0xc934,0)],
    [(0x14438,0),(0x14438,0),(0xbe3f,0)]],?_⟩
  decide +kernel

lemma test48z4 : Trial 48 4 12 (rate 48 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10245,0),(0xe770,0),(0xceba,0),(0xb80c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfffc,0),(0xe5a3,0),(0xcd63,0),(0xb727,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf1af,0),(0xd8a1,0),(0xc19f,0),(0xac94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe441,0),(0xcc76,0),(0xb6aa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd7af,0),(0xc11d,0),(0xac7f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe34a,0),(0xcbf1,0),(0xb692,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd726,0),(0xc103,0),(0xacd0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcbd4,0),(0xb6e2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc151,0),(0xad87,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcc1f,0),(0xb797,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc205,0),(0xaea3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8b2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb024,0)],
    [(0x14438,0),(0x14438,0),(0xba34,0)],
    [(0x14438,0),(0x14438,0),(0xb20a,0)]],?_⟩
  decide +kernel

lemma test48z5 : Trial 48 5 16 (rate 48 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1053f,0),(0xecca,0),(0xd662,0),(0xc1f4,0),(0xaf6c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10250,0x125d6),(0xea58,0),(0xd469,0),(0xc06f,0),(0xae58,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf4e3,0),(0xde2f,0),(0xc977,0),(0xb6a9,0),(0xa5b3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe853,0),(0xd2db,0),(0xbf53,0),(0xadaa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdc9c,0),(0xc857,0),(0xb5f8,0),(0xa56d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd1b6,0),(0xbe9f,0),(0xad62,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdb73,0),(0xc79f,0),(0xb5ae,0),(0xa58d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd0fb,0),(0xbe52,0),(0xad80,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc750,0),(0xb5ca,0),(0xa613,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd0a9,0),(0xbe6d,0),(0xae04,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc769,0),(0xb64d,0),(0xa6fd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbeee,0),(0xaeee,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb736,0),(0xa84c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbfd6,0),(0xb03d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb885,0),(0xaa01,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb1f2,0)],
    [(0x14438,0),(0x14438,0),(0xba3a,0),(0xac1a,0)],
    [(0x14438,0),(0x14438,0),(0xb40c,0)],
    [(0x14438,0),(0x14438,0),(0xae99,0)],
    [(0x14438,0),(0xb68d,0)],
    [(0x14438,0),(0xb17d,0)],
    [],
    [(0xb372,0)]],?_⟩
  decide +kernel

lemma test49z1 : Trial 49 1 3 (rate 49 1) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x102c9,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x1026b,0)],
    [(0x14438,0),(0x110c2,0),(0xf1c0,0)],
    [(0x14438,0),(0x10274,0)],
    [(0x14438,0),(0xf232,0)]],?_⟩
  decide +kernel

lemma test49z2 : Trial 49 2 4 (rate 49 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100ba,0),(0xe1b3,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xffc2,0),(0xe12d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeff8,0),(0xd2b1,0)],
    [(0x14438,0),(0x14438,0),(0xff32,0),(0xe10c,0)],
    [(0x14438,0),(0x14438,0),(0xefd3,0),(0xd2f7,0)],
    [(0x14438,0),(0x14438,0),(0xe14f,0)],
    [(0x14438,0),(0x14438,0),(0xd3a0,0)]],?_⟩
  decide +kernel

lemma test49z3 : Trial 49 3 7 (rate 49 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1003d,0),(0xe382,0),(0xc8e2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfeab,0),(0xe264,0),(0xc832,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xefbe,0),(0xd4bc,0),(0xbbc2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe1ab,0),(0xc7e6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef00,0),(0xd46c,0),(0xbbdb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe157,0),(0xc7fc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd480,0),(0xbc57,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc876,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbd34,0)],
    [(0x14438,0),(0x14438,0),(0xc952,0)],
    [(0x14438,0),(0x14438,0),(0xbe73,0)]],?_⟩
  decide +kernel

lemma test49z4 : Trial 49 4 12 (rate 49 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10156,0),(0xe6e3,0),(0xce79,0),(0xb802,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff28,0),(0xe52b,0),(0xcd31,0),(0xb727,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf115,0),(0xd855,0),(0xc18d,0),(0xaca7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe3d9,0),(0xcc4e,0),(0xb6af,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd76e,0),(0xc111,0),(0xac94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe2ec,0),(0xcbcf,0),(0xb699,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6eb,0),(0xc0f8,0),(0xace1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcbb4,0),(0xb6e4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc142,0),(0xad90,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbfb,0),(0xb792,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1ee,0),(0xae9f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8a1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb010,0)],
    [(0x14438,0),(0x14438,0),(0xba12,0)],
    [(0x14438,0),(0x14438,0),(0xb1e1,0)]],?_⟩
  decide +kernel

lemma test49z5 : Trial 49 5 16 (rate 49 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1040a,0),(0xebdd,0),(0xd5a9,0),(0xc15a,0),(0xaede,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1013d,0x12421),(0xe988,0),(0xd3c6,0),(0xbfe6,0),(0xadd5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf401,0),(0xdd83,0),(0xc8ec,0),(0xb62b,0),(0xa530,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe79a,0),(0xd24a,0),(0xbed6,0),(0xad2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdc01,0),(0xc7d8,0),(0xb582,0),(0xa4ee,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd132,0),(0xbe2a,0),(0xacea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdae5,0),(0xc729,0),(0xb53b,0),(0xa50d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd07f,0),(0xbde1,0),(0xad08,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc6dd,0),(0xb556,0),(0xa58c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd031,0),(0xbdfa,0),(0xad86,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc6f5,0),(0xb5d4,0),(0xa66c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbe76,0),(0xae66,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb6b3,0),(0xa7ad,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbf55,0),(0xafa6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb7f3,0),(0xa94f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb148,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xab51,0)],
    [(0x14438,0),(0x14438,0),(0xb34b,0)],
    [(0x14438,0),(0x14438,0),(0xadb3,0)],
    [(0x14438,0),(0xb5af,0)],
    [(0x14438,0),(0xb077,0)],
    [],
    [(0xb247,0)]],?_⟩
  decide +kernel

lemma test50z1 : Trial 50 1 3 (rate 50 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10241,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x101e7,0)],
    [(0x14438,0),(0x10ff5,0),(0xf18f,0)],
    [(0x14438,0),(0x101ef,0)],
    [(0x14438,0),(0xf1fc,0)]],?_⟩
  decide +kernel

lemma test50z2 : Trial 50 2 4 (rate 50 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10026,0),(0xe1ae,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xff39,0),(0xe12e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xefb9,0),(0xd2ee,0)],
    [(0x14438,0),(0x14438,0),(0xfeaf,0),(0xe10e,0)],
    [(0x14438,0),(0x14438,0),(0xef95,0),(0xd331,0)],
    [(0x14438,0),(0x14438,0),(0xe14e,0)],
    [(0x14438,0),(0x14438,0),(0xd3d3,0)]],?_⟩
  decide +kernel

lemma test50z3 : Trial 50 3 7 (rate 50 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff8c,0),(0xe349,0),(0xc90a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe0b,0),(0xe236,0),(0xc861,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef60,0),(0xd4c3,0),(0xbc19,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe185,0),(0xc818,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeeaa,0),(0xd476,0),(0xbc31,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe135,0),(0xc82e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd489,0),(0xbca7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc8a2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbd7b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbead,0)]],?_⟩
  decide +kernel

lemma test50z4 : Trial 50 4 12 (rate 50 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x10077,0),(0xe664,0),(0xce44,0),(0xb804,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe60,0),(0xe4be,0),(0xcd0a,0),(0xb733,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf086,0),(0xd814,0),(0xc185,0),(0xacc7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe37a,0),(0xcc31,0),(0xb6bf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd737,0),(0xc10f,0),(0xacb4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe298,0),(0xcbb7,0),(0xb6aa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6ba,0),(0xc0f7,0),(0xacff,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb9d,0),(0xb6f3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc13e,0),(0xada6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbe2,0),(0xb799,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1e3,0),(0xaeaa,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb89d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb00b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1c9,0)]],?_⟩
  decide +kernel

lemma test50z5 : Trial 50 5 16 (rate 50 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x102e9,0),(0xeb05,0),(0xd504,0),(0xc0d6,0),(0xae69,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x1003b,0),(0xe8c9,0),(0xd337,0),(0xbf72,0),(0xad6c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf331,0),(0xdce8,0),(0xc874,0),(0xb5c4,0),(0xa4c8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe6f1,0),(0xd1ca,0),(0xbe6e,0),(0xaccd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdb77,0),(0xc76c,0),(0xb522,0),(0xa489,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd0bf,0),(0xbdca,0),(0xac8b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xda68,0),(0xc6c4,0),(0xb4de,0),(0xa4a7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd014,0),(0xbd84,0),(0xaca7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc67c,0),(0xb4f9,0),(0xa521,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcfc9,0),(0xbd9c,0),(0xad20,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc693,0),(0xb571,0),(0xa5f8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbe13,0),(0xadf7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb646,0),(0xa72b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbee8,0),(0xaf2a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb779,0),(0xa8ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb0ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaaa6,0)],
    [(0x14438,0),(0x14438,0),(0xb2a7,0)],
    [(0x14438,0),(0x14438,0),(0xacef,0)],
    [],
    [(0x14438,0),(0xaf95,0)],
    [],
    [(0xb143,0)]],?_⟩
  decide +kernel

lemma test51z1 : Trial 51 1 3 (rate 51 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x101be,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10168,0)],
    [(0x14438,0),(0x10f2f,0),(0xf161,0)],
    [(0x14438,0),(0x10170,0)],
    [(0x14438,0),(0xf1c9,0)]],?_⟩
  decide +kernel

lemma test51z2 : Trial 51 2 4 (rate 51 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff99,0),(0xe1ac,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfeb6,0),(0xe130,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef7e,0),(0xd32b,0)],
    [(0x14438,0),(0x14438,0),(0xfe32,0),(0xe111,0)],
    [(0x14438,0),(0x14438,0),(0xef5c,0),(0xd36b,0)],
    [(0x14438,0),(0x14438,0),(0xe14f,0)],
    [(0x14438,0),(0x14438,0),(0xd407,0)]],?_⟩
  decide +kernel

lemma test51z3 : Trial 51 3 7 (rate 51 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfee5,0),(0xe315,0),(0xc936,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd74,0),(0xe20e,0),(0xc894,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef09,0),(0xd4ce,0),(0xbc73,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe165,0),(0xc84e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xee5b,0),(0xd485,0),(0xbc8a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe118,0),(0xc863,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd497,0),(0xbcfc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc8d3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbdc7,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbeec,0)]],?_⟩
  decide +kernel

lemma test51z4 : Trial 51 4 12 (rate 51 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xffa5,0),(0xe5ef,0),(0xce1a,0),(0xb812,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfda5,0),(0xe45b,0),(0xcced,0),(0xb749,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf003,0),(0xd7dd,0),(0xc188,0),(0xacf2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe325,0),(0xcc1d,0),(0xb6da,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd709,0),(0xc116,0),(0xace0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe24d,0),(0xcba8,0),(0xb6c6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd691,0),(0xc100,0),(0xad27,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb8f,0),(0xb70b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc144,0),(0xadc7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbd1,0),(0xb7ab,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1e2,0),(0xaec1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8a4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb013,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1be,0)]],?_⟩
  decide +kernel

lemma test51z5 : Trial 51 5 16 (rate 51 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x101dc,0),(0xea3e,0),(0xd472,0),(0xc066,0),(0xae0b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff4b,0),(0xe81b,0),(0xd2b8,0),(0xbf12,0),(0xad18,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf26f,0),(0xdc5d,0),(0xc80e,0),(0xb571,0),(0xa478,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe657,0),(0xd15b,0),(0xbe19,0),(0xac80,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xdafc,0),(0xc711,0),(0xb4d6,0),(0xa43c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd05b,0),(0xbd7b,0),(0xac42,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd9f8,0),(0xc670,0),(0xb495,0),(0xa458,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcfb7,0),(0xbd38,0),(0xac5c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc62b,0),(0xb4af,0),(0xa4ce,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf70,0),(0xbd50,0),(0xacd1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc641,0),(0xb522,0),(0xa59b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbdc1,0),(0xad9e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb5ee,0),(0xa6c2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbe8d,0),(0xaec4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb714,0),(0xa841,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb044,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaa18,0)],
    [(0x14438,0),(0x14438,0),(0xb21c,0)],
    [(0x14438,0),(0x14438,0),(0xac49,0)],
    [],
    [(0x14438,0),(0xaed2,0)],
    [],
    [(0xb060,0)]],?_⟩
  decide +kernel

lemma test52z1 : Trial 52 1 3 (rate 52 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10141,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x100ee,0)],
    [(0x14438,0),(0x10e72,0),(0xf134,0)],
    [(0x14438,0),(0x100f6,0)],
    [(0x14438,0),(0xf198,0)]],?_⟩
  decide +kernel

lemma test52z2 : Trial 52 2 4 (rate 52 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff13,0),(0xe1ab,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfe39,0),(0xe134,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef47,0),(0xd369,0)],
    [(0x14438,0),(0x14438,0),(0xfdbb,0),(0xe117,0)],
    [(0x14438,0),(0x14438,0),(0xef26,0),(0xd3a6,0)],
    [(0x14438,0),(0x14438,0),(0xe152,0)],
    [(0x14438,0),(0x14438,0),(0xd43b,0)]],?_⟩
  decide +kernel

lemma test52z3 : Trial 52 3 7 (rate 52 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe47,0),(0xe2e8,0),(0xc965,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfce6,0),(0xe1ec,0),(0xc8ca,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xeeb7,0),(0xd4dd,0),(0xbcd0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe149,0),(0xc887,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xee10,0),(0xd496,0),(0xbce6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0ff,0),(0xc89b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4a8,0),(0xbd53,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc906,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbe16,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbf2f,0)]],?_⟩
  decide +kernel

lemma test52z4 : Trial 52 4 12 (rate 52 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfedf,0),(0xe585,0),(0xcdf9,0),(0xb829,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfcf5,0),(0xe402,0),(0xccd9,0),(0xb768,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef88,0),(0xd7ae,0),(0xc193,0),(0xad27,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe2d9,0),(0xcc11,0),(0xb6fe,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6e2,0),(0xc126,0),(0xad15,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe209,0),(0xcba1,0),(0xb6ea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd66f,0),(0xc110,0),(0xad59,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb89,0),(0xb72d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc151,0),(0xadf3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xcbc8,0),(0xb7c6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1e9,0),(0xaee2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8b4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb027,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1c1,0)]],?_⟩
  decide +kernel

lemma test52z5 : Trial 52 5 16 (rate 52 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100df,0),(0xe988,0),(0xd3f0,0),(0xc009,0),(0xadc1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe6a,0),(0xe77b,0),(0xd249,0),(0xbec2,0),(0xacd9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf1bc,0),(0xdbe1,0),(0xc7b7,0),(0xb530,0),(0xa43e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe5ca,0),(0xd0fa,0),(0xbdd4,0),(0xac47,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xda8e,0),(0xc6c5,0),(0xb49c,0),(0xa404,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd005,0),(0xbd3c,0),(0xac0b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd995,0),(0xc62b,0),(0xb45e,0),(0xa41f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf68,0),(0xbcfc,0),(0xac25,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5e9,0),(0xb476,0),(0xa490,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf23,0),(0xbd13,0),(0xac94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5fd,0),(0xb4e4,0),(0xa555,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd80,0),(0xad59,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb5a8,0),(0xa670,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xae74,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb6c3,0),(0xa7df,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xafe3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa9a3,0)],
    [(0x14438,0),(0x14438,0),(0xb1a9,0)],
    [(0x14438,0),(0x14438,0),(0xabbd,0)],
    [],
    [(0x14438,0),(0xae2c,0)]],?_⟩
  decide +kernel

lemma test53z1 : Trial 53 1 3 (rate 53 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x100c8,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10079,0)],
    [(0x14438,0),(0x10dbb,0),(0xf109,0)],
    [(0x14438,0),(0x10081,0)],
    [(0x14438,0),(0xf16a,0)]],?_⟩
  decide +kernel

lemma test53z2 : Trial 53 2 4 (rate 53 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe93,0),(0xe1ac,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfdc2,0),(0xe13a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xef12,0),(0xd3a6,0)],
    [(0x14438,0),(0x14438,0),(0xfd49,0),(0xe11e,0)],
    [(0x14438,0),(0x14438,0),(0xeef3,0),(0xd3e0,0)],
    [(0x14438,0),(0x14438,0),(0xe157,0)],
    [(0x14438,0),(0x14438,0),(0xd46f,0)]],?_⟩
  decide +kernel

lemma test53z3 : Trial 53 3 7 (rate 53 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfdb1,0),(0xe2bf,0),(0xc998,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc5e,0),(0xe1cd,0),(0xc903,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xee6b,0),(0xd4ef,0),(0xbd2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe131,0),(0xc8c2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xedcb,0),(0xd4ab,0),(0xbd44,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0ea,0),(0xc8d5,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4bc,0),(0xbdac,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc93c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbe67,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbf75,0)]],?_⟩
  decide +kernel

lemma test53z4 : Trial 53 4 12 (rate 53 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe25,0),(0xe525,0),(0xcde0,0),(0xb848,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc4f,0),(0xe3b1,0),(0xcccc,0),(0xb78f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xef16,0),(0xd787,0),(0xc1a6,0),(0xad63,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe294,0),(0xcc0c,0),(0xb729,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6c3,0),(0xc13d,0),(0xad53,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe1cd,0),(0xcba1,0),(0xb716,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd655,0),(0xc128,0),(0xad94,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb89,0),(0xb756,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc166,0),(0xae28,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb7e9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc1f8,0),(0xaf0d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8ce,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb045,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1cf,0)]],?_⟩
  decide +kernel

lemma test53z5 : Trial 53 5 16 (rate 53 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfff1,0),(0xe8e0,0),(0xd37e,0),(0xbfbb,0),(0xad8a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd96,0),(0xe6e9,0),(0xd1e7,0),(0xbe82,0),(0xacab,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf116,0),(0xdb71,0),(0xc76e,0),(0xb4ff,0),(0xa416,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe549,0),(0xd0a7,0),(0xbd9d,0),(0xac1f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xda2c,0),(0xc686,0),(0xb471,0),(0xa3df,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcfbb,0),(0xbd0c,0),(0xabe6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd93e,0),(0xc5f2,0),(0xb435,0),(0xa3f9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf25,0),(0xbccf,0),(0xabfe,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5b3,0),(0xb44c,0),(0xa465,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcee3,0),(0xbce4,0),(0xac69,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc5c7,0),(0xb4b6,0),(0xa522,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd4d,0),(0xad26,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb573,0),(0xa632,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xae36,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb682,0),(0xa792,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf97,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa945,0)],
    [(0x14438,0),(0x14438,0),(0xb14a,0)],
    [(0x14438,0),(0x14438,0),(0xab49,0)],
    [],
    [(0x14438,0),(0xad9f,0)]],?_⟩
  decide +kernel

lemma test54z1 : Trial 54 1 3 (rate 54 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x10055,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x10009,0)],
    [(0x14438,0),(0x10d0c,0),(0xf0e0,0)],
    [(0x14438,0),(0x10010,0)],
    [(0x14438,0),(0xf13d,0)]],?_⟩
  decide +kernel

lemma test54z2 : Trial 54 2 4 (rate 54 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe18,0),(0xe1ae,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfd50,0),(0xe141,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeee1,0),(0xd3e2,0)],
    [(0x14438,0),(0x14438,0),(0xfcdc,0),(0xe126,0)],
    [(0x14438,0),(0x14438,0),(0xeec3,0),(0xd41b,0)],
    [(0x14438,0),(0x14438,0),(0xe15c,0)],
    [(0x14438,0),(0x14438,0),(0xd4a4,0)]],?_⟩
  decide +kernel

lemma test54z3 : Trial 54 3 7 (rate 54 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd23,0),(0xe29b,0),(0xc9cd,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfbde,0),(0xe1b3,0),(0xc93e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xee24,0),(0xd504,0),(0xbd8f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe11d,0),(0xc900,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xed8b,0),(0xd4c2,0),(0xbda3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0d9,0),(0xc912,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4d3,0),(0xbe07,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc975,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbebb,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xbfbe,0)]],?_⟩
  decide +kernel

lemma test54z4 : Trial 54 4 12 (rate 54 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfd75,0),(0xe4cc,0),(0xcdd0,0),(0xb86f,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfbb2,0),(0xe368,0),(0xccc6,0),(0xb7bd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xeeac,0),(0xd766,0),(0xc1bf,0),(0xada7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe256,0),(0xcc0d,0),(0xb75b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd6aa,0),(0xc15a,0),(0xad97,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe197,0),(0xcba6,0),(0xb749,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd640,0),(0xc146,0),(0xadd6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb90,0),(0xb786,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc182,0),(0xae64,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb813,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc20e,0),(0xaf40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb8ef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb06c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb1e6,0)]],?_⟩
  decide +kernel

lemma test54z5 : Trial 54 5 16 (rate 54 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xff12,0),(0xe846,0),(0xd319,0),(0xbf7c,0),(0xad63,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfccf,0),(0xe663,0),(0xd193,0),(0xbe50,0),(0xac8d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf07b,0),(0xdb0d,0),(0xc732,0),(0xb4dd,0),(0xa3ff,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe4d4,0),(0xd05f,0),(0xbd74,0),(0xac06,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd9d6,0),(0xc653,0),(0xb454,0),(0xa3ca,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf7c,0),(0xbce8,0),(0xabcf,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd8f0,0),(0xc5c5,0),(0xb41b,0),(0xa3e3,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xceec,0),(0xbcad,0),(0xabe7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc588,0),(0xb431,0),(0xa44b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcead,0),(0xbcc2,0),(0xac4e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc59c,0),(0xb497,0),(0xa501,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd27,0),(0xad03,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb54c,0),(0xa606,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xae08,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb650,0),(0xa759,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf5b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa8fa,0)],
    [(0x14438,0),(0x14438,0),(0xb0fd,0)],
    [(0x14438,0),(0x14438,0),(0xaaea,0)],
    [],
    [(0x14438,0),(0xad29,0)]],?_⟩
  decide +kernel

lemma test55z1 : Trial 55 1 3 (rate 55 1) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xffe5,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xff9c,0)],
    [(0x14438,0),(0x10c63,0),(0xf0b9,0)],
    [(0x14438,0),(0xffa4,0)],
    [(0x14438,0),(0xf112,0)]],?_⟩
  decide +kernel

lemma test55z2 : Trial 55 2 4 (rate 55 2) := by
  refine ⟨0x14438,0,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfda4,0),(0xe1b2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xfce3,0),(0xe149,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xeeb2,0),(0xd41f,0)],
    [(0x14438,0),(0x14438,0),(0xfc73,0),(0xe12f,0)],
    [(0x14438,0),(0x14438,0),(0xee95,0),(0xd455,0)],
    [(0x14438,0),(0x14438,0),(0xe163,0)],
    [(0x14438,0),(0x14438,0),(0xd4d9,0)]],?_⟩
  decide +kernel

lemma test55z3 : Trial 55 3 7 (rate 55 3) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc9c,0),(0xe27b,0),(0xca04,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfb63,0),(0xe19c,0),(0xc97a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xede2,0),(0xd51b,0),(0xbdf0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe10c,0),(0xc93e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xed4e,0),(0xd4dc,0),(0xbe03,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xe0ca,0),(0xc950,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xd4ec,0),(0xbe64,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc9af,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xbf11,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xc00a,0)]],?_⟩
  decide +kernel

lemma test55z4 : Trial 55 4 12 (rate 55 4) := by
  refine ⟨0x14438,1,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfcd0,0),(0xe47c,0),(0xcdc5,0),(0xb89c,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfb1e,0),(0xe325,0),(0xccc6,0),(0xb7f1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xee4a,0),(0xd74b,0),(0xc1dd,0),(0xadf1,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe21e,0),(0xcc14,0),(0xb792,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd697,0),(0xc17d,0),(0xade2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe166,0),(0xcbb1,0),(0xb781,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd631,0),(0xc169,0),(0xae1e,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb9c,0),(0xb7bc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc1a3,0),(0xaea6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb844,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xc22a,0),(0xaf7b,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb917,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb09b,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xb207,0)]],?_⟩
  decide +kernel

lemma test55z5 : Trial 55 5 16 (rate 55 5) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe41,0),(0xe7b8,0),(0xd2c0,0),(0xbf4b,0),(0xad4a,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfc15,0),(0xe5e8,0),(0xd149,0),(0xbe29,0),(0xac7d,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xefeb,0),(0xdab4,0),(0xc702,0),(0xb4c7,0),(0xa3f7,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe469,0),(0xd021,0),(0xbd56,0),(0xabfb,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd988,0),(0xc62b,0),(0xb443,0),(0xa3c4,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcf48,0),(0xbcd0,0),(0xabc6,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd8ac,0),(0xc5a3,0),(0xb40c,0),(0xa3dc,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcebd,0),(0xbc97,0),(0xabdd,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc568,0),(0xb422,0),(0xa440,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xce80,0),(0xbcab,0),(0xac40,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc57b,0),(0xb484,0),(0xa4ef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbd0c,0),(0xacef,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb532,0),(0xa5ea,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xade9,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb62c,0),(0xa730,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xaf2f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xa8c1,0)],
    [],
    [(0x14438,0),(0x14438,0),(0xaa9e,0)]],?_⟩
  decide +kernel

lemma test55z6 : Trial 55 6 33 (rate 55 6) := by
  refine ⟨0x14438,2,[
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x100f1,0x11b38),(0xec33,0),(0xd8f9,0),(0xc739,0),(0xb6e5,0),(0xa7f2,0)],
    [],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xfe4a,0x11c4d),(0xe9e8,0),(0xd709,0),(0xc59f,0),(0xb5a0,0),(0xa700,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xf2ca,0),(0xdf59,0),(0xcd62,0),(0xbcd9,0),(0xadb4,0),(0x9fe8,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xe7ef,0),(0xd568,0),(0xc455,0),(0xb4a9,0),(0xa65a,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xddb4,0),(0xcc14,0),(0xbbdf,0),(0xad0c,0),(0x9f90,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd417,0),(0xc358,0),(0xb3ff,0),(0xa600,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xcb15,0),(0xbb33,0),(0xacb1,0),(0x9f83,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc2aa,0),(0xb3a2,0),(0xa5f2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xca64,0),(0xbad4,0),(0xaca2,0),(0x9fc2,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xd262,0),(0xc249,0),(0xb391,0),(0xa630,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xca01,0),(0xbac3,0),(0xacdf,0),(0xa04c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xc236,0),(0xb3cd,0),(0xa6ba,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbafe,0),(0xad68,0),(0xa121,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb456,0),(0xa78f,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xbb85,0),(0xae3d,0),(0xa242,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xb52a,0),(0xa8b0,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0x14438,0),(0xaf5d,0),(0xa3ae,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb64b,0),(0xaa1c,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xb0ca,0),(0xa565,0)],
    [(0x14438,0),(0x14438,0),(0x14438,0),(0xabd4,0)],
    [(0x14438,0),(0x14438,0),(0xb283,0),(0xa767,0)],
    [(0x14438,0),(0x14438,0),(0xadd8,0)],
    [(0x14438,0),(0x14438,0),(0xa9b6,0)],
    [(0x14438,0),(0xb027,0)],
    [(0x14438,0),(0xac50,0)],
    [(0xae21,0)],
    [(0xae20,0)]],?_⟩
  decide +kernel
end Almond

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

namespace Gem
open Local617 Arcs Quartz

variable {N : SimpleGraph V} {Z H T : ℕ} {pay : Gate}

structure Pivot (N : SimpleGraph V) (X : Finset V) (r Z H a : ℕ) (δ : ℝ) (pay : Gate) : Prop where
  core : Core N r X a
  nz : 1 ≤ Z
  pd : 0 < δ
  ud : δ ≤ 1
  rate : (r:ℝ)*δ=1
  mi : ∀ i ∈ X,r+Z ≤ deg N X i+1
  few : Few N X r H
  stop : ∀ x ∈ X, (block N X x).card=r+Z →
    Stop (fromGraph N) (block N X x) (excess N X r Z) δ Z pay

structure Cluster (N : SimpleGraph V) (X C : Finset V) (r Z : ℕ) : Prop where
  sub : C ⊆ X
  cl : Full (fromGraph N) C
  size : C.card+1=r
  witness : ∃ x ∈ C,(block N X x).card=r+Z

theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (ok : Trial r Z H pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z := by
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
      (fun A s => P.few A (s.trans sub)) P.nz (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩

def mastGate (r Z : ℕ) : Gate := fun A E => Torch.price r Z A 400000 E

lemma first [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
    (p : Bay.Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (mastGate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.2
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine Torch.launch h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) pa p rate en L size hx count rfl valid v ?_ ?_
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


def holes (N : SimpleGraph V) (C : Finset V) (i : V) :=
  (Pool.holes (fromGraph N) C i).card

structure Orbit (N : SimpleGraph V) (X C Y F : Finset V) (r Z H : ℕ) : Prop where
  sub : Y ⊆ X
  cl : Full (fromGraph N) C
  size : C.card+1=r
  sides : Disjoint F C
  whole : F∪C=Y
  count : F.card=Z+1
  small : ∀ i ∈ F,H ≤ holes N C i
  large : ∀ i ∈ F,holes N C i < C.card
  pair : ∀ i ∈ F,∀ j ∈ F,i ≠ j → C.card ≤ holes N C i+holes N C j+1
  amount : 2*(r-1)*Z ≤ 2*(∑ i ∈ F,holes N C i)+Z*(Z+1)

theorem orbit (P : Pivot N X r Z H a δ pay)
    (cl : Cluster N X C r Z) (hx : x ∈ C) (ny : (block N X x).card=r+Z) :
    Orbit N X C (block N X x) (block N X x \ C) r Z H := by
  let Y := block N X x
  let F := Y\C
  have sx := cl.sub hx
  have s : Y ⊆ X := block_subset N sx
  have c : C ⊆ Y := by
    unfold Y
    rw [← fromGraph_row N sx]
    exact fun i hi => mem_filter.mpr ⟨cl.sub hi,cl.cl _ hx _ hi⟩
  have whole : F∪C=Y := sdiff_union_of_subset c
  have k := cl.size
  have f := card_sdiff_add_card_eq_card c
  change Y.card=r+Z at ny
  have z : F.card=Z+1 := by unfold F; omega
  have l : ∀ i ∈ F, i ∉ C := fun _ hi => (mem_sdiff.mp hi).2
  have dj : Disjoint F C := disjoint_left.mpr l
  have e : C.card=r-1 := by omega
  have p := P.core.pal
  have fin (i : V) : holes N C i=deg Nᶜ C i := Pool.card_holes _ _ _
  refine ⟨s,cl.cl,k,dj,whole,z,?_,?_,?_,?_⟩
  · intro i hi
    have t := P.few (insert i C) (insert_subset_iff.mpr ⟨s (mem_sdiff.mp hi).1,cl.sub⟩)
      ((card_insert_of_notMem (l _ hi)).trans k)
    rw [mass_insert _ (l _ hi),Launch.complement cl.cl] at t
    rw [fin]
    omega
  · intro i hi
    have a : (fromGraph N).link x i := by
      have j := (mem_sdiff.mp hi).1
      rw [← fromGraph_row N sx] at j
      exact (mem_filter.mp j).2
    apply card_lt_card
    refine ⟨filter_subset ..,?_⟩
    exact fun h => (mem_filter.mp (h hx)).2 ((fromGraph N).sym a)
  · intro i hi j hj ne
    have ni := l i hi
    have nj := l j hj
    have w : i ∉ insert j C := by simp [ni,ne]
    have o := p.small_mass (insert i (insert j C))
    rw [mass_insert _ w,mass_insert _ nj,Launch.complement cl.cl,card_insert_of_notMem w,
      card_insert_of_notMem nj,k] at o
    rw [fin,fin]
    have d : deg Nᶜ (insert j C) i ≤ deg Nᶜ C i+1 := by
      unfold deg; rw [filter_insert]; split
      · exact card_insert_le ..
      omega
    linarith only [o,d,e]
  have b := p.small_mass Y
  rw [ny,← whole,union_comm,mass_union _ dj.symm,Launch.complement cl.cl] at b
  have h := mass_upper Nᶜ F
  rw [z] at h
  change 2*(r-1)*Z ≤ 2*(∑ i ∈ F,holes N C i)+Z*(Z+1)
  simp only [fin]
  unfold cnt at b
  linarith only [b,h]

namespace Orbit
variable (c : Orbit N X C Y F r Z H)
include c

lemma sf : F ⊆ Y := by rw [← c.whole]; exact subset_union_left

lemma sc : C ⊆ Y := by rw [← c.whole]; exact subset_union_right

lemma add (w : V → ℝ) :
    ∑ i ∈ Y,w i = (∑ i ∈ F,w i)+(∑ i ∈ C,w i) := by
  rw [← c.whole,sum_union c.sides]

end Orbit
end Gem

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Sprig
open Arcs Quartz Gem Local617
variable {N : SimpleGraph V} {Z H : ℕ} {p c e B : ℝ} {i j : V} {pay : Gate}

structure Scatter (D : Arcs V W) (F C : Finset V) (c : ℝ) : Prop where
  front : ∀ e ∈ D.E,D.fst e ∈ F
  back : ∀ e ∈ D.E,D.snd e ∈ C
  top : ∀ j ∈ C,D.pay j ≤ c

lemma exchange (D : Arcs V W) (u v : ℝ) : (D.scale u).scale v=(D.scale v).scale u := by
  have e : (fun i => v*(u*D.wt i)) = (fun i => u*(v*D.wt i)) := funext fun _ => mul_left_comm ..
  simp only [scale,e]

lemma scaled_one (D : Arcs V W) : D.scale 1=D := by simp [scale]

lemma ready (pd : 0 < δ) (v : (D.scale δ).Valid G Y (fun _ => δ) δ) :
    D.Ready G Y := by
  refine ⟨?_,v.left,v.right,v.gap⟩
  exact fun i hi => pos_of_mul_pos_right (v.pos i hi) pd.le

lemma cap (pd : 0 < δ) (v : (D.scale δ).Valid G Y (fun _ => δ) δ) (hi : i ∈ Y) :
    D.pay i ≤ 1 := by
  have a := v.le i hi
  rw [scale_pay] at a
  exact le_of_mul_le_mul_left (by rwa [mul_one]) pd

namespace Scatter
variable (q : Scatter D F C c)
include q

lemma cut (n : D.Ready G Y) (s : ℝ) (us : s ≤ 1) :
    Scatter (D.scale s) F C c := by
  refine ⟨q.front,q.back,fun i hi => ?_⟩
  rw [scale_pay]
  exact (mul_le_of_le_one_left (n.pay_nn _) us).trans (q.top _ hi)

lemma front_sum (dj : Disjoint F C) :
    (∑ i ∈ F,D.pay i)=D.total := by
  have w (i) (hi : i ∈ F) : D.pay i=gather D.E D.fst D.wt i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.snd) (i:=i)
      (fun e he h => disjoint_left.mp dj hi (h ▸ q.back _ he)),add_zero]
  rw [sum_congr rfl w,gather_total q.front]
  rfl

lemma back_sum (dj : Disjoint F C) :
    (∑ i ∈ C,D.pay i)=D.total := by
  have w (i) (hi : i ∈ C) : D.pay i=gather D.E D.snd D.wt i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=i)
      (fun e he h => disjoint_right.mp dj hi (h ▸ q.front _ he)),zero_add]
  rw [sum_congr rfl w,gather_total q.back]
  rfl

lemma rebate (n : D.Ready G Y) (cl : Full G C) (sc : C ⊆ Y) (dj : Disjoint F C) :
    D.total^2 ≤ D.returned G Y := by
  rw [returned,rect_load,gather_sum n.right,pow_two]
  conv_lhs => lhs; rw [Arcs.total]
  rw [sum_mul]
  refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (n.pos.nn _ he)
  have x : load G C D.pay (D.snd e)=D.total := by
    rw [← q.back_sum dj]
    exact sum_congr rfl fun i hi => by rw [G.on (cl _ (q.back _ he) _ hi),mul_one]
  exact x.ge.trans (sum_le_sum_of_subset_of_nonneg sc fun i _ _ =>
    mul_nonneg (n.pay_nn _) (G.nn _ _))

end Scatter


def missing (G : Web V) (F C : Finset V) (v : V → ℝ) :=
  ∑ i ∈ F,∑ j ∈ C,v i*v j*(1-G.hit i j)

lemma flip (G : Web V) (F C : Finset V) (v : V → ℝ) :
    missing G F C v=missing G C F v := by
  unfold missing
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.flip j i,mul_comm (v j)]

lemma missing_nn (nf : Nonneg F v) (nc : Nonneg C v) : 0 ≤ missing G F C v :=
  sum_nonneg fun _ hi => sum_nonneg fun _ hj =>
    mul_nonneg (mul_nonneg (nf _ hi) (nc _ hj)) (sub_nonneg.mpr (G.ub ..))

lemma two (A : Orbit N X C Y F r Z H) (n : Nonneg Y v) :
    2*missing G F C v ≤ gone G Y v := by
  have z : gone G Y v =
      missing G F F v+missing G F C v+(missing G C F v+missing G C C v) := by
    rw [gone_rows,← A.whole]
    simp only [missing,sum_union A.sides,sum_add_distrib]
  rw [z,flip G C F]
  linarith only [missing_nn (G:=G) (n.mono A.sf) (n.mono A.sf),
    missing_nn (G:=G) (n.mono A.sc) (n.mono A.sc)]

lemma owed (G : Web V) (n : D.Ready G Y) (dj' : (∑ i ∈ C,D.pay i)=D.total)
    (i : V) :
    ((Pool.holes G C i).card:ℝ) ≤ (∑ j ∈ C,(1-D.pay j)*(1-G.hit i j)) + D.total := by
  rw [← dj',← sum_add_distrib,← mul_one ((Pool.holes G C i).card:ℝ),
     ← nsmul_eq_mul,← sum_const,Pool.holes,sum_filter]
  exact sum_le_sum fun j _ => by
    by_cases a : G.link i j
    · simpa [a,G.on a] using n.pay_nn j
    simp only [ite_eq_left a,G.off a]
    linarith

namespace Scatter
variable (q : Scatter D F C c)
include q

lemma saving (A : Orbit N X C Y F r Z H)
    (n : D.Ready (fromGraph N) Y) (cap : ∀ i ∈ Y,D.pay i ≤ 1)
    (w : V → ℝ) (nw : Nonneg Y w) (ph : 0 < H)
    (flux : (F.card:ℝ)-D.total ≤ 1-c)
    (pairwise : ∀ i ∈ F, ∀ j ∈ C, ¬(fromGraph N).link i j →
      (r:ℝ)-2*Z ≤ w i + w j + (Gem.holes N C i:ℝ))
    (fund : e ≤ ∑ j ∈ C,w j) :
    ((F.card:ℝ)-D.total)*((r:ℝ)-2*Z-D.total) +
      (1-c-((F.card:ℝ)-D.total))*e ≤
      missing (fromGraph N) F C (fun i => 1-D.pay i) + ∑ i ∈ Y,(1-D.pay i)*w i := by
  let R := (r:ℝ)-2*Z-D.total
  let m := ∑ j ∈ C,w j
  let v i := ∑ j ∈ C,(1-D.pay j)*(1-(fromGraph N).hit i j)
  let u i := 1-D.pay i
  have c₀ : ∑ i ∈ F,u i=(F.card:ℝ)-D.total := by
    simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum A.sides]
  have t (i : V) (hi : i ∈ F) : R-m ≤ v i+w i := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Pool.holes (fromGraph N) C i).card from ph.trans_le (A.small _ hi))
    obtain ⟨u,k⟩ := mem_filter.mp hj
    have l : w j ≤ m := single_le_sum (nw.mono A.sc) u
    have a : (Gem.holes N C i:ℝ) ≤ v i+D.total := owed _ n (q.back_sum A.sides) _
    unfold R
    linarith only [l,a,pairwise i hi j u k]
  have x := sum_le_sum (s:=F) fun i hi =>
    mul_le_mul_of_nonneg_left (t i hi) (sub_nonneg.mpr (cap _ (A.sf hi)))
  change (∑ i ∈ F,u i*(R-m)) ≤ ∑ i ∈ F,u i*(v i+w i) at x
  rw [← sum_mul,c₀] at x
  simp only [mul_add,sum_add_distrib] at x
  have g : (∑ i ∈ F,u i*v i) = missing (fromGraph N) F C u := by
    simp only [missing,u,v,mul_sum,mul_assoc]
  rw [g] at x
  have y : (1-c)*m ≤ ∑ j ∈ C,u j*w j := by
    unfold m
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (sub_le_sub_left (q.top _ hj) _) (nw j (A.sc hj))
  rw [A.add]
  change ((F.card:ℝ)-D.total)*R+(1-c-((F.card:ℝ)-D.total))*e ≤
    missing (fromGraph N) F C u + ((∑ i ∈ F,u i*w i)+(∑ i ∈ C,u i*w i))
  change e ≤ m at fund
  linarith only [x,y,mul_le_mul_of_nonneg_left fund (sub_nonneg.mpr flux)]


def credit (r Z : ℕ) (p c e : ℝ) :=
  p^2+2*(((Z:ℝ)+1-p)*((r:ℝ)-2*Z-p)+(1-c-((Z:ℝ)+1-p))*e)

theorem exact_prize [Fintype W] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=p) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (credit r Z p c e) := by
  have n := ready P.pd v
  have w := (excess_nn P.mi).mono A.sub
  have ub (i) (hi : i ∈ Y) := cap P.pd v hi
  have f : (F.card:ℝ)-D.total ≤ 1-c := by rw [A.count,Nat.cast_add,Nat.cast_one,eq]; exact ok
  have s := q.saving A n ub _ w ph f (by
    intro i hi j hj ne
    have r₁ := Quartz.pair (Z:=Z) P.core (A.sc.trans A.sub) (A.sub (A.sf hi))
      (A.sub (A.sc hj)) (disjoint_left.mp A.sides hi) ne (A.cl _ hj)
    have d := A.size
    rify at d
    unfold Gem.holes
    linarith only [r₁,d]) fund
  have b := two (G:=fromGraph N) A (v:=fun i => 1-D.pay i) (fun i hi => sub_nonneg.mpr (ub i hi))
  have y := q.rebate n A.cl A.sc A.sides
  have z := scaled_total n w ub P.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  rw [A.count,Nat.cast_add,Nat.cast_one] at s
  unfold credit windfall
  rw [← eq]
  linarith only [s,b,y]

theorem prize [Fintype W] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (pp : 0 < p) (enough : p ≤ D.total) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (credit r Z p c e) := by
  let s := p/D.total
  have t := pp.trans_le enough
  have u : s ≤ 1 := (div_le_one t).mpr enough
  apply (q.cut (ready P.pd v) s u).exact_prize P A ph _ _ ok fund
  · rw [exchange]
    exact v.scale_of P.ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'

end Scatter

open Pool

def Bunch (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ p ≤ D.total

lemma Bunch.prize (b : Bunch (fromGraph N) Y F C δ c p)
    (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (ph : 0 < H) (pp : 0 < p) (ok : (Z:ℝ)+1-p ≤ 1-c)
    (fund : e ≤ ∑ j ∈ C,excess N X r Z j) :
    Prize (fromGraph N) Y (excess N X r Z) δ p (Scatter.credit r Z p c e) := by
  obtain ⟨_,_,D,q,v,l⟩ := b
  exact q.prize P A ph v pp l ok fund

lemma Bunch.fuse {I J : Finset V} {a b : ℝ}
    (x : Bunch G Y F C δ c a) (y : Bunch G Y I J δ c b)
    (sep : Disjoint (F∪C) (I∪J)) (lp : p ≤ a+b) :
    Bunch G Y (F∪I) (C∪J) δ c p := by
  obtain ⟨W,_,D,d,vD,d₀⟩ := x
  obtain ⟨U,_,E,u,vE,e₀⟩ := y
  have wd : Within D (F∪C) := fun e he =>
    ⟨mem_union_left _ (d.front _ he),mem_union_right _ (d.back _ he)⟩
  have we : Within E (I∪J) := fun e he =>
    ⟨mem_union_left _ (u.front _ he),mem_union_right _ (u.back _ he)⟩
  have g : join (D.scale δ) (E.scale δ)=(join D E).scale δ := by
    have z : Sum.elim (fun e => δ*D.wt e) (fun e => δ*E.wt e) =
        fun e => δ*Sum.elim D.wt E.wt e := by ext e; cases e <;> rfl
    simp only [scale,join,z]
  refine ⟨_,inferInstance,join D E,⟨?_,?_,?_⟩,?_,?_⟩
  · rintro (i|i) hi
    · exact mem_union_left _ (d.front i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.front i (inr_mem_disjSum.mp hi))
  · rintro (i|i) hi
    · exact mem_union_left _ (d.back i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.back i (inr_mem_disjSum.mp hi))
  · intro j hj
    rw [Arcs.pay,join_load,Pi.add_apply]
    rcases mem_union.mp hj with h|h
    · rw [we.outside _ (disjoint_left.mp sep (mem_union_right _ h)),add_zero]
      exact d.top j h
    rw [wd.outside _ (disjoint_right.mp sep (mem_union_right _ h)),zero_add]
    exact u.top j h
  · rw [← g]
    exact join_valid vD vE wd we sep
  rw [join_total]
  exact lp.trans (add_le_add d₀ e₀)

def star (h B f : ℝ) := h*f/(h+(1-h/B)*f)

lemma fixed [Fintype V] (m : Batch G Y F C δ B) {f : ℝ} (pf : 0 < f)
    (lo : ∀ i ∈ F,f ≤ ((Pool.holes G C i).card:ℝ))
    (good : (F.card:ℝ) ≤ c*f) :
    Bunch G Y F C δ c (star F.card B f) := by
  let D := outer G F C 1 B
  have h : D.scale δ = outer G F C δ B := by
    simp only [D,outer,scale,mul_one_div]
  refine ⟨_,inferInstance,D,⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,?_⟩,
    h.symm ▸ m.valid,?_⟩
  · intro j hj
    rw [Arcs.pay,both,Pi.add_apply]
    simp only [D,outer,Pool.left,Pool.right,ite_eq_left hj,ite_eq_right (disjoint_right.mp m.dis hj),zero_add]
    have u : ∑ _i ∈ F,(1:ℝ)/f ≤ c := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact (div_le_iff₀ pf).mpr good
    refine le_trans (sum_le_sum fun i hi => ?_) u
    unfold Pool.val
    split
    · positivity
    exact div_le_div_of_nonneg_left zero_le_one pf ((lo i hi).trans (m.cost i))
  have l := m.mass f lo pf.le
  rw [← h,scale_total] at l
  exact le_of_mul_le_mul_left l m.pd


lemma portion (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    {S T : Finset V} (s : S ⊆ F) (t : T ⊆ C) (l : 0 < S.card)
    (u : S.card ≤ C.card) :
    Batch (fromGraph N) Y S T δ C.card := by
  have d := A.size
  rify at d
  refine ⟨fun i hi j hj => A.cl i (t hi) j (t hj),s.trans A.sf,t.trans A.sc,
    A.sides.mono s t,P.pd,?_,by exact_mod_cast l,by exact_mod_cast u,by exact_mod_cast card_le_card t⟩
  linarith only [P.rate,congrArg (·*δ) d]

theorem split [Fintype V] (P : Pivot N X r Z H a δ pay) (A : Orbit N X C Y F r Z H)
    (hi : i ∈ F) {d l : ℕ} (di : Gem.holes N C i=d) (pd : 0 < d)
    (pl : 0 < l) (z : Z ≤ C.card)
    (others : ∀ j ∈ F,j ≠ i → l+d ≤ Gem.holes N C j)
    (pc : 1 ≤ c*d) (uc : (Z:ℝ) ≤ c*l)
    (pr : p ≤ star 1 C.card d + star Z C.card l) :
    Bunch (fromGraph N) Y F C δ c p := by
  let S := Pool.holes (fromGraph N) C i
  let T := C\S
  let I := F.erase i
  have d₀ : S.card=d := di
  have sc : S ⊆ C := filter_subset _ _
  have sne : 0 < S.card := by omega
  have n : I.card=Z := by
    have x := card_erase_add_one hi
    rw [A.count] at x
    exact Nat.succ.inj x
  have nz := P.nz
  have u := portion P A (singleton_subset_iff.mpr hi) sc (by simp) (by rw [card_singleton]; omega)
  have v := portion P A (S:=I) (T:=T) (erase_subset _ _) sdiff_subset (by omega) (by omega)
  have b := fixed u (Nat.cast_pos.mpr pd) (c:=c) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]) (by simpa using pc)
  have f (j) (hj : j ∈ I) : l ≤ (Pool.holes (fromGraph N) T j).card := by
    have g := others j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    have s : Pool.holes (fromGraph N) C j ⊆ Pool.holes (fromGraph N) T j ∪ S := by
      intro x hx
      obtain ⟨k,no⟩ := mem_filter.mp hx
      by_cases h : x ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,h⟩,no⟩)
    have w := (card_le_card s).trans (card_union_le _ _)
    unfold Gem.holes at g
    omega
  have a := fixed v (Nat.cast_pos.mpr pl) (c:=c)
    (fun _ h => Nat.cast_le.mpr (f _ h)) (by rw [n]; exact uc)
  have sep : Disjoint ({i}∪S) (I∪T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,A.sides.mono (singleton_subset_iff.mpr hi) sdiff_subset⟩,
      A.sides.symm.mono sc (erase_subset _ _),?_⟩
    · exact disjoint_singleton_left.mpr (notMem_erase _ _)
    exact disjoint_sdiff_self_right
  rw [n] at a
  rw [card_singleton,Nat.cast_one] at b
  have w := b.fuse a sep pr
  rw [show {i} ∪ I = F by simp [I,hi],show S∪T=C by exact union_sdiff_of_subset sc] at w
  exact w
end Sprig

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

namespace Flower
open Pool Arcs

variable {B c L p : ℝ} {N : SimpleGraph V} {i j : V} {u : V → ℝ}

lemma avg (a : Positive F u) (b : (∑ i ∈ F,u i) ≤ 1) (v : V → ℝ) :
    (∑ i ∈ F,v i)^2 ≤ ∑ i ∈ F,(v i)^2/u i := by
  let s := ∑ i ∈ F,v i
  have h : 2*s*(∑ i ∈ F,v i) - s^2*(∑ i ∈ F,u i) ≤ ∑ i ∈ F,(v i)^2/u i := by
    rw [mul_sum (a:=2*s),mul_sum (a:=s^2),← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [le_div_iff₀ (a i hi)]
    linarith only [sq_nonneg (v i-s*u i)]
  change s^2 ≤ _
  change 2*s*s-s^2*(∑ i ∈ F,u i) ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left b (sq_nonneg s)]

lemma compare (a : Positive F u) (b : (∑ i ∈ F,u i) ≤ 1)
    (C : Finset V) (v : V → V → ℝ) :
    let B := (C.card:ℝ)
    B*(∑ j ∈ C,(∑ i ∈ F,v i j)^2) ≤
      (∑ i ∈ F, (B*(∑ j ∈ C,(v i j)^2)-(∑ j ∈ C,v i j)^2)/u i)
        +(∑ i ∈ F,∑ j ∈ C,v i j)^2 := by
  intro B
  have g : (∑ j ∈ C,∑ k ∈ C,((∑ i ∈ F,v i j)-(∑ i ∈ F,v i k))^2) ≤
      ∑ i ∈ F,(∑ j ∈ C,∑ k ∈ C,(v i j-v i k)^2)/u i := by
    simp only [sum_div,← sum_sub_distrib]
    rw [sum_comm (s:=F) (t:=C)]
    refine sum_le_sum fun j hj => ?_
    rw [sum_comm (s:=F) (t:=C)]
    exact sum_le_sum fun k hk => avg a b (fun i => v i j-v i k)
  rw [pair_diff,sum_comm (s:=C) (t:=F)] at g
  have h : (∑ i ∈ F,(∑ j ∈ C,∑ k ∈ C,(v i j-v i k)^2)/u i) =
      2*(∑ i ∈ F,(B*(∑ j ∈ C,(v i j)^2)-(∑ j ∈ C,v i j)^2)/u i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pair_diff]; unfold B; ring
  rw [h] at g
  dsimp only [B] at *
  linarith only [g]


open Sprig

def fee (B f y : ℝ) := y/(1+(y-1/B)*f)

def batch (G : Web V) (F C : Finset V) (u : V → ℝ) : Arcs V (V × V) :=
  ⟨edges G F C,Prod.fst,Prod.snd,fun e => fee C.card (Pool.holes G C e.1).card (u e.1)⟩

lemma tall {f y : ℝ} (pb : 0 < B) (nf : 0 ≤ f) (ub : f ≤ B) (l : 1/B ≤ y) :
    f*fee B f y ≤ 1 := by
  have w := sub_nonneg.mpr l
  rw [fee,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have q : 1/B*f ≤ 1 := by rw [one_div,inv_mul_le_iff₀ pb]; simpa
  linarith only [q]

lemma row_bill {S : Finset V} {y : ℝ} (pb : 0 < B) (pd : 0 < δ)
    (rate : 1-δ=δ*B) (l : 1/B ≤ y)
    (t : V → ℝ) :
    B*(∑ j ∈ S,t j)^2 + (B*(∑ j ∈ S,(t j)^2)-(∑ j ∈ S,t j)^2)/y ≤
      (1-δ)*(∑ j ∈ S,(t j)^2/(δ*fee B S.card y)) := by
  have py := (one_div_pos.mpr pb).trans_le l
  have nn := sub_nonneg.mpr l
  have a : 0 < 1+(y-1/B)*(S.card:ℝ) := by positivity
  have b : 0 ≤ B-1/y := sub_nonneg.mpr ((div_le_iff₀ py).mpr
    (by linarith only [(div_le_iff₀ pb).mp l]))
  have k := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s:=S) (f:=t)) b
  have h : (1-δ)*(∑ j ∈ S,(t j)^2/(δ*fee B S.card y)) =
      (B/y+(B-1/y)*S.card)*(∑ j ∈ S,(t j)^2) := by
    rw [← sum_div,rate,fee]
    field_simp
  rw [h]
  simp only [div_eq_mul_inv] at *
  linarith only [k]

structure Weights (G : Web V) (Y F C : Finset V) (δ : ℝ) (u : V → ℝ) : Prop where
  group : Batch G Y F C δ C.card
  price : ∀ i ∈ F,1/(C.card:ℝ) ≤ u i
  paid : ∑ i ∈ F,u i ≤ 1

namespace Weights
variable (m : Weights G Y F C δ u)
include m

lemma pos : Positive F u :=
  fun _ hi => (one_div_pos.mpr m.group.pos).trans_le (m.price _ hi)

lemma pay_high (hi : i ∈ F) :
    (batch G F C u).pay i = (Pool.holes G C i).card * fee C.card (Pool.holes G C i).card (u i) := by
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,ite_eq_left hi,
    ite_eq_right (disjoint_left.mp m.group.dis hi),sum_const,nsmul_eq_mul,add_zero]

lemma le_high (hi : i ∈ F) : (batch G F C u).pay i ≤ 1 := by
  rw [m.pay_high hi]
  exact tall m.group.pos (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (m.price _ hi)

lemma le_low (ni : i ∉ F) : (batch G F C u).pay i ≤ 1 := by
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,ite_eq_right ni,zero_add]
  split
  · apply le_trans _ m.paid
    refine sum_le_sum fun j hj => ?_
    unfold Pool.val
    split
    · exact m.pos.nn j hj
    have w := sub_nonneg.mpr (m.price j hj)
    exact div_le_self (m.pos.nn j hj) (le_add_of_nonneg_right (by dsimp; positivity))
  exact zero_le_one

lemma valid : ((batch G F C u).scale δ).Valid G Y (fun _ => δ) δ := by
  refine ⟨⟨?_,m.group.ready.left,m.group.ready.right,m.group.ready.gap⟩,?_,?_⟩
  · intro e he
    have h : e.1 ∈ F := (edges_mem he).1
    have w := sub_nonneg.mpr (m.price e.1 h)
    exact mul_pos m.group.pd (div_pos (m.pos _ h) (by positivity))
  · intro i _
    rw [scale_pay]
    apply mul_le_of_le_one_right m.group.pd.le
    by_cases hi : i ∈ F
    · exact m.le_high hi
    exact m.le_low hi
  intro v nv
  rw [normCost,← sum_div,m.group.rate,show ∀ x, δ*C.card*(x/δ)=C.card*x by
    intro x; have := m.group.pd; field_simp]
  change (C.card:ℝ)*(∑ i ∈ Y, ((outer G F C δ C.card).both v i)^2) ≤ _
  rw [m.group.norm]
  have f : (C.card:ℝ)*(∑ i ∈ F,(∑ j ∈ C,Pool.val G v i j)^2) +
      (∑ i ∈ F,(C.card*(∑ j ∈ C,(Pool.val G v i j)^2)-(∑ j ∈ C,Pool.val G v i j)^2)/u i) ≤
      (1-δ)*normCost ((batch G F C u).scale δ).E ((batch G F C u).scale δ).wt v := by
    simp only [normCost,scale,batch]
    rw [edges_sum,mul_sum,← sum_add_distrib,mul_sum (a:=1-δ)]
    refine sum_le_sum fun i hi => ?_
    rw [val_sum,val_sq]
    exact row_bill m.group.pos m.group.pd m.group.rate (m.price _ hi) _
  rw [m.group.rate] at f
  change _ ≤ _+sq G Y (gather (edges G F C) Prod.snd v)
  have a := compare m.pos m.paid C (Pool.val G v)
  dsimp only at a
  linarith only [a,m.group.form v nv,f]


lemma scatter (pl : 0 < L) (l : ∀ i ∈ F, L ≤ ((Pool.holes G C i).card:ℝ))
    (uc : (F.card:ℝ) ≤ c*L) : Scatter (batch G F C u) F C c := by
  refine ⟨fun _ h => (edges_mem h).1,fun _ h => (edges_mem h).2.1,?_⟩
  intro j hj
  rw [Arcs.pay,both,Pi.add_apply]
  simp only [batch,Pool.left,Pool.right,ite_eq_left hj,ite_eq_right (disjoint_right.mp m.group.dis hj),zero_add]
  have a : (∑ _i ∈ F, (1:ℝ)/L) ≤ c := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ pl).mpr uc
  refine (sum_le_sum fun i hi => ?_).trans a
  unfold Pool.val
  split
  · positivity
  have k := m.le_high hi
  rw [m.pay_high hi] at k
  have d := sub_nonneg.mpr (m.price i hi)
  rw [le_div_iff₀' pl]
  exact (mul_le_mul_of_nonneg_right (l i hi) (div_nonneg (m.pos.nn _ hi)
    (by positivity))).trans k

lemma bunch [Fintype V] (pl : 0 < L) (l : ∀ i ∈ F, L ≤ ((Pool.holes G C i).card:ℝ))
    (uc : (F.card:ℝ) ≤ c*L)
    (v : V → ℝ) (t : p ≤ ∑ i ∈ F,v i)
    (g : ∀ i ∈ F,v i ≤ (Pool.holes G C i).card *
       fee C.card (Pool.holes G C i).card (u i)) : Bunch G Y F C δ c p := by
  have s := m.scatter pl l uc
  refine ⟨_,inferInstance,_,s,m.valid,?_⟩
  rw [← s.front_sum m.group.dis]
  exact t.trans (sum_le_sum fun i hi => (g i hi).trans_eq (m.pay_high hi).symm)

end Weights

open Gem Wall
variable {L f A b h Z M H d U T y m n : ℕ}

def coverLine (b h M A m n f : ℕ) : Bool :=
  let x := 100000*h
  let y := 100000 + m*M-m*(h*f)
  let z := b*x+(b*y-x)*f
  decide (m*(h*f) ≤ 100000+m*M ∧ x ≤ b*y ∧
    (A+n*(h*f))*z ≤ x*b*f*y+n*M*z)

def lineFee (h M m f : ℕ) : ℝ :=
  (100000+(m:ℝ)*(M-(h:ℝ)*f))/(100000*h)
def lineRate (h M A n f : ℕ) : ℝ :=
  ((A:ℝ)+n*((h:ℝ)*f-M))/(100000*h)

lemma covered (pb : 0 < (b:ℝ)) (ph : 0 < (h:ℝ)) (ok : coverLine b h M A m n f) :
    1/(b:ℝ) ≤ lineFee h M m f ∧
    lineRate h M A n f ≤ (f:ℝ)*fee b f (lineFee h M m f) := by
  unfold coverLine at ok
  obtain ⟨l,k,a⟩ := of_decide_eq_true ok
  rify [l,k] at a
  rify [l] at k
  have u : 1/(b:ℝ) ≤ lineFee h M m f := by
    rw [lineFee,div_le_div_iff₀ pb (by positivity)]
    linarith only [k]
  refine ⟨u,?_⟩
  have t := mul_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg (α:=ℝ) f)
  rw [fee,← mul_div_assoc,le_div_iff₀ (by linarith only [t])]
  unfold lineRate lineFee
  field_simp
  linarith only [a]

def table (b h L M A m n : ℕ) : Bool :=
  decide (0 < L ∧ 4*h ≤ 3*L) && (List.range b).all
    (fun f => decide (f < L) || coverLine b h M A m n f)

lemma ticket [Fintype V] (group : Batch G Y F C δ C.card)
    (size : F.card=h) (cc : C.card=b)
    (lo : ∀ i ∈ F,L ≤ (Pool.holes G C i).card)
    (up : ∀ i ∈ F,(Pool.holes G C i).card < b)
    (quota : M ≤ ∑ i ∈ F,(Pool.holes G C i).card)
    (ok : table b h L M A m n) :
    Bunch G Y F C δ 0.75 (unit A) := by
  rw [table,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  let w i := (Pool.holes G C i).card
  let y i := lineFee h M m (w i)
  let r i := lineRate h M A n (w i)
  have pb : 0 < (C.card:ℝ) := group.pos
  have ph : 0 < (h:ℝ) := by rw [← size]; exact group.nz
  have e (i) (hi : i ∈ F) :
      1/(C.card:ℝ) ≤ y i ∧ r i ≤ (w i:ℝ)*fee C.card (w i) (y i) := by
    have g := ok.2 _ (List.mem_range.mpr (up i hi))
    rw [Bool.or_eq_true,decide_eq_true_eq] at g
    exact covered pb ph (by rw [cc]; exact g.resolve_left (lo i hi).not_gt)
  have k : (M:ℝ) ≤ ∑ i ∈ F,(w i:ℝ) := by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr quota
  have gate : Weights G Y F C δ y := by
    refine ⟨group,fun i hi => (e i hi).1,?_⟩
    simp only [y,lineFee,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (m:ℝ)*h by positivity)]
  apply gate.bunch (Nat.cast_pos.mpr ok.1.1)
    (fun i hi => Nat.cast_le.mpr (lo _ hi)) _ r _ (fun i hi => (e i hi).2)
  · rw [size]
    have u := ok.1.2
    rify at u
    linarith only [u]
  simp only [r,lineRate,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size]
  rw [le_div_iff₀ (by positivity),unit]
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)*h by positivity)]
end Flower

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

namespace Orchid
open Gem Local617 Quartz Sprig Wall
variable {N : SimpleGraph V} {Z H L M A m n d l B T : ℕ} {pay : Gate}

def doubled (b Z T d : ℕ) : Bool :=
  let l := b-(2*d+1)
  let a := b+(b-1)*d
  let c := Z*b+(b-Z)*l
  decide (4 ≤ 3*d ∧ 4*Z ≤ 3*l ∧
    T*a*c ≤ 100000*(b*d*c+Z*b*l*a))

lemma one_star (p : 0 < Z) (u : Z ≤ B) :
    star Z B l=(Z:ℝ)*B*l/((Z:ℝ)*B+(B-Z:ℝ)*l) := by
  have pb : 0 < (B:ℝ) := by exact_mod_cast lt_of_lt_of_le p u
  unfold Sprig.star
  rw [show (Z:ℝ)+(1-(Z:ℝ)/B)*l=((Z:ℝ)*B+(B-Z:ℝ)*l)/B by field_simp,
    div_div_eq_mul_div]
  ring

lemma doubleStar (p : 0 < Z) (u : Z ≤ B) (f : doubled B Z T d)
    (e : l=B-(2*d+1)) : 0 < d ∧ 0 < l ∧ 1 ≤ (0.75:ℝ)*d ∧ (Z:ℝ) ≤ 0.75*l ∧
      unit T ≤ star 1 B d+star Z B l := by
  unfold doubled at f
  obtain ⟨i,j,g⟩ := of_decide_eq_true f
  rw [← e] at j g
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rify at i; linarith
  · rify at j; linarith
  have w : 1 ≤ B := by omega
  rify [u,w] at g
  have z : 0 < (Z:ℝ) := by exact_mod_cast p
  have k : (Z:ℝ) ≤ B := by exact_mod_cast u
  have m : (1:ℝ) ≤ B := by exact_mod_cast w
  have pb : 0 < (B:ℝ) := z.trans_le k
  have b := sub_nonneg.mpr k
  have h := sub_nonneg.mpr m
  have eq := one_star (Z:=1) (l:=d) (by decide) w
  norm_num at eq
  rw [one_star p u,eq,div_add_div,unit,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]
  all_goals positivity


def scheme (r Z H L T m n : ℕ) : Bool :=
  (List.range L).all (fun d => decide (d < H) || doubled (r-1) Z T d) &&
  Flower.table (r-1) (Z+1) L (need r Z 0 (Z+1)) T m n

theorem apply_scheme [Fintype V] (P : Pivot N X r Z H a δ pay)
    (O : Orbit N X C Y F r Z H) (sz : Z+2 ≤ r)
    (ok : scheme r Z H L T m n) :
    Bunch (fromGraph N) Y F C δ 0.75 (unit T) := by
  have b := O.size
  have nz := P.nz
  have u : C.card=r-1 := by omega
  rw [scheme,Bool.and_eq_true,List.all_eq_true] at ok
  by_cases lo : ∀ i ∈ F,L ≤ Gem.holes N C i
  · have k := O.count
    have g := portion P O (Subset.rfl) (Subset.rfl) (by omega) (by omega)
    refine Flower.ticket g k u lo (fun i hi => u ▸ O.large i hi) ?_ ok.2
    unfold need
    change _ ≤ ∑ i ∈ F,Gem.holes N C i
    have t : 2*(r-1)*Z+(0+(Z+1))+1 ≤
        2*(∑ i ∈ F,Gem.holes N C i)+1+(0+(Z+1))^2 := by
      linarith only [O.amount]
    omega
  push Not at lo
  obtain ⟨i,hi,sm⟩ := lo
  have s := ok.1 _ (List.mem_range.mpr sm)
  rw [Bool.or_eq_true,decide_eq_true_eq,← u] at s
  obtain ⟨pd,pl,v,w,q⟩ := doubleStar nz (by omega) (s.resolve_left (O.small _ hi).not_gt) rfl
  apply Sprig.split P O hi rfl pd pl (by omega) _ v w q
  intro j hj ne
  have x := O.pair _ hj _ hi ne
  omega


lemma enough (u : 3*Z+1 ≤ r) (t : A ≤ 100000) (pn : 0 < 100000*Z+A) :
    unit (strictBonus r Z 0 (Z+1) A A) ≤
      Scatter.credit r Z (unit (100000*Z+A)) 0.75 0 := by
  apply (Gem.strict pn).trans
  rify at u t
  unfold floorBonus Scatter.credit
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_div,sub_zero,
    zero_mul,add_zero,mul_one,mul_zero]
  rw [max_eq_right (show (0:ℝ) ≤ Z+1-unit (100000*Z+A) by
    unfold unit;push_cast;linarith),max_eq_right (by unfold unit; push_cast;linarith)]
  exact le_of_eq (by ring)

def solve (r Z H L A m n : ℕ) (pay : Gate) : Bool :=
  decide (0 < H ∧ 3*Z+1 ≤ r ∧ 75000 ≤ A ∧ A ≤ 100000) &&
    scheme r Z H L (100000*Z+A) m n && pay A (strictBonus r Z 0 (Z+1) A A)

lemma closed [Fintype V] (P : Pivot N X r Z H a δ pay)
    (O : Orbit N X C Y F r Z H)
    (st : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : solve r Z H L A m n pay) : False := by
  rw [solve,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ph,sz,u,t⟩,s⟩,g⟩ := ok
  have z := P.nz
  have pn : 0 < 100000*Z+A := by omega
  have po : 0 < unit (100000*Z+A) := div_pos (Nat.cast_pos.mpr pn) (by norm_num)
  have y : (Z:ℝ)+1-unit (100000*Z+A) ≤ 1-0.75 := by
    unfold unit;push_cast;rify at u;linarith
  have e : 0 ≤ ∑ j ∈ C,excess N X r Z j :=
    sum_nonneg fun i hi => excess_nn P.mi _ (O.sub (O.sc hi))
  exact st _ _ g (((apply_scheme P O (by omega) s).prize P O ph po y e).weaken (enough sz t pn))

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H L A m n : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Trial r Z H pay ∧ solve r Z H L A m n pay

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,L,A,m,n,f,v,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h⟩ := cluster P v hx ny
  obtain ⟨i,hi,j⟩ := h.witness
  exact closed P (orbit P h hi j) (P.stop _ (h.sub hi) j) c


lemma plan46 (p : 1 ≤ Z) (q : Z*(Z+3) < 46) : Plan 46 Z (mastGate 46 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2160,460,Or.inl ?_,Almond.test46z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,2063,400,Or.inr ?_,Almond.test46z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1938,321,Or.inr ?_,Almond.test46z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1777,232,Or.inr ?_,Almond.test46z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1479,222,Or.inr ?_,Almond.test46z5,?_⟩ <;> decide +kernel

lemma plan47 (p : 1 ≤ Z) (q : Z*(Z+3) < 47) : Plan 47 Z (mastGate 47 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2121,446,Or.inl ?_,Almond.test47z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,2030,387,Or.inr ?_,Almond.test47z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1902,315,Or.inr ?_,Almond.test47z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1747,228,Or.inr ?_,Almond.test47z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1541,197,Or.inr ?_,Almond.test47z5,?_⟩ <;> decide +kernel

lemma plan48 (p : 1 ≤ Z) (q : Z*(Z+3) < 48) : Plan 48 Z (mastGate 48 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2081,434,Or.inl ?_,Almond.test48z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1991,378,Or.inr ?_,Almond.test48z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1867,308,Or.inr ?_,Almond.test48z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1718,224,Or.inr ?_,Almond.test48z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1557,183,Or.inr ?_,Almond.test48z5,?_⟩ <;> decide +kernel

lemma plan49 (p : 1 ≤ Z) (q : Z*(Z+3) < 49) : Plan 49 Z (mastGate 49 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,2039,424,Or.inl ?_,Almond.test49z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1953,369,Or.inr ?_,Almond.test49z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1833,302,Or.inr ?_,Almond.test49z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1690,220,Or.inr ?_,Almond.test49z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1535,180,Or.inr ?_,Almond.test49z5,?_⟩ <;> decide +kernel

lemma plan50 (p : 1 ≤ Z) (q : Z*(Z+3) < 50) : Plan 50 Z (mastGate 50 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1998,415,Or.inl ?_,Almond.test50z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1915,362,Or.inr ?_,Almond.test50z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1800,296,Or.inr ?_,Almond.test50z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1662,217,Or.inr ?_,Almond.test50z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1513,177,Or.inr ?_,Almond.test50z5,?_⟩ <;> decide +kernel

lemma plan51 (p : 1 ≤ Z) (q : Z*(Z+3) < 51) : Plan 51 Z (mastGate 51 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1959,407,Or.inl ?_,Almond.test51z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1880,355,Or.inr ?_,Almond.test51z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1769,291,Or.inr ?_,Almond.test51z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1636,213,Or.inr ?_,Almond.test51z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1491,175,Or.inr ?_,Almond.test51z5,?_⟩ <;> decide +kernel

lemma plan52 (p : 1 ≤ Z) (q : Z*(Z+3) < 52) : Plan 52 Z (mastGate 52 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1921,398,Or.inl ?_,Almond.test52z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1845,348,Or.inr ?_,Almond.test52z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1738,286,Or.inr ?_,Almond.test52z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1610,210,Or.inr ?_,Almond.test52z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1470,173,Or.inr ?_,Almond.test52z5,?_⟩ <;> decide +kernel

lemma plan53 (p : 1 ≤ Z) (q : Z*(Z+3) < 53) : Plan 53 Z (mastGate 53 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1885,391,Or.inl ?_,Almond.test53z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1812,342,Or.inr ?_,Almond.test53z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1709,280,Or.inr ?_,Almond.test53z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1585,206,Or.inr ?_,Almond.test53z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1450,170,Or.inr ?_,Almond.test53z5,?_⟩ <;> decide +kernel

lemma plan54 (p : 1 ≤ Z) (q : Z*(Z+3) < 54) : Plan 54 Z (mastGate 54 Z) := by
  have u : Z ≤ 5 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1850,383,Or.inl ?_,Almond.test54z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1779,336,Or.inr ?_,Almond.test54z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1680,276,Or.inr ?_,Almond.test54z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1561,202,Or.inr ?_,Almond.test54z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1430,168,Or.inr ?_,Almond.test54z5,?_⟩ <;> decide +kernel

lemma plan55 (p : 1 ≤ Z) (q : Z*(Z+3) < 55) : Plan 55 Z (mastGate 55 Z) := by
  have u : Z ≤ 6 := by nlinarith
  interval_cases Z
  · refine ⟨3,4,75760,1816,376,Or.inl ?_,Almond.test55z1,?_⟩ <;> decide +kernel
  · refine ⟨4,5,75760,1748,329,Or.inr ?_,Almond.test55z2,?_⟩ <;> decide +kernel
  · refine ⟨7,7,75760,1653,271,Or.inr ?_,Almond.test55z3,?_⟩ <;> decide +kernel
  · refine ⟨12,12,75760,1537,200,Or.inr ?_,Almond.test55z4,?_⟩ <;> decide +kernel
  · refine ⟨16,16,75760,1410,166,Or.inr ?_,Almond.test55z5,?_⟩ <;> decide +kernel
  · refine ⟨33,33,75760,1279,100,Or.inr ?_,Almond.test55z6,?_⟩ <;> decide +kernel

lemma checked (hr : 46 ≤ r) (ur : r < 56) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (mastGate r Z) := by
  interval_cases r
  · exact plan46 p q
  · exact plan47 p q
  · exact plan48 p q
  · exact plan49 p q
  · exact plan50 p q
  · exact plan51 p q
  · exact plan52 p q
  · exact plan53 p q
  · exact plan54 p q
  · exact plan55 p q

theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 46 ≤ r) (ur : r < 56) : False := by
  have lo := M.lo
  have rp : (46:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.01428 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤56 by exact_mod_cast ur.le])
  have ud : 46*δ ≤ 1 := by unfold δ; field_simp; linarith
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Gem.first M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem fortySix (r : ℕ) (hr : 46 ≤ r) (ur : r < 56) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Orchid

end
end Packet617

end Bounty
