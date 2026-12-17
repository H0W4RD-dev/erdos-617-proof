import Erdos617.From17

/-! The weighted argument for 17 through 23. -/

namespace Bounty

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Crown
open Forest Arcs Coast Strong
open Glacier (value)

variable {Q T Q' T' z m H M M' e n : ℝ}

def roof (b : ℕ) (δ T : ℝ) : ℝ :=
  δ*(((b:ℝ)+0.117+T)^2-((b:ℝ)+0.117))

def possible (a : ℕ) (δ z Q T e : ℝ) : Prop :=
  e ≤ δ*unit a Q T*z ∨
    (a:ℝ)*e ≤ δ*Forest.phi a δ Q T ∧
    ∀ b : ℕ, 0 < b → b+2 ≤ a →
      ((a:ℝ)-b)*e ≤ δ*(Forest.phi a δ Q T-Forest.phi b δ (roof b δ T) T)

variable (u : Board δ H m T z Q a)
include u

lemma fee (lc : e ≤ δ*unit a Q T*z) :
    (a:ℝ)*e ≤ δ*Forest.phi a δ Q T := by
  have nn := unit_nn a u.nq u.nt
  have k := mul_nonneg u.pd.le (mul_nonneg (show 0 ≤ 2+1.04*δ+T by linarith only [u.pd,u.nt]) u.nt)
  unfold Forest.phi
  linarith only [mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left u.az (mul_nonneg u.pd.le nn),k]

lemma compare (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (h : M' ≤ δ*Forest.phi b δ Q' T') :
    δ*unit a Q T*(Q-Q') < m-(a:ℝ)-M' := by
  have r := unit_inc le nq uq nt lt (lt.trans u.ut)
  have j := mul_le_mul (show 2+1.04*δ+T' ≤ 2+1.04*δ+T by linarith only [lt])
    lt nt (by linarith only [u.nt,u.pd])
  have f := u.fail
  unfold Forest.phi at f h
  linarith only [f,h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r nq) u.pd.le,
    mul_le_mul_of_nonneg_left j u.pd.le]

lemma charge (lc : possible a δ z Q T e) (pb : 0 < b) (le : b+2 ≤ a)
    (nq : 0 ≤ Q') (nt : 0 ≤ T') (lt : T' ≤ T)
    (rq : Q' ≤ roof b δ T) (h : M' ≤ δ*Forest.phi b δ Q' T')
    (ez : e ≤ z) (inc : M' ≤ m-(a:ℝ))
    (q : Q'-M'+((a:ℝ)-b)*(z-e) ≤ Q-(m-(a:ℝ))) :
    ((a:ℝ)-b)*e ≤ m-(a:ℝ)-M' := by
  have n : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast (show b ≤ a by omega))
  rcases lc with g|g
  · have j := compare u (by omega : b ≤ a) nq
      (by linarith only [q,inc,mul_nonneg n (sub_nonneg.mpr ez)]) nt lt h
    have s := unit_nn a u.nq u.nt
    have su : δ*unit a Q T ≤ 1 := by
      obtain ⟨_,i,_,r,_,t⟩ := prices a
      have h' : unit a Q T ≤ 3 := by
        unfold unit
        linarith only [u.uq,u.ut,i,mul_le_mul_of_nonneg_right r u.nq,
          mul_le_mul_of_nonneg_right t u.nt]
      linarith only [mul_le_mul_of_nonneg_left h' u.pd.le,u.ud]
    by_contra! fail
    linarith only [j,mul_le_mul_of_nonneg_left q (mul_nonneg u.pd.le s),
      mul_le_mul_of_nonneg_left g n,mul_le_mul_of_nonneg_right su (sub_nonneg.mpr fail.le)]
  have t := rise u.toSpan (le_refl b) nq rq nt lt (lt.trans u.ut)
  linarith only [h,g.2 b pb le,u.fail,mul_le_mul_of_nonneg_left t u.pd.le]

omit u in
lemma bound {m Q T T' : ℝ} (d : Cutset.Span δ) (pa : 0 < b)
    (nm : (b:ℝ) ≤ m) (um : m ≤ (b:ℝ)+0.117) (nt : 0 ≤ T') (lt : T' ≤ T)
    (pal : Q ≤ δ*((m+T')^2-m)) : Q ≤ roof b δ T := by
  have f : 1 ≤ (b:ℝ) := by exact_mod_cast pa
  have a : 0 ≤ (b:ℝ)+0.117+m+2*T-1 := by linarith only [f,nm,nt,lt]
  unfold roof
  linarith only [pal,mul_nonneg (mul_nonneg d.pd.le (sub_nonneg.mpr um)) a,
    mul_nonneg (mul_nonneg d.pd.le (sub_nonneg.mpr lt))
      (show 0 ≤ 2*m+T+T' by linarith only [f,nm,nt,lt])]


omit u
theorem wide [Fintype V]
    (ih : ∀ b, b < a → Holds δ b)
    (h : System G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (ir : Iris.Bound G X w l δ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (v : State G X w l a δ z) (ne : 0 ≤ e) (ez : e ≤ z)
    (lc : possible a δ z (value G X w a) (lengthCost X w l) e) :
    Wide G X w (1+e) := by
  have safe : Safe G X w l δ a := ⟨v.top,v.start⟩
  have m : (a:ℝ)*e < (∑ i ∈ X,w i)-(a:ℝ) := by
    apply lt_of_le_of_lt _ v.fail
    exact lc.elim (fee v) And.left
  intro I s g
  have sa := h.cap I s g
  have sc := cover_sub G X I
  have n := cap_rest h.cap s g
  have u := drop_set h.pos.nn mi sc sa
  by_contra! hu
  have i : 0 ≤ (I.card:ℝ) := by positivity
  have a' : energy G (X \ cover G X I) w (a-I.card) + (I.card:ℝ)*(z-e) ≤ energy G X w a := by
    linarith only [u,mul_le_mul_of_nonneg_left hu.le
      (show 0 ≤ 1-z by linarith only [v.uz]),mul_nonneg (mul_nonneg v.pz.le ne) i]
  have sum := sum_sdiff (f:=w) sc
  have b := (mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ a by exact_mod_cast sa) ne).trans_lt m
  by_cases he : a = I.card
  · rw [he,tsub_self] at n
    rw [empty_cap n,sum_empty,zero_add] at sum
    rw [he] at b
    linarith only [hu,sum,b]
  have pa : 2 ≤ I.card := by
    by_contra! k
    by_cases kk : I.card=0
    · rw [show I.card=0 by omega,Nat.cast_zero,zero_mul] at hu
      exact hu.not_ge (h.pos.nn.mono sc).sum
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show I.card=1 by omega)
    have a : Strong.cover G X {x} = row G X x := by
      ext j
      simp [Strong.cover,row]
    rw [a,card_singleton,Nat.cast_one,one_mul] at hu
    have y := mi x (s (mem_singleton_self _))
    rw [← row_sum] at y
    linarith only [hu,y,ez]
  have sub := sdiff_subset (s:=X) (t:=cover G X I)
  let U := X \ cover G X I
  let k := a-I.card
  have pk : 0 < k := by unfold k; omega
  have ka : k+2 ≤ a := by unfold k; omega
  have c : (k:ℝ) = (a:ℝ)-I.card := Nat.cast_sub sa
  have t : System G U w l δ k :=
    ⟨h.pos.mono sub,fun _ hj => h.len _ (sub hj),n,h.pal.subset sub⟩
  have d := box_subset box sub h.pos.nn
  have ll := len_mono h.pos.nn h.len sub
  have e' : energy G U w k ≤ energy G X w a := by
    unfold U k
    linarith only [a',mul_nonneg i (sub_nonneg.mpr ez)]
  have lb : (k:ℝ) ≤ ∑ i ∈ U,w i := by
    unfold U
    linarith only [sum,b,hu,c]
  have ub : (∑ i ∈ U,w i)-(k:ℝ) ≤ (∑ i ∈ X,w i)-(a:ℝ) := by
    by_contra! h'
    exact (not_le.mpr v.fail) (restore v.toSpan (by omega) safe v.bm (ih k (by omega)) pk t d
      (gap.mono sub) (ir.mono sub) e' ll h'.le)
  have j := ih k (by omega) t d (gap.mono sub) (ir.mono sub) pk lb (by
    unfold Forest.Safe value at *
    constructor <;> linarith only [safe.1,safe.2,e',ll,ub])
  have nt := len_nonneg t.pos.nn t.len
  have roof' := bound v.toSpan pk lb (by linarith only [ub,v.inc]) nt ll
    (Q:=value G U w k) (by rw [unroll];linarith only [t.test])
  have cash := charge v lc pk ka (core_nn t pk lb) nt ll roof' j ez ub (by
    unfold value U k at *
    rw [c]
    linarith only [a'])
  rw [c] at cash
  unfold U at cash
  linarith only [cash,sum,hu,c]

end Crown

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

namespace Granite
open Game617 Desk Soft Arcs Savings Track

variable {z ρ q j n l₀ S u α t₀ c r₀ : ℝ}

/-- The spread estimate survives subtracting a credit for the missing
mass above z. The residual still pays for a cross term. -/
lemma column (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (qz : D.total ≤ z) (pl : 0 < (∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))
    (np : 0 ≤ ρ)
    (sp : ρ ≤ 1/((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))-1/(1-δ))
    (npay : ρ*(D.total-D.innerMass (part Y t))^2 ≤ D.innerMass (part Y t)) (i : V) :
    deep G Y w t z i + ρ*(holes G (part Y t) D.pay i * holes G (part Y t) D.pay i)
      ≤ holes G (part Y t) (w-D.pay) i := by
  let C := part Y t
  let L := (∑ i ∈ Y\C,w i)-4*D.innerMass C
  let P := holes G C D.pay i
  let J := D.total-D.innerMass C
  have n : 0 ≤ P := sum_nonneg fun _ _ => h.pay_nn _
  have b : P ≤ J := by
    unfold J C
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => h.pay_nn _
  have pL : 0 < L := pl
  have bound : ρ*(P*P) ≤ holes G C (w-D.pay) i := by
    have e : 2*(P/L)*P-(P/L)^2*L-P^2/(1-δ) ≤ holes G C (w-D.pay) i :=
      y (missed G C i) (filter_subset ..) (P/L)
    apply le_trans _ e
    have eq : (P/L)^2*L=P^2/L := by field_simp
    have s : ρ ≤ 1/L-1/(1-δ) := sp
    simp only [div_eq_mul_inv] at eq s ⊢
    linarith only [eq,mul_le_mul_of_nonneg_right s (sq_nonneg P)]
  unfold deep
  rw [front_eq d,← max_add_add_right]
  apply max_le (by rw [zero_add]; exact bound)
  have a : holes G C (main w t) i ≤ holes G C w i :=
    sum_le_sum fun _ hj => main_le d pw (h.sub (mem_filter.mp hj).1)
  have id : holes G C (w-D.pay) i = holes G C w i - P := by
    simp only [P,holes,Pi.sub_apply,sum_sub_distrib]
  change holes G C (main w t) i - z + ρ*(P*P) ≤ holes G C (w-D.pay) i
  have uc : ρ*J^2 ≤ D.innerMass C := npay
  have ad : J+D.innerMass C ≤ z := by unfold J; linarith only [qz]
  linarith only [a,id,b,ad,uc,mul_le_mul_of_nonneg_left (mul_self_le_mul_self n b) np]

lemma extra [Fintype V] (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (qz : D.total ≤ z) (pl : 0 < (∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))
    (np : 0 ≤ ρ)
    (sp : ρ ≤ 1/((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))-1/(1-δ))
    (npay : ρ*(D.total-D.innerMass (part Y t))^2 ≤ D.innerMass (part Y t))
    (nr : 0 ≤ r₀) (ur : r₀ ≤ 3/2) (up : r₀ ≤ 4*ρ*(D.total-D.innerMass (part Y t))) :
    (D.total-D.innerMass (part Y t))^2+D.innerMass (part Y t)^2+
      r₀*(D.total-D.innerMass (part Y t))*D.innerMass (part Y t) +
      2*D.margin Y w (deep G Y w t z) ≤ D.returned G Y+Arcs.gone G Y (w-D.pay) := by
  let C := part Y t
  have b := collect_scaled h np nr ur up
  have n : 0 ≤ Arcs.gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  have pr : D.margin Y w (deep G Y w t z) +
      ρ * (∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i)) ≤
      ∑ i ∈ Y\C,(w-D.pay) i * holes G C (w-D.pay) i := by
    rw [margin,← sum_sdiff h.sub,sum_eq_zero (s:=part Y t) fun i hi => by
      rw [deep_zero d h.cl w (h.total_nn.trans qz) hi,mul_zero],add_zero]
    unfold C
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_left (column h y d pw qz pl np sp npay i)
      (h.residual _ (mem_sdiff.mp hi).1)]
  unfold C at n pr
  linarith only [pr,n,mixed h,tensor_return h,b,gone_increase (G:=G) h.residual h.sub]

structure Info (z q j n l₀ S u : ℝ) : Prop where
  size : j+n=q
  nj : 0 ≤ j
  nn : 0 ≤ n
  row : q ≤ z
  cap : z ≤ 0.202
  sig : 0.94 ≤ S
  cover : j ≤ l₀
  bound : l₀+4*n ≤ 4.001*z
  paid : j^2+n^2 ≤ u
  earn : 0 < l₀ → ∀ ρ, 0 ≤ ρ → ρ ≤ 1/l₀-1/S → ρ*j^2 ≤ n →
    ∀ r : ℝ, 0 ≤ r → r ≤ 3/2 → r ≤ 4*ρ*j → j^2+n^2+r*j*n ≤ u

lemma info [Fintype V] (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (ud : δ ≤ 0.06) (qz : D.total ≤ z) (uz : z ≤ 0.202)
    (sz : (∑ i ∈ Y\part Y t,w i) ≤ 4.001*z) :
    Info z D.total (D.total-D.innerMass (part Y t)) (D.innerMass (part Y t))
      ((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t)) (1-δ)
      (D.returned G Y + Arcs.gone G Y (w-D.pay)-2*D.margin Y w (deep G Y w t z)) := by
  have nn : 0 ≤ D.innerMass (part Y t) := sum_nonneg (h.away_bounds _).1
  have nj : 0 ≤ D.total-D.innerMass (part Y t) := by
    rw [← h.in_clique]
    exact sum_nonneg fun _ _ => h.pay_nn _
  refine ⟨by ring,nj,nn,qz,uz,by linarith only [ud],by linarith only [h.count],
    by linarith only [sz],?_,?_⟩
  · linarith only [Track.paid h d pw qz]
  intro pl p np sp npay r nr ur up
  linarith only [extra h y d pw qz pl np sp npay nr ur up]

namespace Info
variable (g₀ : Info z q j n l₀ S u)
include g₀
lemma split :
    5*q^2 ≤ 6*u ∨
      ∀ t : ℝ, q^2 ≤ u+(2-8*t)*j*n+4*t^2*l₀*n+4*j^2*n/S := by
  have ps : 0 < S := by linarith only [g₀.sig]
  have ls : l₀ ≤ S := by linarith only [g₀.bound,g₀.nn,g₀.cap,g₀.sig]
  have e : q^2=j^2+n^2+2*j*n := by rw [← g₀.size]; ring
  rcases g₀.nj.eq_or_lt with h|pj
  · subst j
    left; linarith only [g₀.paid,e,sq_nonneg n]
  have pl := pj.trans_le g₀.cover
  let ρ := min (1/l₀-1/S) (n/j^2)
  have np : 0 ≤ ρ := le_min (sub_nonneg.mpr (one_div_le_one_div_of_le pl ls))
    (div_nonneg g₀.nn (sq_nonneg j))
  have more := g₀.earn pl ρ np (min_le_left ..)
    ((le_div_iff₀ (pow_pos pj 2)).mp (min_le_right ..))
  rcases le_total (3/2:ℝ) (4*ρ*j) with t|t
  · left;linarith only [more _ (by norm_num) le_rfl t,e,sq_nonneg (j-n),sq_nonneg q]
  have c := more _ (by positivity) t le_rfl
  rcases le_total (n/j^2) (1/l₀-1/S) with h|h
  · left
    rw [show ρ=n/j^2 from min_eq_right h] at c
    have z0 : (n/j^2)*j^2=n := div_mul_cancel₀ _ (pow_ne_zero _ pj.ne')
    linarith only [c,e,congrArg (· * n) z0,sq_nonneg (j-5*n)]
  right
  rw [show ρ=1/l₀-1/S from min_eq_left h] at c
  intro t
  have hh : (8*t*j-4*t^2*l₀)-4*j^2/S ≤ 4*(1/l₀-1/S)*j*j := by
    field_simp
    linarith only [mul_nonneg ps.le (sq_nonneg (j-t*l₀))]
  have g := mul_le_mul_of_nonneg_right hh g₀.nn
  rw [sub_mul,div_mul_eq_mul_div] at g
  linarith only [c,e,g]

lemma correction (r : ℝ) :
    4*j^2*n/S ≤ 0.86*j*((1-2*r)*n+r^2*q) := by
  have nq : 0 ≤ q := by linarith only [g₀.size,g₀.nj,g₀.nn]
  have b : j*n ≤ q*((1-2*r)*n+r^2*q) := by
    linarith only [sq_nonneg (n-r*q),congrArg (· * n) g₀.size]
  have pos : 0 ≤ (1-2*r)*n+r^2*q := by
    rcases nq.eq_or_lt with e|p
    · have z : n=0 := by linarith only [e,g₀.size,g₀.nj,g₀.nn]
      rw [z,← e];ring_nf;exact le_rfl
    exact nonneg_of_mul_nonneg_right ((mul_nonneg g₀.nj g₀.nn).trans b) p
  apply (div_le_iff₀ (by linarith only [g₀.sig] : 0 < S)).mpr
  have t : 4*q ≤ 0.86*S := by linarith only [g₀.row,g₀.cap,g₀.sig]
  linarith only [mul_le_mul_of_nonneg_left b g₀.nj,
    mul_le_mul_of_nonneg_right t (mul_nonneg g₀.nj pos)]

omit g₀ in
lemma quadratic {A B C x y : ℝ} (p : 0 < A) (t : B^2 ≤ 4*A*C) :
    B*x*y ≤ A*x^2 + C*y^2 := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg (2*A*x-B*y),mul_le_mul_of_nonneg_right t (sq_nonneg y)]

def Check (α c t r : ℝ) : Prop :=
  1/6 ≤ c ∧
  0 < c-0.15-0.86*r^2 ∧
  (2-8*t+0.86*(1-2*r-r^2))^2 ≤
    4*(c-0.15-0.86*r^2)*(2-8*t+16*t^2+0.86*(1-2*r)-(4*t^2*α)^2*5/3)

lemma gain (cut : l₀+4*n ≤ α*z) (price : Check α c t₀ r₀) :
    (1-c)*q^2 ≤ u+0.15*(z^2-q^2) := by
  rcases price with ⟨pc,p,d⟩
  have nq : 0 ≤ q := by linarith only [g₀.size,g₀.nj,g₀.nn]
  rcases g₀.split with h|h
  · linarith only [h,mul_le_mul_of_nonneg_right pc (sq_nonneg q),mul_self_le_mul_self nq g₀.row]
  have f := h t₀
  have corr := g₀.correction r₀
  have jp : j = q-n := by linarith only [g₀.size]
  rw [jp] at f corr
  have v := quadratic (x:=q) (y:=n) p d
  have w : 4*t₀^2*α*z*n ≤ 0.15*z^2+(4*t₀^2*α)^2*5/3*n^2 := by
    linarith only [sq_nonneg (0.3*z-4*t₀^2*α*n)]
  linarith only [v,w,f,corr,mul_le_mul_of_nonneg_left cut
    (mul_nonneg (sq_nonneg t₀) g₀.nn)]

lemma gain_all : 0.628*q^2 ≤ u+0.15*(z^2-q^2) := by
  have h := g₀.gain g₀.bound
    (show Check 4.001 0.372 0.213 0.451 by norm_num [Check])
  linarith only [h]

end Info

end Granite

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

namespace Wren
open Infer
variable {a z t e w d T k c s m G L p q x o W γ E P F J h r u B b : ℝ}

def alt (w o : ℝ) := 0.75001-0.5*w+o*(0.24999-0.5*w)
def share (q k t : ℝ) := q*k*(1-t)
def denom (c q k t : ℝ) := c*t + share q k t
def bank (a z e d T c s m G L : ℝ) :=
  (a-1)*(1-s*c)+d*L-d*m*G*T+e*(1+m*z)

def fee (e c k T a z t w d s G x : ℝ) :=
  s*(e*(2*c+T+2*k*x)+a*x*(G*(2*(c*t)+d*(k+T)*x)+(2*c+(k+T)*x)*w))

def profit (a z t e w d T k c s m G L x : ℝ) :=
  (1-d)*G*(bank a z e d T c s m G L+a*(s*x*(2*c-x)+m*z*w))-
    fee e c k T a z t w d s G x

def Works (a z t e w d T k c s m G L p q x o : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ o ∧ o ≤ 1 ∧
  (1-d)*G*(denom c q k t * a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) ≤
    denom c q k t * profit a z t e w d T k c s m G L x

def Table (a z e d T s m G L : ℝ) :=
  0 ≤ s ∧ s ≤ 0.94 ∧ 0 ≤ m ∧
    ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
    ∃ p q x o, Works a z t e w d T (a*z) (1+(1-a)*z) s m G L p q x o

lemma upper (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) (uq : q ≤ 1) :
    denom c q k t * ((r+γ*u-w)-P/(q*k)) ≤ share q k t*(1-w)+B ∧
    r+γ*u-w ≤ 0.75001-0.5*w ∧ r+γ*u-w ≤ 1-w := by
  have cap : r ≤ 1-γ*u := by simpa using h₀.cap
  have a := mul_pos pq pk
  have den : 0 ≤ denom c q k t :=
    add_nonneg (mul_nonneg pc.le nt) (mul_nonneg a.le (sub_nonneg.mpr ut))
  rcases le_total (γ*u) 1 with l|l
  · rw [pw,min_eq_right l,add_sub_cancel_right]
    have d₀ := h₀.test (q*k) c a (by linarith only [kc,mul_le_mul_of_nonneg_right uq pk.le]) le_rfl top
    rw [Packet617.denom,mul_div_cancel_left₀ _ pc.ne'] at d₀
    simp only [zero_mul,add_zero] at d₀
    have g : r ≤ 0.75001 - γ*u/2 := by simpa using h₀.large
    exact ⟨d₀,by linarith only [g],cap⟩
  rw [pw,min_eq_left l]
  refine ⟨?_,by linarith only [cap],by linarith only [cap]⟩
  exact (mul_nonpos_of_nonneg_of_nonpos den (by linarith only [cap,div_nonneg np a.le])).trans
    (by simpa using nb)


lemma blend (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1)
    (p0 : 0 ≤ p) (pq : p ≤ q) (q0 : 0 < q) (q1 : q ≤ 1)
    (o0 : 0 ≤ o) (o1 : o ≤ 1) :
    denom c q k t * (k*(r+γ*u-w)-P) ≤
      denom c q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B := by
  obtain ⟨a,h₁,h₂⟩ := upper pc pk kc top np nb h₀ pw nt ut q0 q1
  have dg : 0 ≤ denom c q k t :=
    add_nonneg (mul_nonneg pc.le nt) (mul_nonneg (mul_pos q0 pk).le (sub_nonneg.mpr ut))
  have g : r+γ*u-w ≤ alt w o := by
    unfold alt
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr o1),
      mul_le_mul_of_nonneg_left h₂ o0]
  have y := mul_le_mul_of_nonneg_left a (mul_nonneg pk.le p0)
  have x : k*p*(P/(q*k)) ≤ P := by
    rw [← mul_div_assoc,div_le_iff₀ (mul_pos q0 pk)]
    linarith only [mul_le_mul_of_nonneg_left pq (mul_nonneg pk.le np)]
  linarith only [y,mul_le_mul_of_nonneg_left x dg,mul_le_mul_of_nonneg_left g
    (mul_nonneg dg (mul_nonneg pk.le (sub_nonneg.mpr (pq.trans q1))))]

lemma pos (pc : 0 < c) (pk : 0 < k) (nt : 0 ≤ t) (ut : t ≤ 1) (q0 : 0 < q) :
    0 < denom c q k t := by
  have hp := mul_pos q0 pk
  rcases nt.eq_or_lt with a|a
  · rw [← a,denom,share,mul_zero,zero_add,sub_zero,mul_one];exact hp
  exact add_pos_of_pos_of_nonneg (mul_pos pc a) (mul_nonneg hp.le (sub_nonneg.mpr ut))

lemma Works.apply (v : Works a z t e w d T k c s m G L p q x o)
    (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1) (ng : 0 ≤ (1-d)*G)
    (nz : 0 ≤ z) (ak : a*z=k) (ze : z*e=B) :
    (1-d)*G*(k*(r+γ*u-w)-P) ≤ z*profit a z t e w d T k c s m G L x := by
  obtain ⟨n,y,a₀,b₀,_,_,e₀,f₀,win⟩ := v
  have b₁ := blend pc pk kc top np nb h₀ pw nt ut n y a₀ b₀ e₀ f₀
  apply le_of_mul_le_mul_left _ (pos pc pk nt ut a₀)
  have h : denom c q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B =
      z*(denom c q k t*a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) := by
    rw [← ak,← ze];ring
  rw [h] at b₁
  linarith only [mul_le_mul_of_nonneg_left win nz,mul_le_mul_of_nonneg_left b₁ ng]


lemma balance (pd : 0 < d) (ud : d < 1) (pg : 0 < G) (ak : a*z=k)
    (cc : 1+(1-a)*z=c) (ze : z*e=d*G*E) :
    (1-d)*G*(d*z*L+(k-z)+d*G*E+
      k*Shell.cost d (d*G) c k T E (s/(1-d)) (m*z) u (c*t) x -
      Shell.bound d (d*G) c k T E (s/(1-d)) (m*z)) =
      z*profit a z t e w d T k c s m G L x -
      k*(d*G*u-w)*(s*x*(2*c+(k+T)*x)-(1-d)*G*m*z) := by
  have he : E = (z*e)/(d*G) := by
    exact (eq_div_iff (mul_pos pd pg).ne').mpr (by rw [ze,mul_comm])
  have ps := sub_pos.mpr ud
  rw [he,← ak,← cc]
  unfold Shell.cost Shell.rate Shell.bound profit bank fee
  field_simp
  ring


theorem Table.claim (v : Table a z e d T s m G L)
    (pd : 0 < d) (ud : d < 1) (pg : 0 < G)
    (wg : 0.94*(2+2*z+T) ≤ (1-d)*G) (nz : 0 ≤ z) (nt : 0 ≤ T)
    (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (ne : 0 ≤ E)
    (ak : a*z=k) (cc : 1+(1-a)*z=c) (ze : z*e=d*G*E) :
    Shell.Claim d z (d*G) c k b T E P F J (d*z*L) (s/(1-d)) (m*z) := by
  obtain ⟨ns,us,nm,v⟩ := v
  have ps := sub_pos.mpr ud
  have ph := mul_pos ps pg
  refine ⟨div_nonneg ns ps.le,mul_nonneg nm nz,?_⟩
  intro u h f r h₀
  let w := min 1 (d*G*u)
  have nw : 0 ≤ w := le_min zero_le_one (mul_nonneg (mul_pos pd pg).le h₀.length)
  let t := f/c
  have pt : 0 ≤ t := div_nonneg h₀.zero pc.le
  have ut : t ≤ 1 := (div_le_one pc).mpr h₀.full
  obtain ⟨p,q,x,o,win⟩ := v t w pt ut nw (min_le_left _ _)
  rw [ak,cc] at win
  have nx := win.2.2.2.2.1
  have ux := win.2.2.2.2.2.1
  have ft : f=c*t := (mul_div_cancel₀ f pc.ne').symm
  rw [ft] at h₀ ⊢
  have key := win.apply pc pk kc top np (mul_nonneg (mul_pos pd pg).le ne) h₀ rfl
    pt ut ph.le nz ak ze
  have eq := balance (s:=s) (m:=m) (t:=t) (L:=L) (x:=x) (u:=u) (w:=w) (T:=T) pd ud pg ak cc ze
  have ac : c+k=1+z := by linarith only [cc,ak]
  have cap : s*x*(2*c+(k+T)*x)-(1-d)*G*m*z ≤ (1-d)*G := by
    have l : s*x ≤ 0.94 := by linarith only [us,mul_le_mul_of_nonneg_left ux ns]
    have u : 2*c+(k+T)*x ≤ 2+2*z+T := by
      linarith only [ac,pk,mul_le_mul_of_nonneg_left ux (add_nonneg pk.le nt)]
    linarith only [wg,mul_le_mul l u (by positivity) (by norm_num),
      mul_nonneg (mul_nonneg ph.le nm) nz]
  refine ⟨x,nx,ux,?_⟩
  apply le_of_mul_le_mul_left _ ph
  linarith only [key,eq,mul_le_mul_of_nonneg_left cap
    (mul_nonneg pk.le (sub_nonneg.mpr (show w ≤ d*G*u from min_le_right _ _)))]

end Wren

end
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section


def skip0 (Reg : ℕ) (B : Block 7) : Bool :=
  let b := 57
  let a0 := IntWord.const 0
  let a1 := IntWord.const 513
  let a2 := IntWord.const 3
  let a3 := IntWord.const Reg
  let a4 := IntWord.const 1
  let a5 := a3.times a4
  let a6 := a2.times (IntWord.const 100000)
  let a7 := a6.plus a5
  let a8 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a9 := a7.times a8
  let a10 := a1.times (IntWord.const 20000000)
  let a11 := a10.bump b 2
  let a12 := a11.minus a9
  let a13 := IntWord.const 153
  let a14 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a15 := a13.times a14
  let a16 := a12.bump b 1
  let a17 := a15.times (IntWord.const 1000)
  let a18 := a17.bump b 2
  let a19 := a16.minus a18
  let a20 := a0.times (IntWord.const 10000000000)
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a22.minus a19
  let a24 := IntWord.const 1
  let a25 := a23.times (IntWord.const 10000)
  let a26 := a24.bump b 2
  let a27 := a26.bump b 1
  let a28 := a25.minus a27
  IntWord.pass b 4 a28

lemma skip0_ok (Reg : ℕ) : Proves 7 100000 (skip0 Reg) (fun u => 0 ≤ 0-(1.026-(3+↑(Reg)*0.00001)*u 1-1.53*u 6)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![4,2,2,2,2,2,1]
  let b := 57
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := p2.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := hr 1
  have p9 := p7.mul p8
  have p10 := p1.scale 20000000
  have p11 := p10.lift 1
  have p12 := p11.sub p9 (by decide +kernel)
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p14 := hr 6
  have p15 := p13.mul p14
  have p16 := p12.lift 6
  have p17 := p15.scale 1000
  have p18 := p17.lift 1
  have p19 := p16.sub p18 (by decide +kernel)
  have p20 := p0.scale 10000000000
  have p21 := p20.lift 1
  have p22 := p21.lift 6
  have p23 := p22.sub p19 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p25 := p23.scale 10000
  have p26 := p24.lift 1
  have p27 := p26.lift 6
  have p28 := p25.sub p27 (by decide +kernel)
  refine p28.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip1 (Reg : ℕ) (B : Block 7) : Bool :=
  let b := 85
  let a0 := IntWord.const 0
  let a1 := IntWord.const 1
  let a2 := IntWord.const Reg
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 100000)
  let a6 := a5.minus a4
  let a7 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a8 := IntWord.const 3117
  let a9 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a10 := a8.times (IntWord.const 100)
  let a11 := a10.bump b 1
  let a12 := a11.plus a9
  let a13 := a12.times a12
  let a14 := a8.times (IntWord.const 10000000)
  let a15 := a14.bump b 1
  let a16 := a15.bump b 1
  let a17 := a13.minus a16
  let a18 := a7.times a17
  let a19 := IntWord.const 3
  let a20 := IntWord.aff b 6 (B 1).1 (B 1).2
  let a21 := a19.times a20
  let a22 := a18.bump b 6
  let a23 := a21.times (IntWord.const 10000000000)
  let a24 := a23.bump b 3
  let a25 := a24.bump b 1
  let a26 := a25.bump b 1
  let a27 := a22.minus a26
  let a28 := a6.times a27
  let a29 := a0.times (IntWord.const 100000000000000000000)
  let a30 := a29.bump b 6
  let a31 := a30.bump b 3
  let a32 := a31.bump b 1
  let a33 := a32.bump b 1
  let a34 := a33.minus a28
  let a35 := IntWord.const 1
  let a36 := a35.times (IntWord.const 1000000)
  let a37 := a36.bump b 6
  let a38 := a37.bump b 3
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a34.minus a40
  IntWord.pass b 12 a41

lemma skip1_ok (Reg : ℕ) : Proves 7 100000 (skip1 Reg) (fun u => 0 ≤ 0-(1-↑(Reg)*0.00001)*(u 5*((3.117+u 6)*(3.117+u 6)-3.117)-3*u 1)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![12,6,6,6,6,3,1]
  let b := 85
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.scale 100000
  have p6 := p5.sub p4 (by decide +kernel)
  have p7 := hr 5
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 3117 1000 3.117 (by norm_num)
  have p9 := hr 6
  have p10 := p8.scale 100
  have p11 := p10.lift 6
  have p12 := p11.add p9 (by decide +kernel)
  have p13 := p12.mul p12
  have p14 := p8.scale 10000000
  have p15 := p14.lift 6
  have p16 := p15.lift 6
  have p17 := p13.sub p16 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p20 := hr 1
  have p21 := p19.mul p20
  have p22 := p18.lift 1
  have p23 := p21.scale 10000000000
  have p24 := p23.lift 5
  have p25 := p24.lift 6
  have p26 := p25.lift 6
  have p27 := p22.sub p26 (by decide +kernel)
  have p28 := p6.mul p27
  have p29 := p0.scale 100000000000000000000
  have p30 := p29.lift 1
  have p31 := p30.lift 5
  have p32 := p31.lift 6
  have p33 := p32.lift 6
  have p34 := p33.sub p28 (by decide +kernel)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p36 := p35.scale 1000000
  have p37 := p36.lift 1
  have p38 := p37.lift 5
  have p39 := p38.lift 6
  have p40 := p39.lift 6
  have p41 := p34.sub p40 (by decide +kernel)
  refine p41.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip2 (B : Block 7) : Bool :=
  let b := 53
  let a0 := IntWord.const 0
  let a1 := IntWord.const 1
  let a2 := IntWord.const 24999
  let a3 := IntWord.aff b 2 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 10000000000)
  let a6 := a5.bump b 2
  let a7 := a6.minus a4
  let a8 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a9 := a7.bump b 1
  let a10 := a8.times (IntWord.const 100000)
  let a11 := a10.bump b 2
  let a12 := a9.minus a11
  let a13 := a0.times (IntWord.const 10000000000)
  let a14 := a13.bump b 2
  let a15 := a14.bump b 1
  let a16 := a15.minus a12
  let a17 := IntWord.const 1
  let a18 := a16.times (IntWord.const 10000)
  let a19 := a17.bump b 2
  let a20 := a19.bump b 1
  let a21 := a18.minus a20
  IntWord.pass b 4 a21

lemma skip2_ok : Proves 7 100000 skip2 (fun u => 0 ≤ 0-(1-0.24999*u 0-u 3)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![2,2,2,1,1,1,1]
  let b := 53
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 10000000000
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := hr 3
  have p9 := p7.lift 3
  have p10 := p8.scale 100000
  have p11 := p10.lift 0
  have p12 := p9.sub p11 (by decide +kernel)
  have p13 := p0.scale 10000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 3
  have p16 := p15.sub p12 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p18 := p16.scale 10000
  have p19 := p17.lift 0
  have p20 := p19.lift 3
  have p21 := p18.sub p20 (by decide +kernel)
  refine p21.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip3 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 86
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a2 := IntWord.const 2
  let a3 := IntWord.const 26
  let a4 := a3.times a1
  let a5 := a2.times (IntWord.const 2500000)
  let a6 := a5.bump b 3
  let a7 := a6.plus a4
  let a8 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a9 := a7.bump b 1
  let a10 := a8.times (IntWord.const 25)
  let a11 := a10.bump b 3
  let a12 := a9.plus a11
  let a13 := IntWord.const Gz
  let a14 := IntWord.const 1
  let a15 := a13.times a14
  let a16 := IntWord.aff b 18 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a12.times (IntWord.const 4000)
  let a19 := a18.bump b 18
  let a20 := a17.bump b 3
  let a21 := a20.bump b 1
  let a22 := a19.plus a21
  let a23 := a1.times a22
  let a24 := a23.times a8
  let a25 := IntWord.aff b 9 (B 3).1 (B 3).2
  let a26 := a16.times a25
  let a27 := a24.bump b 9
  let a28 := a26.times (IntWord.const 10000000000)
  let a29 := a28.bump b 3
  let a30 := a29.bump b 3
  let a31 := a30.bump b 1
  let a32 := a31.bump b 1
  let a33 := a27.minus a32
  let a34 := a0.times (IntWord.const 100000000000000000000)
  let a35 := a34.bump b 18
  let a36 := a35.bump b 9
  let a37 := a36.bump b 3
  let a38 := a37.bump b 3
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a40.minus a33
  let a42 := IntWord.const 1
  let a43 := a42.times (IntWord.const 1000000)
  let a44 := a43.bump b 18
  let a45 := a44.bump b 9
  let a46 := a45.bump b 3
  let a47 := a46.bump b 3
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a41.minus a49
  IntWord.pass b 36 a50

lemma skip3_ok (Gz : ℕ) : Proves 7 100000 (skip3 Gz) (fun u => 0 ≤ 0-(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6-u 1*u 3)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![36,18,18,9,9,3,1]
  let b := 86
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 5
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p4 := p3.mul p1
  have p5 := p2.scale 2500000
  have p6 := p5.lift 5
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := hr 6
  have p9 := p7.lift 6
  have p10 := p8.scale 25
  have p11 := p10.lift 5
  have p12 := p9.add p11 (by decide +kernel)
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p15 := p13.mul p14
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p12.scale 4000
  have p19 := p18.lift 1
  have p20 := p17.lift 5
  have p21 := p20.lift 6
  have p22 := p19.add p21 (by decide +kernel)
  have p23 := p1.mul p22
  have p24 := p23.mul p8
  have p25 := hr 3
  have p26 := p16.mul p25
  have p27 := p24.lift 3
  have p28 := p26.scale 10000000000
  have p29 := p28.lift 5
  have p30 := p29.lift 5
  have p31 := p30.lift 6
  have p32 := p31.lift 6
  have p33 := p27.sub p32 (by decide +kernel)
  have p34 := p0.scale 100000000000000000000
  have p35 := p34.lift 1
  have p36 := p35.lift 3
  have p37 := p36.lift 5
  have p38 := p37.lift 5
  have p39 := p38.lift 6
  have p40 := p39.lift 6
  have p41 := p40.sub p33 (by decide +kernel)
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p43 := p42.scale 1000000
  have p44 := p43.lift 1
  have p45 := p44.lift 3
  have p46 := p45.lift 5
  have p47 := p46.lift 5
  have p48 := p47.lift 6
  have p49 := p48.lift 6
  have p50 := p41.sub p49 (by decide +kernel)
  refine p50.yes (m:=36) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip4 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 108
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a2 := IntWord.aff b 8 (B 3).1 (B 3).2
  let a3 := a1.times a2
  let a4 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a4
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 2
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 2
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := a18.times a1
  let a20 := a15.times (IntWord.const 4000)
  let a21 := a20.bump b 16
  let a22 := a19.bump b 2
  let a23 := a22.bump b 1
  let a24 := a21.plus a23
  let a25 := a4.times a24
  let a26 := IntWord.const 1
  let a27 := IntWord.aff b 48 (B 0).1 (B 0).2
  let a28 := a26.times (IntWord.const 100000)
  let a29 := a28.bump b 48
  let a30 := a29.minus a27
  let a31 := a30.times a1
  let a32 := a4.times (IntWord.const 100000)
  let a33 := a32.bump b 48
  let a34 := a33.bump b 16
  let a35 := a31.bump b 2
  let a36 := a34.plus a35
  let a37 := a25.times a36
  let a38 := a3.times (IntWord.const 1000000000000000)
  let a39 := a38.bump b 48
  let a40 := a39.bump b 16
  let a41 := a40.bump b 2
  let a42 := a41.bump b 2
  let a43 := a42.bump b 2
  let a44 := a43.bump b 1
  let a45 := a37.bump b 8
  let a46 := a44.minus a45
  let a47 := a0.times (IntWord.const 10000000000000000000000000)
  let a48 := a47.bump b 48
  let a49 := a48.bump b 16
  let a50 := a49.bump b 16
  let a51 := a50.bump b 8
  let a52 := a51.bump b 2
  let a53 := a52.bump b 2
  let a54 := a53.bump b 2
  let a55 := a54.bump b 1
  let a56 := a55.minus a46
  let a57 := IntWord.const 1
  let a58 := a57.times (IntWord.const 100000000000)
  let a59 := a58.bump b 48
  let a60 := a59.bump b 16
  let a61 := a60.bump b 16
  let a62 := a61.bump b 8
  let a63 := a62.bump b 2
  let a64 := a63.bump b 2
  let a65 := a64.bump b 2
  let a66 := a65.bump b 1
  let a67 := a56.minus a66
  IntWord.pass b 96 a67

lemma skip4_ok (Gz : ℕ) : Proves 7 100000 (skip4 Gz) (fun u => 0 ≤ 0-(u 1*u 3-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(u 5+(1-u 0)*u 1))-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![48,16,16,8,8,2,1]
  let b := 108
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 1
  have p2 := hr 3
  have p3 := p1.mul p2
  have p4 := hr 5
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p4
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := p18.mul p1
  have p20 := p15.scale 4000
  have p21 := p20.lift 1
  have p22 := p19.lift 5
  have p23 := p22.lift 6
  have p24 := p21.add p23 (by decide +kernel)
  have p25 := p4.mul p24
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p27 := hr 0
  have p28 := p26.scale 100000
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p1
  have p32 := p4.scale 100000
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p31.lift 5
  have p36 := p34.add p35 (by decide +kernel)
  have p37 := p25.mul p36
  have p38 := p3.scale 1000000000000000
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p40.lift 5
  have p42 := p41.lift 5
  have p43 := p42.lift 5
  have p44 := p43.lift 6
  have p45 := p37.lift 3
  have p46 := p44.sub p45 (by decide +kernel)
  have p47 := p0.scale 10000000000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 1
  have p51 := p50.lift 3
  have p52 := p51.lift 5
  have p53 := p52.lift 5
  have p54 := p53.lift 5
  have p55 := p54.lift 6
  have p56 := p55.sub p46 (by decide +kernel)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p58 := p57.scale 100000000000
  have p59 := p58.lift 0
  have p60 := p59.lift 1
  have p61 := p60.lift 1
  have p62 := p61.lift 3
  have p63 := p62.lift 5
  have p64 := p63.lift 5
  have p65 := p64.lift 5
  have p66 := p65.lift 6
  have p67 := p56.sub p66 (by decide +kernel)
  refine p67.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def skip5 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 66
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a2 := IntWord.const 26
  let a3 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a4 := a2.times a3
  let a5 := IntWord.const 2
  let a6 := a5.times (IntWord.const 2500000)
  let a7 := a6.bump b 2
  let a8 := a4.plus a7
  let a9 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a10 := a8.bump b 1
  let a11 := a9.times (IntWord.const 25)
  let a12 := a11.bump b 2
  let a13 := a10.plus a12
  let a14 := a1.times a13
  let a15 := a7.plus a4
  let a16 := a15.bump b 1
  let a17 := a16.plus a12
  let a18 := IntWord.const Gz
  let a19 := IntWord.const 1
  let a20 := a18.times a19
  let a21 := IntWord.aff b 8 (B 1).1 (B 1).2
  let a22 := a20.times a21
  let a23 := a17.times (IntWord.const 4000)
  let a24 := a23.bump b 8
  let a25 := a22.bump b 2
  let a26 := a25.bump b 1
  let a27 := a24.plus a26
  let a28 := IntWord.const 1
  let a29 := IntWord.aff b 16 (B 0).1 (B 0).2
  let a30 := a28.times (IntWord.const 100000)
  let a31 := a30.bump b 16
  let a32 := a31.minus a29
  let a33 := a27.times a32
  let a34 := a14.times (IntWord.const 4000)
  let a35 := a34.bump b 16
  let a36 := a35.bump b 8
  let a37 := a33.bump b 4
  let a38 := a36.minus a37
  let a39 := a0.times (IntWord.const 1000000000000000)
  let a40 := a39.bump b 16
  let a41 := a40.bump b 8
  let a42 := a41.bump b 4
  let a43 := a42.bump b 2
  let a44 := a43.bump b 1
  let a45 := a44.minus a38
  let a46 := IntWord.const 1
  let a47 := a46.times (IntWord.const 10)
  let a48 := a47.bump b 16
  let a49 := a48.bump b 8
  let a50 := a49.bump b 4
  let a51 := a50.bump b 2
  let a52 := a51.bump b 1
  let a53 := a45.minus a52
  IntWord.pass b 32 a53

lemma skip5_ok (Gz : ℕ) : Proves 7 100000 (skip5 Gz) (fun u => 0 ≤ 0-(u 3*(1.04*u 5+2+u 6)-(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![16,8,8,4,4,2,1]
  let b := 66
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p3 := hr 5
  have p4 := p2.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := p5.scale 2500000
  have p7 := p6.lift 5
  have p8 := p4.add p7 (by decide +kernel)
  have p9 := hr 6
  have p10 := p8.lift 6
  have p11 := p9.scale 25
  have p12 := p11.lift 5
  have p13 := p10.add p12 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := p7.add p4 (by decide +kernel)
  have p16 := p15.lift 6
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p20 := p18.mul p19
  have p21 := hr 1
  have p22 := p20.mul p21
  have p23 := p17.scale 4000
  have p24 := p23.lift 1
  have p25 := p22.lift 5
  have p26 := p25.lift 6
  have p27 := p24.add p26 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p29 := hr 0
  have p30 := p28.scale 100000
  have p31 := p30.lift 0
  have p32 := p31.sub p29 (by decide +kernel)
  have p33 := p27.mul p32
  have p34 := p14.scale 4000
  have p35 := p34.lift 0
  have p36 := p35.lift 1
  have p37 := p33.lift 3
  have p38 := p36.sub p37 (by decide +kernel)
  have p39 := p0.scale 1000000000000000
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p41.lift 3
  have p43 := p42.lift 5
  have p44 := p43.lift 6
  have p45 := p44.sub p38 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p47 := p46.scale 10
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 3
  have p51 := p50.lift 5
  have p52 := p51.lift 6
  have p53 := p45.sub p52 (by decide +kernel)
  refine p53.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _


def wing (Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8 : ℕ) (B : Block 7) : Bool :=
  let b := 277
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 5).1 (B 5).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a1
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 4
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 4
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := IntWord.aff b 360 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a15.times (IntWord.const 4000)
  let a22 := a21.bump b 360
  let a23 := a20.bump b 4
  let a24 := a23.bump b 1
  let a25 := a22.plus a24
  let a26 := a4.times a25
  let a27 := IntWord.aff b 1440 (B 0).1 (B 0).2
  let a28 := a2.bump b 1440
  let a29 := a28.minus a27
  let a30 := a29.times a19
  let a31 := a0.times (IntWord.const 10000000000)
  let a32 := a31.bump b 1440
  let a33 := a32.bump b 360
  let a34 := a33.plus a30
  let a35 := IntWord.aff b 120 (B 2).1 (B 2).2
  let a36 := a34.times a35
  let a37 := IntWord.const q0
  let a38 := a37.times a17
  let a39 := a27.times a19
  let a40 := a38.times a39
  let a41 := a2.bump b 120
  let a42 := a41.minus a35
  let a43 := a40.times a42
  let a44 := a36.times (IntWord.const 100000)
  let a45 := a44.plus a43
  let a46 := a27.minus a28
  let a47 := IntWord.const S0
  let a48 := a47.times a17
  let a49 := a48.times a34
  let a50 := a0.times (IntWord.const 1000000000000000)
  let a51 := a50.bump b 1440
  let a52 := a51.bump b 360
  let a53 := a52.minus a49
  let a54 := a46.times a53
  let a55 := IntWord.const P0
  let a56 := a55.times a17
  let a57 := IntWord.const PT
  let a58 := a57.times a17
  let a59 := a58.times a11
  let a60 := a56.times (IntWord.const 100000)
  let a61 := a60.bump b 1
  let a62 := a61.plus a59
  let a63 := IntWord.const PZ
  let a64 := a63.times a17
  let a65 := a64.times a19
  let a66 := a62.bump b 360
  let a67 := a65.bump b 1
  let a68 := a66.plus a67
  let a69 := a1.times a68
  let a70 := a54.bump b 4
  let a71 := a70.bump b 1
  let a72 := a69.times (IntWord.const 100000)
  let a73 := a72.bump b 1440
  let a74 := a73.bump b 1440
  let a75 := a71.plus a74
  let a76 := IntWord.const M0
  let a77 := a76.times a17
  let a78 := IntWord.const M1
  let a79 := a78.times a17
  let a80 := IntWord.aff b 40 (B 3).1 (B 3).2
  let a81 := a79.times a80
  let a82 := a77.times (IntWord.const 100000)
  let a83 := a82.bump b 40
  let a84 := a83.plus a81
  let a85 := a1.times a84
  let a86 := a85.times a25
  let a87 := a86.times a11
  let a88 := a75.times (IntWord.const 10000000000)
  let a89 := a88.bump b 40
  let a90 := a89.bump b 4
  let a91 := a90.bump b 1
  let a92 := a87.bump b 1440
  let a93 := a92.bump b 1440
  let a94 := a91.minus a93
  let a95 := a84.times a19
  let a96 := a50.bump b 360
  let a97 := a96.bump b 40
  let a98 := a97.plus a95
  let a99 := a80.times a98
  let a100 := a94.bump b 40
  let a101 := a99.times (IntWord.const 10000000000)
  let a102 := a101.bump b 1440
  let a103 := a102.bump b 1440
  let a104 := a103.bump b 4
  let a105 := a104.bump b 4
  let a106 := a105.bump b 1
  let a107 := a106.bump b 1
  let a108 := a100.plus a107
  let a109 := IntWord.const l0
  let a110 := a109.times a17
  let a111 := a48.times a110
  let a112 := a5.times a34
  let a113 := a110.times (IntWord.const 100000)
  let a114 := a113.bump b 1440
  let a115 := a114.bump b 360
  let a116 := a112.minus a115
  let a117 := a111.times a116
  let a118 := IntWord.aff b 20 (B 4).1 (B 4).2
  let a119 := a95.times a118
  let a120 := a117.bump b 40
  let a121 := a120.bump b 20
  let a122 := a119.bump b 1440
  let a123 := a121.plus a122
  let a124 := IntWord.const Pval
  let a125 := a124.times a17
  let a126 := a2.minus a125
  let a127 := IntWord.const 75001
  let a128 := IntWord.const 1
  let a129 := a128.times a118
  let a130 := a127.times (IntWord.const 2)
  let a131 := a130.bump b 20
  let a132 := a131.minus a129
  let a133 := IntWord.const o0
  let a134 := a133.times a17
  let a135 := IntWord.const 24999
  let a136 := a135.times (IntWord.const 2)
  let a137 := a136.bump b 20
  let a138 := a137.minus a129
  let a139 := a134.times a138
  let a140 := a132.times (IntWord.const 100000)
  let a141 := a140.plus a139
  let a142 := a126.times a141
  let a143 := a142.times (IntWord.const 50000)
  let a144 := a143.bump b 1440
  let a145 := a144.bump b 360
  let a146 := a145.bump b 40
  let a147 := a123.minus a146
  let a148 := a27.times a147
  let a149 := a108.bump b 20
  let a150 := a148.times (IntWord.const 100000)
  let a151 := a150.bump b 40
  let a152 := a151.bump b 4
  let a153 := a152.bump b 4
  let a154 := a153.bump b 1
  let a155 := a154.bump b 1
  let a156 := a149.plus a155
  let a157 := a45.times a156
  let a158 := a27.times a125
  let a159 := a158.times a43
  let a160 := a2.bump b 20
  let a161 := a160.minus a118
  let a162 := a159.times a161
  let a163 := a162.times (IntWord.const 1000000000000000)
  let a164 := a163.bump b 1440
  let a165 := a164.bump b 360
  let a166 := a165.bump b 40
  let a167 := a166.bump b 40
  let a168 := a167.bump b 4
  let a169 := a168.bump b 4
  let a170 := a169.bump b 1
  let a171 := a170.bump b 1
  let a172 := a157.minus a171
  let a173 := a125.times a39
  let a174 := a173.times a80
  let a175 := a174.times (IntWord.const 1000000000000000000000000000000)
  let a176 := a175.bump b 1440
  let a177 := a176.bump b 1440
  let a178 := a177.bump b 360
  let a179 := a178.bump b 120
  let a180 := a179.bump b 40
  let a181 := a180.bump b 20
  let a182 := a181.bump b 4
  let a183 := a182.bump b 4
  let a184 := a183.bump b 1
  let a185 := a184.bump b 1
  let a186 := a172.minus a185
  let a187 := a26.times a186
  let a188 := a112.bump b 1
  let a189 := a11.times (IntWord.const 100000)
  let a190 := a189.bump b 1440
  let a191 := a190.bump b 360
  let a192 := a188.plus a191
  let a193 := a5.times a39
  let a194 := a193.times a110
  let a195 := a192.times (IntWord.const 100000)
  let a196 := a194.bump b 1
  let a197 := a195.plus a196
  let a198 := a80.times a197
  let a199 := a27.times a110
  let a200 := a5.times a36
  let a201 := a39.bump b 1
  let a202 := a201.plus a191
  let a203 := a1.times a202
  let a204 := a203.times a110
  let a205 := a200.times (IntWord.const 100000)
  let a206 := a205.bump b 4
  let a207 := a206.bump b 1
  let a208 := a204.bump b 120
  let a209 := a207.plus a208
  let a210 := a25.times a209
  let a211 := a202.times a110
  let a212 := a112.times (IntWord.const 100000)
  let a213 := a212.bump b 1
  let a214 := a213.plus a211
  let a215 := a214.times a118
  let a216 := a210.bump b 20
  let a217 := a215.times (IntWord.const 10000000000)
  let a218 := a217.bump b 360
  let a219 := a218.bump b 120
  let a220 := a219.bump b 4
  let a221 := a220.bump b 4
  let a222 := a221.bump b 1
  let a223 := a216.plus a222
  let a224 := a199.times a223
  let a225 := a198.times (IntWord.const 100000000000000000000)
  let a226 := a225.bump b 1440
  let a227 := a226.bump b 360
  let a228 := a227.bump b 120
  let a229 := a228.bump b 20
  let a230 := a229.bump b 4
  let a231 := a230.bump b 4
  let a232 := a231.bump b 1
  let a233 := a224.bump b 40
  let a234 := a232.plus a233
  let a235 := a48.times a234
  let a236 := IntWord.const I0
  let a237 := a236.times a17
  let a238 := a135.times a27
  let a239 := a32.minus a238
  let a240 := a239.bump b 40
  let a241 := a80.times (IntWord.const 100000)
  let a242 := a241.bump b 1440
  let a243 := a240.minus a242
  let a244 := a237.times a243
  let a245 := IntWord.const I1
  let a246 := a245.times a17
  let a247 := a1.times a25
  let a248 := a247.times a11
  let a249 := a19.times a80
  let a250 := a248.bump b 40
  let a251 := a249.times (IntWord.const 10000000000)
  let a252 := a251.bump b 4
  let a253 := a252.bump b 4
  let a254 := a253.bump b 1
  let a255 := a254.bump b 1
  let a256 := a250.minus a255
  let a257 := a246.times a256
  let a258 := a244.times (IntWord.const 10000000000)
  let a259 := a258.bump b 360
  let a260 := a259.bump b 4
  let a261 := a260.bump b 4
  let a262 := a261.bump b 1
  let a263 := a262.bump b 1
  let a264 := a257.bump b 1440
  let a265 := a263.plus a264
  let a266 := IntWord.const I2
  let a267 := a266.times a17
  let a268 := a1.times (IntWord.const 100000)
  let a269 := a268.bump b 1440
  let a270 := a269.bump b 360
  let a271 := a30.bump b 4
  let a272 := a270.plus a271
  let a273 := a247.times a272
  let a274 := a249.times (IntWord.const 1000000000000000)
  let a275 := a274.bump b 1440
  let a276 := a275.bump b 360
  let a277 := a276.bump b 4
  let a278 := a277.bump b 4
  let a279 := a278.bump b 4
  let a280 := a279.bump b 1
  let a281 := a273.bump b 40
  let a282 := a280.minus a281
  let a283 := a267.times a282
  let a284 := a265.times (IntWord.const 100000)
  let a285 := a284.bump b 360
  let a286 := a285.bump b 4
  let a287 := a283.bump b 1
  let a288 := a286.plus a287
  let a289 := IntWord.const I3
  let a290 := a289.times a17
  let a291 := a7.plus a9
  let a292 := a291.bump b 1
  let a293 := a292.plus a14
  let a294 := a80.times a293
  let a295 := a25.times a29
  let a296 := a294.times (IntWord.const 4000)
  let a297 := a296.bump b 1440
  let a298 := a297.bump b 360
  let a299 := a295.bump b 40
  let a300 := a298.minus a299
  let a301 := a290.times a300
  let a302 := a301.times (IntWord.const 10000000000)
  let a303 := a302.bump b 360
  let a304 := a303.bump b 4
  let a305 := a304.bump b 4
  let a306 := a305.bump b 1
  let a307 := a288.plus a306
  let a308 := IntWord.const I4
  let a309 := a308.times a17
  let a310 := a247.times a291
  let a311 := a19.times (IntWord.const 25000000000000000)
  let a312 := a311.bump b 4
  let a313 := a312.bump b 4
  let a314 := a313.bump b 4
  let a315 := a314.bump b 1
  let a316 := a310.plus a315
  let a317 := a80.times a316
  let a318 := a247.times a25
  let a319 := a318.times a29
  let a320 := a317.times (IntWord.const 4000)
  let a321 := a320.bump b 1440
  let a322 := a321.bump b 360
  let a323 := a322.bump b 1
  let a324 := a319.bump b 40
  let a325 := a323.minus a324
  let a326 := a309.times a325
  let a327 := a307.times (IntWord.const 100000)
  let a328 := a327.plus a326
  let a329 := IntWord.const I5
  let a330 := a329.times a17
  let a331 := IntWord.const 513
  let a332 := IntWord.const 3
  let a333 := IntWord.const Reg
  let a334 := a333.times a17
  let a335 := a332.times (IntWord.const 100000)
  let a336 := a335.plus a334
  let a337 := a336.times a19
  let a338 := a331.times (IntWord.const 20000000)
  let a339 := a338.bump b 360
  let a340 := a339.minus a337
  let a341 := IntWord.const 153
  let a342 := a341.times a11
  let a343 := a340.bump b 1
  let a344 := a342.times (IntWord.const 1000)
  let a345 := a344.bump b 360
  let a346 := a343.minus a345
  let a347 := a330.times a346
  let a348 := a347.times (IntWord.const 100000000000000000000)
  let a349 := a348.bump b 1440
  let a350 := a349.bump b 360
  let a351 := a350.bump b 40
  let a352 := a351.bump b 4
  let a353 := a352.bump b 4
  let a354 := a353.bump b 4
  let a355 := a354.bump b 1
  let a356 := a328.plus a355
  let a357 := IntWord.const I6
  let a358 := a357.times a17
  let a359 := a2.minus a334
  let a360 := IntWord.const 3117
  let a361 := a360.times (IntWord.const 100)
  let a362 := a361.bump b 1
  let a363 := a362.plus a11
  let a364 := a363.times a363
  let a365 := a360.times (IntWord.const 10000000)
  let a366 := a365.bump b 1
  let a367 := a366.bump b 1
  let a368 := a364.minus a367
  let a369 := a1.times a368
  let a370 := a332.times a19
  let a371 := a369.bump b 360
  let a372 := a370.times (IntWord.const 10000000000)
  let a373 := a372.bump b 4
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a371.minus a375
  let a377 := a359.times a376
  let a378 := a358.times a377
  let a379 := a378.times (IntWord.const 10000000000)
  let a380 := a379.bump b 1440
  let a381 := a380.bump b 360
  let a382 := a381.bump b 40
  let a383 := a382.bump b 4
  let a384 := a383.bump b 4
  let a385 := a356.plus a384
  let a386 := IntWord.const I7
  let a387 := a386.times a17
  let a388 := a334.times a26
  let a389 := a388.times a1
  let a390 := IntWord.const 5
  let a391 := a390.times a19
  let a392 := a331.times (IntWord.const 200)
  let a393 := a392.bump b 360
  let a394 := a393.minus a391
  let a395 := a394.times (IntWord.const 100)
  let a396 := a395.bump b 1
  let a397 := a342.bump b 360
  let a398 := a396.minus a397
  let a399 := a389.times a398
  let a400 := a387.times a399
  let a401 := a385.times (IntWord.const 100)
  let a402 := a400.bump b 1440
  let a403 := a402.bump b 40
  let a404 := a401.plus a403
  let a405 := IntWord.const I8
  let a406 := a405.times a17
  let a407 := IntWord.const 253
  let a408 := a407.times a1
  let a409 := a395.bump b 4
  let a410 := a408.bump b 360
  let a411 := a409.minus a410
  let a412 := a389.times a411
  let a413 := a406.times a412
  let a414 := a404.bump b 4
  let a415 := a413.bump b 1440
  let a416 := a415.bump b 40
  let a417 := a416.bump b 1
  let a418 := a414.plus a417
  let a419 := a235.bump b 4
  let a420 := a419.bump b 4
  let a421 := a418.times (IntWord.const 100000000)
  let a422 := a421.bump b 1440
  let a423 := a422.bump b 120
  let a424 := a423.bump b 20
  let a425 := a420.plus a424
  let a426 := a45.times a425
  let a427 := a187.bump b 120
  let a428 := a426.bump b 40
  let a429 := a428.bump b 1
  let a430 := a427.minus a429
  IntWord.pass b 5760 a430

lemma wing_ok (Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8 : ℕ) : Proves 7 100000 (wing Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8) (fun u => 0 ≤ (1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(((1+(1-u 0)*u 1)*u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*((u 0-1)*(1-↑(S0)*0.00001*(1+(1-u 0)*u 1))+u 5*(↑(P0)*0.00001+↑(PT)*0.00001*u 6+↑(PZ)*0.00001*u 1)-u 5*(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6+u 3*(1+(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*u 1)+u 0*(↑(S0)*0.00001*(↑(l0)*0.00001)*(2*(1+(1-u 0)*u 1)-↑(l0)*0.00001)+(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*u 1*u 4-(1-↑(Pval)*0.00001)*(0.75001-0.5*u 4+↑(o0)*0.00001*(0.24999-0.5*u 4))))-u 0*(↑(Pval)*0.00001)*(↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(1-u 4)-↑(Pval)*0.00001*(u 0*u 1)*u 3)-((1+(1-u 0)*u 1)*u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(↑(S0)*0.00001*(u 3*(2*(1+(1-u 0)*u 1)+u 6+2*(u 0*u 1)*(↑(l0)*0.00001))+u 0*(↑(l0)*0.00001)*((2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2*((1+(1-u 0)*u 1)*u 2)+u 5*(u 0*u 1+u 6)*(↑(l0)*0.00001))+(2*(1+(1-u 0)*u 1)+(u 0*u 1+u 6)*(↑(l0)*0.00001))*u 4))+(↑(I0)*0.00001*(1-0.24999*u 0-u 3)+↑(I1)*0.00001*(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6-u 1*u 3)+↑(I2)*0.00001*(u 1*u 3-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(u 5+(1-u 0)*u 1))+↑(I3)*0.00001*(u 3*(1.04*u 5+2+u 6)-(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))+↑(I4)*0.00001*(u 3*(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1.04*u 5+2)+u 1)-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))+↑(I5)*0.00001*(1.026-(3+↑(Reg)*0.00001)*u 1-1.53*u 6)+↑(I6)*0.00001*((1-↑(Reg)*0.00001)*(u 5*((3.117+u 6)*(3.117+u 6)-3.117)-3*u 1))+↑(I7)*0.00001*(↑(Reg)*0.00001*((1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1))*u 5*(1.026-5*u 1-1.53*u 6))+↑(I8)*0.00001*(↑(Reg)*0.00001*((1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1))*u 5*(1.026-5*u 1-2.53*u 5))))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![1440,360,120,40,20,4,1]
  let b := 277
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 5
  have p2 := p0.scale 100000
  have p3 := p2.lift 5
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p1
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p15.scale 4000
  have p22 := p21.lift 1
  have p23 := p20.lift 5
  have p24 := p23.lift 6
  have p25 := p22.add p24 (by decide +kernel)
  have p26 := p4.mul p25
  have p27 := hr 0
  have p28 := p2.lift 0
  have p29 := p28.sub p27 (by decide +kernel)
  have p30 := p29.mul p19
  have p31 := p0.scale 10000000000
  have p32 := p31.lift 0
  have p33 := p32.lift 1
  have p34 := p33.add p30 (by decide +kernel)
  have p35 := hr 2
  have p36 := p34.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) q0 1 (↑q0) (by simp)
  have p38 := p37.mul p17
  have p39 := p27.mul p19
  have p40 := p38.mul p39
  have p41 := p2.lift 2
  have p42 := p41.sub p35 (by decide +kernel)
  have p43 := p40.mul p42
  have p44 := p36.scale 100000
  have p45 := p44.add p43 (by decide +kernel)
  have p46 := p27.sub p28 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) S0 1 (↑S0) (by simp)
  have p48 := p47.mul p17
  have p49 := p48.mul p34
  have p50 := p0.scale 1000000000000000
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p46.mul p53
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) P0 1 (↑P0) (by simp)
  have p56 := p55.mul p17
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) PT 1 (↑PT) (by simp)
  have p58 := p57.mul p17
  have p59 := p58.mul p11
  have p60 := p56.scale 100000
  have p61 := p60.lift 6
  have p62 := p61.add p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) PZ 1 (↑PZ) (by simp)
  have p64 := p63.mul p17
  have p65 := p64.mul p19
  have p66 := p62.lift 1
  have p67 := p65.lift 6
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p1.mul p68
  have p70 := p54.lift 5
  have p71 := p70.lift 6
  have p72 := p69.scale 100000
  have p73 := p72.lift 0
  have p74 := p73.lift 0
  have p75 := p71.add p74 (by decide +kernel)
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p77 := p76.mul p17
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) M1 1 (↑M1) (by simp)
  have p79 := p78.mul p17
  have p80 := hr 3
  have p81 := p79.mul p80
  have p82 := p77.scale 100000
  have p83 := p82.lift 3
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p1.mul p84
  have p86 := p85.mul p25
  have p87 := p86.mul p11
  have p88 := p75.scale 10000000000
  have p89 := p88.lift 3
  have p90 := p89.lift 5
  have p91 := p90.lift 6
  have p92 := p87.lift 0
  have p93 := p92.lift 0
  have p94 := p91.sub p93 (by decide +kernel)
  have p95 := p84.mul p19
  have p96 := p50.lift 1
  have p97 := p96.lift 3
  have p98 := p97.add p95 (by decide +kernel)
  have p99 := p80.mul p98
  have p100 := p94.lift 3
  have p101 := p99.scale 10000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 5
  have p105 := p104.lift 5
  have p106 := p105.lift 6
  have p107 := p106.lift 6
  have p108 := p100.add p107 (by decide +kernel)
  have p109 := QR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p110 := p109.mul p17
  have p111 := p48.mul p110
  have p112 := p5.mul p34
  have p113 := p110.scale 100000
  have p114 := p113.lift 0
  have p115 := p114.lift 1
  have p116 := p112.sub p115 (by decide +kernel)
  have p117 := p111.mul p116
  have p118 := hr 4
  have p119 := p95.mul p118
  have p120 := p117.lift 3
  have p121 := p120.lift 4
  have p122 := p119.lift 0
  have p123 := p121.add p122 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) Pval 1 (↑Pval) (by simp)
  have p125 := p124.mul p17
  have p126 := p2.sub p125 (by decide +kernel)
  have p127 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p129 := p128.mul p118
  have p130 := p127.scale 2
  have p131 := p130.lift 4
  have p132 := p131.sub p129 (by decide +kernel)
  have p133 := QR.atom (x:=t) (s:=s) (b:=b) o0 1 (↑o0) (by simp)
  have p134 := p133.mul p17
  have p135 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p136 := p135.scale 2
  have p137 := p136.lift 4
  have p138 := p137.sub p129 (by decide +kernel)
  have p139 := p134.mul p138
  have p140 := p132.scale 100000
  have p141 := p140.add p139 (by decide +kernel)
  have p142 := p126.mul p141
  have p143 := p142.scale 50000
  have p144 := p143.lift 0
  have p145 := p144.lift 1
  have p146 := p145.lift 3
  have p147 := p123.sub p146 (by decide +kernel)
  have p148 := p27.mul p147
  have p149 := p108.lift 4
  have p150 := p148.scale 100000
  have p151 := p150.lift 3
  have p152 := p151.lift 5
  have p153 := p152.lift 5
  have p154 := p153.lift 6
  have p155 := p154.lift 6
  have p156 := p149.add p155 (by decide +kernel)
  have p157 := p45.mul p156
  have p158 := p27.mul p125
  have p159 := p158.mul p43
  have p160 := p2.lift 4
  have p161 := p160.sub p118 (by decide +kernel)
  have p162 := p159.mul p161
  have p163 := p162.scale 1000000000000000
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 3
  have p167 := p166.lift 3
  have p168 := p167.lift 5
  have p169 := p168.lift 5
  have p170 := p169.lift 6
  have p171 := p170.lift 6
  have p172 := p157.sub p171 (by decide +kernel)
  have p173 := p125.mul p39
  have p174 := p173.mul p80
  have p175 := p174.scale 1000000000000000000000000000000
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.lift 3
  have p181 := p180.lift 4
  have p182 := p181.lift 5
  have p183 := p182.lift 5
  have p184 := p183.lift 6
  have p185 := p184.lift 6
  have p186 := p172.sub p185 (by decide +kernel)
  have p187 := p26.mul p186
  have p188 := p112.lift 6
  have p189 := p11.scale 100000
  have p190 := p189.lift 0
  have p191 := p190.lift 1
  have p192 := p188.add p191 (by decide +kernel)
  have p193 := p5.mul p39
  have p194 := p193.mul p110
  have p195 := p192.scale 100000
  have p196 := p194.lift 6
  have p197 := p195.add p196 (by decide +kernel)
  have p198 := p80.mul p197
  have p199 := p27.mul p110
  have p200 := p5.mul p36
  have p201 := p39.lift 6
  have p202 := p201.add p191 (by decide +kernel)
  have p203 := p1.mul p202
  have p204 := p203.mul p110
  have p205 := p200.scale 100000
  have p206 := p205.lift 5
  have p207 := p206.lift 6
  have p208 := p204.lift 2
  have p209 := p207.add p208 (by decide +kernel)
  have p210 := p25.mul p209
  have p211 := p202.mul p110
  have p212 := p112.scale 100000
  have p213 := p212.lift 6
  have p214 := p213.add p211 (by decide +kernel)
  have p215 := p214.mul p118
  have p216 := p210.lift 4
  have p217 := p215.scale 10000000000
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 5
  have p221 := p220.lift 5
  have p222 := p221.lift 6
  have p223 := p216.add p222 (by decide +kernel)
  have p224 := p199.mul p223
  have p225 := p198.scale 100000000000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 4
  have p230 := p229.lift 5
  have p231 := p230.lift 5
  have p232 := p231.lift 6
  have p233 := p224.lift 3
  have p234 := p232.add p233 (by decide +kernel)
  have p235 := p48.mul p234
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) I0 1 (↑I0) (by simp)
  have p237 := p236.mul p17
  have p238 := p135.mul p27
  have p239 := p32.sub p238 (by decide +kernel)
  have p240 := p239.lift 3
  have p241 := p80.scale 100000
  have p242 := p241.lift 0
  have p243 := p240.sub p242 (by decide +kernel)
  have p244 := p237.mul p243
  have p245 := QR.atom (x:=t) (s:=s) (b:=b) I1 1 (↑I1) (by simp)
  have p246 := p245.mul p17
  have p247 := p1.mul p25
  have p248 := p247.mul p11
  have p249 := p19.mul p80
  have p250 := p248.lift 3
  have p251 := p249.scale 10000000000
  have p252 := p251.lift 5
  have p253 := p252.lift 5
  have p254 := p253.lift 6
  have p255 := p254.lift 6
  have p256 := p250.sub p255 (by decide +kernel)
  have p257 := p246.mul p256
  have p258 := p244.scale 10000000000
  have p259 := p258.lift 1
  have p260 := p259.lift 5
  have p261 := p260.lift 5
  have p262 := p261.lift 6
  have p263 := p262.lift 6
  have p264 := p257.lift 0
  have p265 := p263.add p264 (by decide +kernel)
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) I2 1 (↑I2) (by simp)
  have p267 := p266.mul p17
  have p268 := p1.scale 100000
  have p269 := p268.lift 0
  have p270 := p269.lift 1
  have p271 := p30.lift 5
  have p272 := p270.add p271 (by decide +kernel)
  have p273 := p247.mul p272
  have p274 := p249.scale 1000000000000000
  have p275 := p274.lift 0
  have p276 := p275.lift 1
  have p277 := p276.lift 5
  have p278 := p277.lift 5
  have p279 := p278.lift 5
  have p280 := p279.lift 6
  have p281 := p273.lift 3
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p267.mul p282
  have p284 := p265.scale 100000
  have p285 := p284.lift 1
  have p286 := p285.lift 5
  have p287 := p283.lift 6
  have p288 := p286.add p287 (by decide +kernel)
  have p289 := QR.atom (x:=t) (s:=s) (b:=b) I3 1 (↑I3) (by simp)
  have p290 := p289.mul p17
  have p291 := p7.add p9 (by decide +kernel)
  have p292 := p291.lift 6
  have p293 := p292.add p14 (by decide +kernel)
  have p294 := p80.mul p293
  have p295 := p25.mul p29
  have p296 := p294.scale 4000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p295.lift 3
  have p300 := p298.sub p299 (by decide +kernel)
  have p301 := p290.mul p300
  have p302 := p301.scale 10000000000
  have p303 := p302.lift 1
  have p304 := p303.lift 5
  have p305 := p304.lift 5
  have p306 := p305.lift 6
  have p307 := p288.add p306 (by decide +kernel)
  have p308 := QR.atom (x:=t) (s:=s) (b:=b) I4 1 (↑I4) (by simp)
  have p309 := p308.mul p17
  have p310 := p247.mul p291
  have p311 := p19.scale 25000000000000000
  have p312 := p311.lift 5
  have p313 := p312.lift 5
  have p314 := p313.lift 5
  have p315 := p314.lift 6
  have p316 := p310.add p315 (by decide +kernel)
  have p317 := p80.mul p316
  have p318 := p247.mul p25
  have p319 := p318.mul p29
  have p320 := p317.scale 4000
  have p321 := p320.lift 0
  have p322 := p321.lift 1
  have p323 := p322.lift 6
  have p324 := p319.lift 3
  have p325 := p323.sub p324 (by decide +kernel)
  have p326 := p309.mul p325
  have p327 := p307.scale 100000
  have p328 := p327.add p326 (by decide +kernel)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) I5 1 (↑I5) (by simp)
  have p330 := p329.mul p17
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p332 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p333 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p334 := p333.mul p17
  have p335 := p332.scale 100000
  have p336 := p335.add p334 (by decide +kernel)
  have p337 := p336.mul p19
  have p338 := p331.scale 20000000
  have p339 := p338.lift 1
  have p340 := p339.sub p337 (by decide +kernel)
  have p341 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p342 := p341.mul p11
  have p343 := p340.lift 6
  have p344 := p342.scale 1000
  have p345 := p344.lift 1
  have p346 := p343.sub p345 (by decide +kernel)
  have p347 := p330.mul p346
  have p348 := p347.scale 100000000000000000000
  have p349 := p348.lift 0
  have p350 := p349.lift 1
  have p351 := p350.lift 3
  have p352 := p351.lift 5
  have p353 := p352.lift 5
  have p354 := p353.lift 5
  have p355 := p354.lift 6
  have p356 := p328.add p355 (by decide +kernel)
  have p357 := QR.atom (x:=t) (s:=s) (b:=b) I6 1 (↑I6) (by simp)
  have p358 := p357.mul p17
  have p359 := p2.sub p334 (by decide +kernel)
  have p360 := QR.atom (x:=t) (s:=s) (b:=b) 3117 1000 3.117 (by norm_num)
  have p361 := p360.scale 100
  have p362 := p361.lift 6
  have p363 := p362.add p11 (by decide +kernel)
  have p364 := p363.mul p363
  have p365 := p360.scale 10000000
  have p366 := p365.lift 6
  have p367 := p366.lift 6
  have p368 := p364.sub p367 (by decide +kernel)
  have p369 := p1.mul p368
  have p370 := p332.mul p19
  have p371 := p369.lift 1
  have p372 := p370.scale 10000000000
  have p373 := p372.lift 5
  have p374 := p373.lift 6
  have p375 := p374.lift 6
  have p376 := p371.sub p375 (by decide +kernel)
  have p377 := p359.mul p376
  have p378 := p358.mul p377
  have p379 := p378.scale 10000000000
  have p380 := p379.lift 0
  have p381 := p380.lift 1
  have p382 := p381.lift 3
  have p383 := p382.lift 5
  have p384 := p383.lift 5
  have p385 := p356.add p384 (by decide +kernel)
  have p386 := QR.atom (x:=t) (s:=s) (b:=b) I7 1 (↑I7) (by simp)
  have p387 := p386.mul p17
  have p388 := p334.mul p26
  have p389 := p388.mul p1
  have p390 := QR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p391 := p390.mul p19
  have p392 := p331.scale 200
  have p393 := p392.lift 1
  have p394 := p393.sub p391 (by decide +kernel)
  have p395 := p394.scale 100
  have p396 := p395.lift 6
  have p397 := p342.lift 1
  have p398 := p396.sub p397 (by decide +kernel)
  have p399 := p389.mul p398
  have p400 := p387.mul p399
  have p401 := p385.scale 100
  have p402 := p400.lift 0
  have p403 := p402.lift 3
  have p404 := p401.add p403 (by decide +kernel)
  have p405 := QR.atom (x:=t) (s:=s) (b:=b) I8 1 (↑I8) (by simp)
  have p406 := p405.mul p17
  have p407 := QR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p408 := p407.mul p1
  have p409 := p395.lift 5
  have p410 := p408.lift 1
  have p411 := p409.sub p410 (by decide +kernel)
  have p412 := p389.mul p411
  have p413 := p406.mul p412
  have p414 := p404.lift 5
  have p415 := p413.lift 0
  have p416 := p415.lift 3
  have p417 := p416.lift 6
  have p418 := p414.add p417 (by decide +kernel)
  have p419 := p235.lift 5
  have p420 := p419.lift 5
  have p421 := p418.scale 100000000
  have p422 := p421.lift 0
  have p423 := p422.lift 2
  have p424 := p423.lift 4
  have p425 := p420.add p424 (by decide +kernel)
  have p426 := p45.mul p425
  have p427 := p187.lift 2
  have p428 := p426.lift 3
  have p429 := p428.lift 6
  have p430 := p427.sub p429 (by decide +kernel)
  refine p430.yes (m:=5760) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1440) rfl ?_
  refine Grid.next (n:=360) rfl ?_
  refine Grid.next (n:=120) rfl ?_
  refine Grid.next (n:=40) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  S0 : ℕ
  M0 : ℕ
  M1 : ℕ
  Gz : ℕ
  P0 : ℕ
  PT : ℕ
  PZ : ℕ
  Reg : ℕ

structure Move where
  Pval : ℕ
  q0 : ℕ
  l0 : ℕ
  o0 : ℕ
  I0 : ℕ
  I1 : ℕ
  I2 : ℕ
  I3 : ℕ
  I4 : ℕ
  I5 : ℕ
  I6 : ℕ
  I7 : ℕ
  I8 : ℕ

def move (n : ℕ) : Move :=
  ⟨n &&& 1048575,(n >>> 20) &&& 1048575,(n >>> 40) &&& 1048575,(n >>> 60) &&& 1048575,(n >>> 80) &&& 1048575,(n >>> 100) &&& 1048575,(n >>> 120) &&& 1048575,(n >>> 140) &&& 1048575,(n >>> 160) &&& 1048575,(n >>> 180) &&& 1048575,(n >>> 200) &&& 1048575,(n >>> 220) &&& 1048575,(n >>> 240) &&& 1048575⟩

def allowed (v : Move) : Bool :=
  decide (v.Pval ≤ v.q0 ∧ 0 < v.q0 ∧ v.q0 ≤ 100000 ∧ v.l0 ≤ 100000 ∧ v.o0 ≤ 100000 ∧
    v.I7 + v.I8 ≤ 156000)

def check (c : Rule) (B : Block 7) (n : ℕ) : Bool :=
  if n=0 then skip0 c.Reg B else
  if n=1 then skip1 c.Reg B else
  if n=2 then skip2 B else
  if n=3 then skip3 c.Gz B else
  if n=4 then skip4 c.Gz B else
  if n=5 then skip5 c.Gz B else
  let v := move n
  allowed v && wing c.Gz v.q0 c.S0 c.P0 c.PT c.PZ c.M0 c.M1 v.l0 v.Pval v.o0 v.I0 v.I1 v.I2 v.I3 v.I4 v.I5 c.Reg v.I6 v.I7 v.I8 B

end
end Wren.Lynx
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

namespace Wren.Lynx
open Bits
variable {a z t e w d T k c s m G L L₀ p q x o u : ℝ}

def real (n : ℕ) : ℝ := ↑n*0.00001

lemma nn (n : ℕ) : 0 ≤ real n := by unfold real;positivity

structure Dues (a z e d T G u L₀ L : ℝ) : Prop where
  affordable : 0 ≤ 1-0.24999*a-e
  total : 0 ≤ d*G*T-z*e
  least : 0 ≤ z*e-d*G*(d+(1-a)*z)
  linear : 0 ≤ e*(1.04*d+2+T)-G*(1-a)
  square : 0 ≤ e*(d*G*(1.04*d+2)+z)-d*G*G*(1-a)
  budget : 0 ≤ 1.026-(3+u)*z-1.53*T
  early : 0 ≤ (1-u)*(d*((3.117+T)*(3.117+T)-3.117)-3*z)
  late : ∀ i j : ℝ, 0 ≤ i → 0 ≤ j → i+j ≤ 1.56 →
    0 ≤ (1-d)*G*d*(L-L₀)+i*(u*((1-d)*G)*d*(1.026-5*z-1.53*T))+
      j*(u*((1-d)*G)*d*(1.026-5*z-2.53*d))

def tax (v : Move) (a z e d T G u : ℝ) :=
  real v.I0*(1-0.24999*a-e)+real v.I1*(d*G*T-z*e)+
  real v.I2*(z*e-d*G*(d+(1-a)*z))+real v.I3*(e*(1.04*d+2+T)-G*(1-a))+
  real v.I4*(e*(d*G*(1.04*d+2)+z)-d*G*G*(1-a))+
  real v.I5*(1.026-(3+u)*z-1.53*T)+real v.I6*((1-u)*(d*((3.117+T)*(3.117+T)-3.117)-3*z))+
  real v.I7*(u*((1-d)*G)*d*(1.026-5*z-1.53*T))+
  real v.I8*(u*((1-d)*G)*d*(1.026-5*z-2.53*d))

lemma Dues.good (h : Dues a z e d T G u L₀ L) (v : Move) (ok : allowed v = true) :
    0 ≤ (1-d)*G*d*(L-L₀)+tax v a z e d T G u := by
  obtain ⟨_,_,_,_,_,b⟩ := of_decide_eq_true ok
  have ub : real v.I7+real v.I8 ≤ 1.56 := by
    have z : (v.I7:ℝ)+v.I8 ≤ 156000 := by exact_mod_cast b
    unfold real
    linarith only [z]
  have h₀ := h.late _ _ (nn _) (nn _) ub
  unfold tax
  linarith only [h₀,mul_nonneg (nn v.I0) h.affordable,mul_nonneg (nn v.I1) h.total,
    mul_nonneg (nn v.I2) h.least,mul_nonneg (nn v.I3) h.linear,mul_nonneg (nn v.I4) h.square,
    mul_nonneg (nn v.I5) h.budget,mul_nonneg (nn v.I6) h.early]


def Sheet (a z t e w d T k c s m G u L₀ : ℝ) (v : Move) : Prop :=
  let p := real v.Pval
  let q := real v.q0
  let x := real v.l0
  let o := real v.o0
  0 ≤ (1-d)*G*(denom c q k t * (bank a z e d T c s m G L₀ +
    a*(s*x*(2*c-x)+m*z*w-(1-p)*alt w o))-a*p*share q k t*(1-w)-p*k*e) -
    denom c q k t*(fee e c k T a z t w d s G x+tax v a z e d T G u)

lemma Sheet.works {v : Move} (h : Sheet a z t e w d T k c s m G u L₀ v)
    (r : Dues a z e d T G u L₀ L) (ok : allowed v = true)
    (nk : 0 ≤ k) (nc : 0 ≤ c) (nt : 0 ≤ t) (ut : t ≤ 1) :
    Works a z t e w d T k c s m G L (real v.Pval) (real v.q0) (real v.l0) (real v.o0) := by
  obtain ⟨pq,nq,uq,ux,uo,_⟩ := of_decide_eq_true ok
  have top (i : ℕ) (p : i ≤ 100000) : real i ≤ 1 := by
    have z : (i:ℝ) ≤ 100000 := by exact_mod_cast p
    unfold real
    linarith only [z]
  have n : 0 < real v.q0 := by unfold real; positivity
  refine ⟨nn _,mul_le_mul_of_nonneg_right (by exact_mod_cast pq) (by norm_num : (0:ℝ) ≤ 0.00001),
    n,top _ uq,nn _,top _ ux,nn _,top _ uo,?_⟩
  have nd : 0 ≤ denom c (real v.q0) k t :=
    add_nonneg (mul_nonneg nc nt) (mul_nonneg (mul_nonneg n.le nk) (sub_nonneg.mpr ut))
  dsimp only [Sheet] at h
  unfold profit
  have eq : bank a z e d T c s m G L = bank a z e d T c s m G L₀+d*(L-L₀) := by
    unfold bank
    ring
  rw [eq]
  linarith only [h,mul_nonneg nd (r.good v ok)]

def Rule.factor (b : Rule) (z d T : ℝ) := 2+1.04*d+T+real b.Gz*z
def Rule.base (b : Rule) (z T : ℝ) := real b.P0+real b.PT*T+real b.PZ*z
def Rule.charge (b : Rule) (e : ℝ) := real b.M0+real b.M1*e

lemma read (b : Rule) (v : Move) (y : Fin 7 → ℝ) (B : Block 7)
    (h : Inside 100000 B y)
    (ok : wing b.Gz v.q0 b.S0 b.P0 b.PT b.PZ b.M0 b.M1 v.l0 v.Pval v.o0 v.I0 v.I1 v.I2
      v.I3 v.I4 v.I5 b.Reg v.I6 v.I7 v.I8 B = true) :
    Sheet (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 0*y 1) (1+(1-y 0)*y 1)
      (real b.S0) (b.charge (y 3)) (b.factor (y 1) (y 5) (y 6)) (real b.Reg) (b.base (y 1) (y 6)) v :=
  wing_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y B h ok


def Ready (b : Rule) (L : ℝ) (y : Fin 7 → ℝ) : Prop :=
  Dues (y 0) (y 1) (y 3) (y 5) (y 6) (b.factor (y 1) (y 5) (y 6))
    (real b.Reg) (b.base (y 1) (y 6)) L →
  0 ≤ y 0*y 1 → 0 ≤ 1+(1-y 0)*y 1 → 0 ≤ y 2 → y 2 ≤ 1 →
  ∃ p q x o, Works (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
    (y 0*y 1) (1+(1-y 0)*y 1) (real b.S0) (b.charge (y 3))
    (b.factor (y 1) (y 5) (y 6)) L p q x o

lemma reject {x : ℝ} (h : 0 ≤ x) (e : 0 ≤ 0-x-0.00000000000001) : False := by
  linarith

theorem sound (b : Rule) (L : ℝ) (y : Fin 7 → ℝ) (B : Block 7) (n : ℕ)
    (h : Inside 100000 B y) (ok : check b B n = true) : Ready b L y := by
  intro r nk nc nt ut
  unfold check at ok
  split at ok
  · exact (reject r.budget (skip0_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.early (skip1_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.affordable (skip2_ok y B h ok)).elim
  split at ok
  · exact (reject r.total (skip3_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.least (skip4_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.linear (skip5_ok _ y B h ok)).elim
  obtain ⟨v₀,v₁⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,_,_,_,(read b (move n) y B h v₁).works r v₀ nk nc nt ut⟩

theorem use_tree (b : Rule) (B : Block 7) (tree : Tree 7)
    (valid : tree.run (check b) B = true)
    (hs : b.S0 ≤ 94000) (ne : 0 ≤ e)
    (cover : ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,e,w,d,T])
    (r : Dues a z e d T (b.factor z d T) (real b.Reg) (b.base z T) L)
    (nk : 0 ≤ a*z) (nc : 0 ≤ 1+(1-a)*z) :
    Table a z e d T (real b.S0) (b.charge e) (b.factor z d T) L := by
  have t₀ : (b.S0:ℝ) ≤ 94000 := by exact_mod_cast hs
  refine ⟨nn _,by unfold real; linarith only [t₀],add_nonneg (nn _) (mul_nonneg (nn _) ne),?_⟩
  intro t w nt ut nw uw
  have p : Ready b L ![a,z,t,e,w,d,T] :=
    Tree.good (P:=Ready b L) (sound b L) _ (cover t w nt ut nw uw) valid
  exact p r nk nc nt ut

end Wren.Lynx

end
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section

def lynx0Rule : Rule := ⟨0x156f8,0x2904,0x88b8,0x57e40,0x7724,0x11558,0,0⟩

def lynx0Box : Block 7 := ![(0,0x17ed0),(0,0x4394),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]

def lynx0LBox : Block 7 := Tree.lower lynx0Box 2 0xc350

def lynx0LLBox : Block 7 := Tree.lower lynx0LBox 2 0x61a8

def lynx0LLLBox : Block 7 := Tree.lower lynx0LLBox 2 0x30d4

def lynx0LLLLBox : Block 7 := Tree.lower lynx0LLLBox 2 0x186a

def lynx0LLLLLBox : Block 7 := Tree.lower lynx0LLLLBox 1 0x21ca

def lynx0LLLLLLBox : Block 7 := Tree.lower lynx0LLLLLBox 4 0xc350

def lynx0LLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLBox 2 0xc35

def lynx0LLLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLBox 3 0xc350

def lynx0LLLLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLBox 0 0xbf68
def lynx0LLLLLLLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c31180000000000071aa11d28186a000ac2)
theorem lynx0LLLLLLLLLRun : lynx0LLLLLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLBox 0 0xbf68

def lynx0LLLLLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHBox 2 0x61a

def lynx0LLLLLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLBox 6 0x830e

def lynx0LLLLLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLBox 2 781
def lynx0LLLLLLLLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x11c93c1a00000000000014ca08e940c350001bb856e7186ee30000001a0a88e940c3500026f04c854fbca1c3be0000005d1423a5030d40009bc0013c00c350802b400830ef32133f2a8000000000000000a9ec0c350001b40004f0030d42d2a78018b9da74400000000000bfac474a061a8000ac038d200000081d000000053b111d28186a000000098a21c6f0150e800000152a4474a061a8000ac000278004394b0c4630c4630c46000000000001d794474a061a8001378002e00186a10093001061de6428ec81009070000000000153d8186a0002c10009e0061a8503f7011f1c1)
theorem lynx0LLLLLLLLHLLLRun : lynx0LLLLLLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLBox 2 781

def lynx0LLLLLLLLHLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHBox 0 0x11f1c

def lynx0LLLLLLLLHLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLBox 4 0x61a8
def lynx0LLLLLLLLHLLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x121b02bdd00000000000000000000153d8186a0000000e200fcb000000000000000000000a9ec0c350012788005680087296188c6188c000000000000000000000a9ec0c35005ba18005c0030d4269a4000000650c00000000002a7b030d400000012cb800000000000000000000a9ec0c350012b20004f00087295c4acc3118000005f45d000000000015d8f186a00da15000b70061a84024b0041877)
theorem lynx0LLLLLLLLHLLHLLRun : lynx0LLLLLLLLHLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLBox 4 0x61a8

def lynx0LLLLLLLLHLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHBox 6 0x4187

def lynx0LLLLLLLLHLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLBox 3 0x61a8
def lynx0LLLLLLLLHLLHLHLLTree : Tree 7 :=
  (.leaf 0x4eb8ac3118000005b0b700000000001368c186a010d9e)
theorem lynx0LLLLLLLLHLLHLHLLRun : lynx0LLLLLLLLHLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLBox 3 0x61a8

def lynx0LLLLLLLLHLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHBox 1 0x10e5

def lynx0LLLLLLLLHLLHLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLBox 5 0x13fb

def lynx0LLLLLLLLHLLHLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLBox 0 0xef42

def lynx0LLLLLLLLHLLHLHLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLBox 4 0x927c
def lynx0LLLLLLLLHLLHLHLHLLLLTree : Tree 7 :=
  (Bits.readTree 2 0x90dc000000000000000000004da3061a800a16023060000008cae00000000001368c186a002b630c3118c311800000c311800000000001368c186a00cd63000b800927c401820020c37)
theorem lynx0LLLLLLLLHLLHLHLHLLLLRun : lynx0LLLLLLLLHLLHLHLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLBox 4 0x927c

def lynx0LLLLLLLLHLLHLHLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHBox 6 0x20c3

def lynx0LLLLLLLLHLLHLHLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHLBox 3 0x927c
def lynx0LLLLLLLLHLLHLHLHLLLHLLTree : Tree 7 :=
  (.leaf 0xc3118c311800000c311800000000001324c186a00e5be)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLLRun : lynx0LLLLLLLLHLLHLHLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHLBox 3 0x927c

def lynx0LLLLLLLLHLLHLHLHLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHLHBox 1 0x872

def lynx0LLLLLLLLHLLHLHLHLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHLHLLLHLHLBox 5 0x127b
def lynx0LLLLLLLLHLLHLHLHLLLHLHLLTree : Tree 7 :=
  (Bits.readTree 5 0x7b2c0000006cdc00000194bc474a061a8007ce830812f0c4630c460000001eb04474a061a8006c3c002780010e4a277b662cc3118000000776b11d28186a0016d4086e30c4630c460000001e650474a061a8006fb0002780010e4805a002ab9900990004185e0fc00000062db00000000001368c186a001e190009e00aae658afc245f40be6c000001d7d4474a061a8004f50229a4502d04e11000000751211d28186a0012980009e0004392a0000e0155cc9841e58623186230000000f82023a5030d4003b6e0013c000872540001c02ab990040c004185e5d50000002c5800000000001368c186a001eb40009e00aae65039400d7551)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHLLRun : lynx0LLLLLLLLHLLHLHLHLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHLHLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHLHLBox 5 0x127b
def lynx0LLLLLLLLHLLHLHLHLLLHLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x3c8600000017cc000000cd7023a5030d4003dde187d330c4630c460000001f01c474a061a8006d28002740010e4a150c3118c3118000000787111d28186a001688085770c46223374000001df34474a061a8005400002780010e4805a002ab990098c004185e08b00000051cf00000000001368c186a001dc10009e00aae6584c0f39b40fb18000001d9ec474a061a800488c20c04b4030444c000000766311d28186a0011f60009e0004392a0000e0155cc9840b78623186230000000faac23a5030d4003bd80013c000872540001c02ab990040c004185e5690966201e7f00000000001368c186a001cfb0009e00aae65039400d7551)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHLHRun : lynx0LLLLLLLLHLLHLHLHLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLLHLHLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLLHLLHLHLHLLLHLHLLTree lynx0LLLLLLLLHLLHLHLHLLLHLHLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHLRun : lynx0LLLLLLLLHLLHLHLHLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLHLLRun,lynx0LLLLLLLLHLLHLHLHLLLHLHLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHLHBox 1 0x872
def lynx0LLLLLLLLHLLHLHLHLLLHLHHTree : Tree 7 :=
  (.leaf 0x2fd5000000572d000000660711d28186a000000)
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHHRun : lynx0LLLLLLLLHLLHLHLHLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLLHLHTree : Tree 7 :=
  .fork 1 0x872 lynx0LLLLLLLLHLLHLHLHLLLHLHLTree lynx0LLLLLLLLHLLHLHLHLLLHLHHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHLHRun : lynx0LLLLLLLLHLLHLHLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLHLRun,lynx0LLLLLLLLHLLHLHLHLLLHLHHRun⟩
def lynx0LLLLLLLLHLLHLHLHLLLHLTree : Tree 7 :=
  .fork 3 0x927c lynx0LLLLLLLLHLLHLHLHLLLHLLTree lynx0LLLLLLLLHLLHLHLHLLLHLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHLRun : lynx0LLLLLLLLHLLHLHLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLLRun,lynx0LLLLLLLLHLLHLHLHLLLHLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLLHBox 6 0x20c3
def lynx0LLLLLLLLHLLHLHLHLLLHHTree : Tree 7 :=
  (Bits.readTree 8 0xbbcc00000000000000018c68474a061a80000003d280214e00000000000c3d623a5030d4003c0a11fe0793000000000000322488e940c35000e118004f006baa8fb98000000000000000187a8474a061a80079b037c046820000000000000000c59223a5030d4003d22115b854cc800000000003adb08e940c350009a6845bc7ba8e00000000000e87823a5030d40025300013c000872540001c02ab990066c00c495e4520000000000000000000011f33186a001d980009e00aae65033e00d7551040700127b6059a0008722c3118c311800000559c3000000000012a28186a00cae2000b800927c4)
theorem lynx0LLLLLLLLHLLHLHLHLLLHHRun : lynx0LLLLLLLLHLLHLHLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLLHTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLLLLHLLHLHLHLLLHLTree lynx0LLLLLLLLHLLHLHLHLLLHHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLHRun : lynx0LLLLLLLLHLLHLHLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLHLRun,lynx0LLLLLLLLHLLHLHLHLLLHHRun⟩
def lynx0LLLLLLLLHLLHLHLHLLLTree : Tree 7 :=
  .fork 4 0x927c lynx0LLLLLLLLHLLHLHLHLLLLTree lynx0LLLLLLLLHLLHLHLHLLLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLLRun : lynx0LLLLLLLLHLLHLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLLRun,lynx0LLLLLLLLHLLHLHLHLLLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLLBox 0 0xef42
def lynx0LLLLLLLLHLLHLHLHLLHTree : Tree 7 :=
  (Bits.readTree 4 0xed8800000000000000032fb08e940c350000000737416b50000000000018a78474a061a8006ed0002740021c8bfa80000000000000000c7be23a5030d40034d21f880598f00000000000639c11d28186a001d700009d0008722016600927c4ed88000002d5100000032fb08e940c35000000074f80389013340000001997c474a061a8007660002740021c8bf880000013436000000c79223a5030d40036c41f7102aa605133000000636d11d28186a001f880009d0008722016600927c402f80020c37ee00000000000000000000009b460c350012d3878f8000002066000000000004da3061a8009a942306000001029a00000000001368c186a0027850009e00927c401670020c37023000927c5)
theorem lynx0LLLLLLLLHLLHLHLHLLHRun : lynx0LLLLLLLLHLLHLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLLTree : Tree 7 :=
  .fork 0 0xef42 lynx0LLLLLLLLHLLHLHLHLLLTree lynx0LLLLLLLLHLLHLHLHLLHTree
theorem lynx0LLLLLLLLHLLHLHLHLLRun : lynx0LLLLLLLLHLLHLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLLRun,lynx0LLLLLLLLHLLHLHLHLLHRun⟩

def lynx0LLLLLLLLHLLHLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHLBox 5 0x13fb
def lynx0LLLLLLLLHLLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x1c8a07eda0000000000066c411d28186a0000000c971974d00000000000332308e940c35000aea8004e80043917e9c43d1400000000001901c474a061a800622c3e7a5099600000000000c80e23a5030d40031160013a0010e4402cc0124f89c750bf8405a3000000066c411d28186a0000000c5e1e40a836df000000332308e940c35000aea8004e80043917de06d5f425034000001901c474a061a800622c3dfe6c4a60dccc000000c80e23a5030d40031160013a0010e4402cc0124f8805f0004186fc96000000000000000000001368c186a00260c0009d00927c5ad041f88c0000000000190dc474a061a80000003cd0a828a00000000000cc7823a5030d40024ee0013a0010e458623186230000000000000000000002481a30d40175f6001700124f8967281d2681ffc000000342408e940c350000000790d713d41c9d800000198f0474a061a80049dc002740021c8b0c4630c4600000219a1c00000000004b5f461a8036910002e00249f10092c00830de413000000000000000000001368c186a00282c0009e00927c5058c00ef421)
theorem lynx0LLLLLLLLHLLHLHLHLHRun : lynx0LLLLLLLLHLLHLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLLHLLHLHLHLLTree lynx0LLLLLLLLHLLHLHLHLHTree
theorem lynx0LLLLLLLLHLLHLHLHLRun : lynx0LLLLLLLLHLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLLRun,lynx0LLLLLLLLHLLHLHLHLHRun⟩

def lynx0LLLLLLLLHLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHLHBox 1 0x10e5
def lynx0LLLLLLLLHLLHLHLHHTree : Tree 7 :=
  (.leaf 0x38610000006b1000000053b111d28186a000000)
theorem lynx0LLLLLLLLHLLHLHLHHRun : lynx0LLLLLLLLHLLHLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHLHTree : Tree 7 :=
  .fork 1 0x10e5 lynx0LLLLLLLLHLLHLHLHLTree lynx0LLLLLLLLHLLHLHLHHTree
theorem lynx0LLLLLLLLHLLHLHLHRun : lynx0LLLLLLLLHLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLHLRun,lynx0LLLLLLLLHLLHLHLHHRun⟩
def lynx0LLLLLLLLHLLHLHLTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHLHLLTree lynx0LLLLLLLLHLLHLHLHTree
theorem lynx0LLLLLLLLHLLHLHLRun : lynx0LLLLLLLLHLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLLRun,lynx0LLLLLLLLHLLHLHLHRun⟩

def lynx0LLLLLLLLHLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHBox 6 0x4187

def lynx0LLLLLLLLHLLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHHBox 3 0x61a8
def lynx0LLLLLLLLHLLHLHHLTree : Tree 7 :=
  (.leaf 0xc3118c3118000000000000000000001368c186a00e52b)
theorem lynx0LLLLLLLLHLLHLHHLRun : lynx0LLLLLLLLHLLHLHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHHBox 3 0x61a8

def lynx0LLLLLLLLHLLHLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHHHBox 1 0x10e5

def lynx0LLLLLLLLHLLHLHHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHLHHHLBox 5 0x13fb
def lynx0LLLLLLLLHLLHLHHHLLTree : Tree 7 :=
  (Bits.readTree 6 0x3e4dc000000000000000000001721c474a061a80000003accc00000000000000000000170a0474a061a80065b4002d00021c8b0f300a1b00000000000000002dce88e940c35000c45848c4c00000682bc000000000016e74474a061a800622c002d40021c8806500249f13ba40000000000000000c3c023a5030d40000001f878000000000000000000000c09623a5030d4003358001680010e4500301441000000000002fd908e940c35000c4407eac2be84000000000017d64474a061a8006f68002740021c88059c0249f100c40018929f9be0000000000000000000026d1830d40047560013a0124f8b7b100000000000000000000005c8711d28186a0000000c002000000f6ce000000000002ef308e940c3500093b8005a80043916188c6188c0000000000000000000008e940c350056408005c00493e2727c0a64400000000000000017858474a061a80000002c7a4000004be4e00000000000c3d423a5030d40024ee1901d00000000000000000000060b611d28186a001768000b500127b601960008722c3118c311800000000000000000000124a3186a00b260000b800927c4035700624a7dd9f00f8b000000000000000000001368c186a00239e000b400927c506dd00ef421)
theorem lynx0LLLLLLLLHLLHLHHHLLRun : lynx0LLLLLLLLHLLHLHHHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHLHHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHHHLBox 5 0x13fb
def lynx0LLLLLLLLHLLHLHHHLHTree : Tree 7 :=
  (Bits.readTree 5 0x196a2000000269200000000000bda623a5030d400000019dbe0000051f3200000000000bed823a5030d4002904001680010e45dac0000005e16c00000000000c42a23a5030d4001fa21d934000006380600000000000bd4a23a5030d4002baa001680010e4403280124f89c6f0ca450000000000062a611d28186a0000000d19c00000223c50000000000062b211d28186a0015d5000b40008722ef00b60600000000000315988e940c35000b4387a27000001a31100000000000315908e940c35000aea8005a000439100be80493e201930031253ee78000000000000000000004da3061a8008ad4002740249f1663ce000000000000000000000bda623a5030d400000011b4c00000365d6000000000005de611d28186a001277000b50008722c3118c31180000000000000000000011d28186a00b07f000b800927c486500407e108a800000000000c0dc23a5030d40000001295e0000034fd90000000000061ea11d28186a001277000b50008722c3118c31180000000000000000000011d28186a00b4f8000b800927c4027800624a7fc420069d000000000000000000001368c186a0022e0000b400927c505fe00ef421)
theorem lynx0LLLLLLLLHLLHLHHHLHRun : lynx0LLLLLLLLHLLHLHHHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHHHLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLLHLLHLHHHLLTree lynx0LLLLLLLLHLLHLHHHLHTree
theorem lynx0LLLLLLLLHLLHLHHHLRun : lynx0LLLLLLLLHLLHLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHHHLLRun,lynx0LLLLLLLLHLLHLHHHLHRun⟩

def lynx0LLLLLLLLHLLHLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHLHHHBox 1 0x10e5
def lynx0LLLLLLLLHLLHLHHHHTree : Tree 7 :=
  (.leaf 0x33bd00000000000000004d6111d28186a000000)
theorem lynx0LLLLLLLLHLLHLHHHHRun : lynx0LLLLLLLLHLLHLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHLHHHTree : Tree 7 :=
  .fork 1 0x10e5 lynx0LLLLLLLLHLLHLHHHLTree lynx0LLLLLLLLHLLHLHHHHTree
theorem lynx0LLLLLLLLHLLHLHHHRun : lynx0LLLLLLLLHLLHLHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHHHLRun,lynx0LLLLLLLLHLLHLHHHHRun⟩
def lynx0LLLLLLLLHLLHLHHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHLHHLTree lynx0LLLLLLLLHLLHLHHHTree
theorem lynx0LLLLLLLLHLLHLHHRun : lynx0LLLLLLLLHLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHHLRun,lynx0LLLLLLLLHLLHLHHHRun⟩
def lynx0LLLLLLLLHLLHLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLLHLLHLHLTree lynx0LLLLLLLLHLLHLHHTree
theorem lynx0LLLLLLLLHLLHLHRun : lynx0LLLLLLLLHLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLHLRun,lynx0LLLLLLLLHLLHLHHRun⟩
def lynx0LLLLLLLLHLLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLLHLLHLLTree lynx0LLLLLLLLHLLHLHTree
theorem lynx0LLLLLLLLHLLHLRun : lynx0LLLLLLLLHLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLLRun,lynx0LLLLLLLLHLLHLHRun⟩

def lynx0LLLLLLLLHLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHBox 0 0x11f1c

def lynx0LLLLLLLLHLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHBox 4 0x61a8
def lynx0LLLLLLLLHLLHHLTree : Tree 7 :=
  (.leaf 0xe0b00000000000000000000153d813cc70303c)
theorem lynx0LLLLLLLLHLLHHLRun : lynx0LLLLLLLLHLLHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHBox 4 0x61a8

def lynx0LLLLLLLLHLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHHBox 6 0x4187

def lynx0LLLLLLLLHLLHHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHHLBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHLLTree : Tree 7 :=
  (Bits.readTree 7 0xccf8000002a6d0000001d3108e940c350017db05fbe90ab300000003e0f11d28186a002a800df3b501d80000000000285908e940c35000ebb0400007000872280000e0061a89b7b76f0e0bb8600000050b211d28186a001d760d11e188c06d50000000323408e940c35000ebb0004e80043915000070030d4401990020c37edc01dfb80cb0800000000009b460ae7b811978004e80493e281c880a77b0e3a00e2e41ad74000000e1d4474a061a800c2283e800000000000000000c3ce23a5030d4003d921f40000000000000000061e711d28186a001ec90009d0008722a0000e0061a8902d0537a059b20000002ff808e940c3500101b040b414de8166c8000000bfe023a5030d400406c0013c0010e4540001c00c3510066c00830de0630000002e3700000000001368c14ed50230f0009e00927c5042a014ef6104f30013fb6096b0010e52)
theorem lynx0LLLLLLLLHLLHHHLLRun : lynx0LLLLLLLLHLLHHHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHHLBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHLHTree : Tree 7 :=
  (Bits.readTree 7 0x5ce00000019cb80000014e90474a061a8000000344d000000276e88e940c3500100104a5111d28186a00231609d26afb3000000000004df711d28186a001d760c31180000000000063dd11d28186a001a74000900008722015800927c4ab2a000000495911d28186a00253909ae7772e0b9600000004df711d28186a001d760c31180d66d00000063bd11d28186a001bed000900008722015800927c401fc0020c37cad8000001875000000000009b460c350010728004e80493e2826200a77b0c50280000025ee88e940c35001044846df000000437b11d28186a00240f0dd50000000000000000310588e940c35000e9d06ea80000000000000001882c474a061a80074e8002740021c8805980249f13bbb00000032fb08e940c35000000042f683cf8800000320208e940c35000c5780046000439174340000026a000000018e84474a061a80074e83a1a0000013500000000c74223a5030d4003a740013a0010e4402cc0124f880582004186fa730000004a5500000000001368c186a0021570009d00927c505bf014ef6106630013fb60bf60010e52)
theorem lynx0LLLLLLLLHLLHHHLHRun : lynx0LLLLLLLLHLLHHHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHHHLTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHHHLLTree lynx0LLLLLLLLHLLHHHLHTree
theorem lynx0LLLLLLLLHLLHHHLRun : lynx0LLLLLLLLHLLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHHLLRun,lynx0LLLLLLLLHLLHHHLHRun⟩

def lynx0LLLLLLLLHLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHHBox 6 0x4187

def lynx0LLLLLLLLHLLHHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHLLHHHHBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x2ee82f79800000000000847a23a5030d40049c017b10550a000000000003ec511d28186a002a3f0009d0010e52)
theorem lynx0LLLLLLLLHLLHHHHLRun : lynx0LLLLLLLLHLLHHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHLLHHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLLHHHHBox 3 0x61a8
def lynx0LLLLLLLLHLLHHHHHTree : Tree 7 :=
  (Bits.readTree 7 0x2e700000000000000000a3ce23a5030d400000013e04474a061a800739c205908e940c350010c70428e0000065e6b00000000000468f11d28186a001d760c3118000000000005b8811d28186a00194b000900008722016f00927c48ca223a5030d400449a1108d5ca200000000000944423a5030d4003aec18623000000000000bf1223a5030d40033d8001200010e4402b00124f8803a600c494f8da026340000000000000001368c186a001e370009d00927c504b2014ef61998e23a5030d4003a2a103dc474a061a80086bc337dc00000000000000000000165b4474a061a80074e8337dc00000000000000000000165b4474a061a80074e8002d00021c8806500249f1222088e940c35001134064680a9ec000000000017650474a061a80074e83234054f600000000000bb2823a5030d4003a740013a0010e4402cc0124f8803c200c494faa3000000000000000000001368c186a001ec50009d00927c504e5014ef6105600013fb60ab90010e52)
theorem lynx0LLLLLLLLHLLHHHHHRun : lynx0LLLLLLLLHLLHHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLLHHHHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLLLLHLLHHHHLTree lynx0LLLLLLLLHLLHHHHHTree
theorem lynx0LLLLLLLLHLLHHHHRun : lynx0LLLLLLLLHLLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHHHLRun,lynx0LLLLLLLLHLLHHHHHRun⟩
def lynx0LLLLLLLLHLLHHHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLLHLLHHHLTree lynx0LLLLLLLLHLLHHHHTree
theorem lynx0LLLLLLLLHLLHHHRun : lynx0LLLLLLLLHLLHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHHLRun,lynx0LLLLLLLLHLLHHHHRun⟩
def lynx0LLLLLLLLHLLHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLLHLLHHLTree lynx0LLLLLLLLHLLHHHTree
theorem lynx0LLLLLLLLHLLHHRun : lynx0LLLLLLLLHLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHHLRun,lynx0LLLLLLLLHLLHHHRun⟩
def lynx0LLLLLLLLHLLHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLLHLLHLTree lynx0LLLLLLLLHLLHHTree
theorem lynx0LLLLLLLLHLLHRun : lynx0LLLLLLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLHLRun,lynx0LLLLLLLLHLLHHRun⟩
def lynx0LLLLLLLLHLLTree : Tree 7 :=
  .fork 2 781 lynx0LLLLLLLLHLLLTree lynx0LLLLLLLLHLLHTree
theorem lynx0LLLLLLLLHLLRun : lynx0LLLLLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLLRun,lynx0LLLLLLLLHLLHRun⟩

def lynx0LLLLLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHLBox 6 0x830e
def lynx0LLLLLLLLHLHTree : Tree 7 :=
  (Bits.readTree 5 0xdce0000023e7580000000000000004334061a80024b43411002bd1d9af4000000000000000426bc61a8002444002d00186a121400000046f8a00000000000114a08e940c350004de06bc7006be39bf08000000000013eb08e940c350004de0005a0030d4200c980624abcce198e040000000000000004da3061a8002f80002740186a168aee00000e54d600000000000000020d0030d4000aa6169700294e00000000000000008fb023a5030d40000001d8480174ed6d380000000000092f023a5030d4000ac2001680021ca586231862318623000000000000bf2023a5030d40013780017000c350804f001892af97c70000060e0d00000000000000014af0186a00055c000b50061a85043a011f1c1)
theorem lynx0LLLLLLLLHLHRun : lynx0LLLLLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLLHLLTree lynx0LLLLLLLLHLHTree
theorem lynx0LLLLLLLLHLRun : lynx0LLLLLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLLRun,lynx0LLLLLLLLHLHRun⟩

def lynx0LLLLLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHBox 2 0x61a

def lynx0LLLLLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHBox 6 0x830e

def lynx0LLLLLLLLHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHLBox 0 0x11f1c

def lynx0LLLLLLLLHHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHLLBox 4 0x61a8
def lynx0LLLLLLLLHHLLLTree : Tree 7 :=
  (.leaf 0x25bb00000000000000000000153d8186a003de0)
theorem lynx0LLLLLLLLHHLLLRun : lynx0LLLLLLLLHHLLLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHLLBox 4 0x61a8

def lynx0LLLLLLLLHHLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHLLHBox 6 0x4187
def lynx0LLLLLLLLHHLLHLTree : Tree 7 :=
  (Bits.readTree 8 0x2dc8000000a00c000000996c23a5030d4006940134800000000000000004b5711d28186a003d580d6b00000000000000003ac008e940c350015e0068d001c2400000000001e888474a061a800d76c002740021c8b0c4630c46000001709c8000000fa6c474a061a8041c30002e00249f13652000000827c000000f4e223a5030d40059101a1400000002060000007ff911d28186a0038250009d0008722c3118c311800000c311800000042bd11d28186a01263d000b800927c4024a0020c378fcc000000000000000000004da3061a800d7a8002780249f14162803bd08687a000001942c00000090d223a5030d4007d0012060000000000000000286708e940c35001cc9872c80000016ed4000001e018474a061a800b34035f40000010ce8000000fbaa23a5030d40072540013a0010e4500a938623000001862300000006c8223a5030d4025d02001700124f880494004186f2dd0000001857800000000009b460c35001b380004f00493e281ef0077a1082538009fdb0593000872958ad6c3118000006173100000000001368c186a01392d000b70061a84)
theorem lynx0LLLLLLLLHHLLHLRun : lynx0LLLLLLLLHHLLHLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHHLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHLLHBox 6 0x4187
def lynx0LLLLLLLLHHLLHHTree : Tree 7 :=
  (Bits.readTree 8 0x2a5800000000000000008bdc23a5030d4006356134a000000000000000044bf11d28186a0038680961a800000000000000000000280908e940c350017ca85b1000fad0000000000000000705d11d28186a0029b70c0fa0001c0000000000000000797f11d28186a003480000b40008722c3118c31180000000000000000451011d28186a00e72f000b800927c4027700624a784a4002960000000000000000000009b460c350017748005a80493e2821c8077a10d208000000000000000106f8474a061a800e66c263580553000000000000000012604474a061a800d338002d003bd08405f4004fed81aac004394a532dc3118000000000000000000001368c186a01225e000b60061a84)
theorem lynx0LLLLLLLLHHLLHHRun : lynx0LLLLLLLLHHLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHHLLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLLHHLLHLTree lynx0LLLLLLLLHHLLHHTree
theorem lynx0LLLLLLLLHHLLHRun : lynx0LLLLLLLLHHLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLLHLRun,lynx0LLLLLLLLHHLLHHRun⟩
def lynx0LLLLLLLLHHLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLLHHLLLTree lynx0LLLLLLLLHHLLHTree
theorem lynx0LLLLLLLLHHLLRun : lynx0LLLLLLLLHHLLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLLLRun,lynx0LLLLLLLLHHLLHRun⟩

def lynx0LLLLLLLLHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHLBox 0 0x11f1c
def lynx0LLLLLLLLHHLHTree : Tree 7 :=
  (Bits.readTree 4 0x2af4000000000000000110e8474a061a800ed302af4000000000000000110e8474a061a800ed3000270004394bf58000000000000000000008e940c25982a578004d8030d42407800000146f4000001235c474a061a800eb40203c000000a37a00000091ae23a5030d40075a00013a0021ca556600000054570000003d4d11d28186a00454e0ab30000002a2b800000201108e940c350022a70004e800872900b30030d42017c0020c3bfc200000000000000000000153d812e2603b410009b0061a85)
theorem lynx0LLLLLLLLHHLHRun : lynx0LLLLLLLLHHLHTree.run (check lynx0Rule) lynx0LLLLLLLLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHHLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLLHHLLTree lynx0LLLLLLLLHHLHTree
theorem lynx0LLLLLLLLHHLRun : lynx0LLLLLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLLRun,lynx0LLLLLLLLHHLHRun⟩

def lynx0LLLLLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHBox 6 0x830e

def lynx0LLLLLLLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLLHHHBox 0 0x11f1c
def lynx0LLLLLLLLHHHLTree : Tree 7 :=
  (Bits.readTree 6 0x2ef580000000000000000000003d5c4074061a80072fc3cf080000000000000000000000000816a8c3500180984c2cc0000000000000000000001f544074061a800aa04002d403bd08680e600000000000000000000000002049430d4004c420016a0027f6c04ea0021ca586231862300000000000000000000026d1830d401e6000017000c3509a2bc02a6000000000000000001d544074061a800a17c202280000000000000000000000c584074061a800d0e823b3c000000000000000000000256a203a030d4005adc0016a01de84334f60000000000000000000001f902121830d4006c0416f3900000000000000000000049f811d28186a002d53000b500ef42101950013fb603560010e52c3118c3118000000000000000000001368c186a00fdf4000b80061a84051900c4957c11200ec7000000000000000000001368c186a003042000b40061a85)
theorem lynx0LLLLLLLLHHHLRun : lynx0LLLLLLLLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLLHHHBox 0 0x11f1c
def lynx0LLLLLLLLHHHHTree : Tree 7 :=
  (Bits.readTree 4 0xd32e0000000000000000000000000203a03000a056221a65c000000000000000000000000040740600140ac44002cc004394beb0000000201f800000000000000084b308e940197e87ff90000001c53000000000000000104921770003a3b000b30010e5201920061a849ac60000000000000000000000534203a030d4006b0e1358c0000000000000000000000a684074061a800d61c002cc004394a280000000000000000000008e940bec0828bd0004d8030d42012c80624abf73000000000000000000001368c137440329c0009b0061a85)
theorem lynx0LLLLLLLLHHHHRun : lynx0LLLLLLLLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLLHHHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLLHHHLTree lynx0LLLLLLLLHHHHTree
theorem lynx0LLLLLLLLHHHRun : lynx0LLLLLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHHLRun,lynx0LLLLLLLLHHHHRun⟩
def lynx0LLLLLLLLHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLLHHLTree lynx0LLLLLLLLHHHTree
theorem lynx0LLLLLLLLHHRun : lynx0LLLLLLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHHLRun,lynx0LLLLLLLLHHHRun⟩
def lynx0LLLLLLLLHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLLLLHLTree lynx0LLLLLLLLHHTree
theorem lynx0LLLLLLLLHRun : lynx0LLLLLLLLHTree.run (check lynx0Rule) lynx0LLLLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLHLRun,lynx0LLLLLLLLHHRun⟩
def lynx0LLLLLLLLTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLLLLLTree lynx0LLLLLLLLHTree
theorem lynx0LLLLLLLLRun : lynx0LLLLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLLRun,lynx0LLLLLLLLHRun⟩

def lynx0LLLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLBox 3 0xc350

def lynx0LLLLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHBox 1 0x10e5

def lynx0LLLLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLBox 0 0xbf68

def lynx0LLLLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLBox 1 0x872

def lynx0LLLLLLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLBox 3 0x124f8

def lynx0LLLLLLLHLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLBox 0 0x5fb4
def lynx0LLLLLLLHLLLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c311800000000000761711d28186a000498)
theorem lynx0LLLLLLLHLLLLLRun : lynx0LLLLLLLHLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLBox 0 0x5fb4

def lynx0LLLLLLLHLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHBox 4 0x61a8
def lynx0LLLLLLLHLLLLHLTree : Tree 7 :=
  (.leaf 0x1466c0079a63f9d0000000000000001368c186a000522)
theorem lynx0LLLLLLLHLLLLHLRun : lynx0LLLLLLLHLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHBox 4 0x61a8

def lynx0LLLLLLLHLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHBox 2 0x61a

def lynx0LLLLLLLHLLLLHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLBox 6 0x830e

def lynx0LLLLLLLHLLLLHHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLBox 2 781
def lynx0LLLLLLLHLLLLHHLLLTree : Tree 7 :=
  (.leaf 0x57d101d9d739bd0000000000064f111d28186a000126)
theorem lynx0LLLLLLLHLLLLHHLLLRun : lynx0LLLLLLLHLLLLHHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLBox 2 781

def lynx0LLLLLLLHLLLLHHLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHBox 6 0x4187

def lynx0LLLLLLLHLLLLHHLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLBox 0 0x8f8e

def lynx0LLLLLLLHLLLLHHLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLBox 5 0x13fb

def lynx0LLLLLLLHLLLLHHLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLBox 4 0x927c
def lynx0LLLLLLLHLLLLHHLLHLLLLTree : Tree 7 :=
  (.leaf 0x5cee01dff378d70000000000000001368c186a0016d1)
theorem lynx0LLLLLLLHLLLLHHLLHLLLLRun : lynx0LLLLLLLHLLLLHHLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLBox 4 0x927c

def lynx0LLLLLLLHLLLLHHLLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHBox 6 0x20c3

def lynx0LLLLLLLHLLLLHHLLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHLBox 3 0xf424
def lynx0LLLLLLLHLLLLHHLLHLLLHLLTree : Tree 7 :=
  (.leaf 0xc3118c3118000009f24a000000ef4b11d28186a00e180)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHLBox 3 0xf424

def lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHLHBox 5 0x127b

def lynx0LLLLLLLHLLLLHHLLHLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox 0 0x77a1
def lynx0LLLLLLLHLLLLHHLLHLLLHLHLLTree : Tree 7 :=
  (Bits.readTree 4 0x28520000000000000000756511d28186a000b700aa781186b201f800000000003a1d88e940c350005b20005880021c96188c6188c0000053575000000bc9708e940c350082818005c0086472612cde188c6188c00000046f188e940c3500143f0004f00021c96188c6188c000006188c000000c35008e940c350088f00005c008647200da000830bc76101dc90bf3300000000000000011d28186a0024360c3118c311800000a5ef300000000001368c186a00ff94000b8010c8e4c259bc3118c311800000000001368c186a00294e0009e0004392c3118c311800000c311800000000001368c186a010c61000b8010c8e401b40010617037700aae65)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHLLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox 0 0x77a1
def lynx0LLLLLLLHLLLLHHLLHLLLHLHLHTree : Tree 7 :=
  (Bits.readTree 4 0x83b40000000000000001d8d8474a061a8003128306003b8c5c01600000000000f5f023a5030d4002e680016200087253d080000000000000003ab988e940c3500067d049e2bd1aa00a14000000e9f423a5030d40019da0013c000872402d002191c9864dddb4330c46000000252ec474a061a800d66c002740010e4b0966f0c4630c4600000021a78474a061a8008e78002780010e4803400432390072c004185e3fc0000000000000000000012477186a0024500009e00aae65)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHLHRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLLHLHLTree : Tree 7 :=
  .fork 0 0x77a1 lynx0LLLLLLLHLLLLHHLLHLLLHLHLLTree lynx0LLLLLLLHLLLLHHLLHLLLHLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLHLLRun,lynx0LLLLLLLHLLLLHHLLHLLLHLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHLHBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLLLHLHHTree : Tree 7 :=
  (.leaf 0x23fc6975c000000000006a6411d28186a0009cb)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHHRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLLHLHTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLHLLLLHHLLHLLLHLHLTree lynx0LLLLLLLHLLLLHHLLHLLLHLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLHRun : lynx0LLLLLLLHLLLLHHLLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLHLRun,lynx0LLLLLLLHLLLLHHLLHLLLHLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLLLHLTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLLLHLLLLHHLLHLLLHLLTree lynx0LLLLLLLHLLLLHHLLHLLLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHLRun : lynx0LLLLLLLHLLLLHHLLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLLRun,lynx0LLLLLLLHLLLLHHLLHLLLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLLHBox 6 0x20c3
def lynx0LLLLLLLHLLLLHHLLHLLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x58818006a93da20000000000019ea0474a061a800272c277d2000000000000000000000e7ba23a5030d4001894158240000048d5d00000000000731a11d28186a000d44000b50004392bb40800000000000000000000398d88e940c3500067d065fa0000010592000000000001c7b4474a061a80033b4002d40010e480658043239254c80ca1800000000000000039ee88e940c35000625057b6c000012bcd000000000001d3ec474a061a8003234002d40010e4a948022860000000000000000731b11d28186a000cfa0cfc4800001ff20000000000003a2488e940c350006768005a80021c900c9808647201a9801892bd91f0097c8000000000000000000008e940c3500106d8005a0055732df424000000000000000000001cc38474a061a8002dc032fd000000920a800000000000e3c223a5030d40016c80016a000872586231862300000000000000001fbb023a5030d401a1be0017002191c9289007f3c0000000000000001cc38474a061a8002dc033f12000008ea1000000000000e87623a5030d40016c80016a0008725862318623000000000000000020e5823a5030d401a76e0017002191c804f000624af9f89000000d01100000000000000011d28186a001c87000b500aae6505ff0077a110de200127b6c3118c31180000000000000000bfb411d28186a00b8af000b800f4244)
theorem lynx0LLLLLLLHLLLLHHLLHLLLHHRun : lynx0LLLLLLLHLLLLHHLLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLLHTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLLLHLLLLHHLLHLLLHLTree lynx0LLLLLLLHLLLLHHLLHLLLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLHRun : lynx0LLLLLLLHLLLLHHLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLHLRun,lynx0LLLLLLLHLLLLHHLLHLLLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLLLTree : Tree 7 :=
  .fork 4 0x927c lynx0LLLLLLLHLLLLHHLLHLLLLTree lynx0LLLLLLLHLLLLHHLLHLLLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLLRun : lynx0LLLLLLLHLLLLHHLLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLLRun,lynx0LLLLLLLHLLLLHHLLHLLLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLLBox 5 0x13fb
def lynx0LLLLLLLHLLLLHHLLHLLHTree : Tree 7 :=
  (.leaf 0x56d701b7160feb000000000006ce211d28186a0009d5)
theorem lynx0LLLLLLLHLLLLHHLLHLLHRun : lynx0LLLLLLLHLLLLHHLLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLHLLLLHHLLHLLLTree lynx0LLLLLLLHLLLLHHLLHLLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLLRun : lynx0LLLLLLLHLLLLHHLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLLRun,lynx0LLLLLLLHLLLLHHLLHLLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLBox 0 0x8f8e

def lynx0LLLLLLLHLLLLHHLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHBox 5 0x13fb

def lynx0LLLLLLLHLLLLHHLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLBox 4 0x927c
def lynx0LLLLLLLHLLLLHHLLHLHLLTree : Tree 7 :=
  (.leaf 0x1e37000000000000000000001368c186a002243)
theorem lynx0LLLLLLLHLLLLHHLLHLHLLRun : lynx0LLLLLLLHLLLLHHLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLBox 4 0x927c

def lynx0LLLLLLLHLLLLHHLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHBox 6 0x20c3

def lynx0LLLLLLLHLLLLHHLLHLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHLBox 3 0xf424

def lynx0LLLLLLLHLLLLHHLLHLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHLLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x211c0000000bbf000000765c11d28186a000fdd0840871a3800ed0000001e3d0474a061a8005e0c002780010e4a32f00000027cd000000763211d28186a0011f6087105c9b806788000001e7f0474a061a80065b4002780010e4805a0036ee930fa3b69be6188c000000430f08e940c350015d68004e80021c96104946dd9e188c00000041dd88e940c350013db8004f00021c90068006ddd200e5800830bf7e400000096d400000000004da3061a80088600027402ab9966e70000000bd4000000757a11d28186a000eaf0839c73a7800dbc000001eca8474a061a8006844002780010e4b0c4630c4600000261354000002b4e0474a061a80314e4002e0036ee93084f9b521b0c46000000233c0474a061a800c3a8002780010e4b0c4630c460000030c460000002f144474a061a8034888002e0036ee9006d0004185e50f000000000000000000001368c186a00227d0009e00aae6504f600a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLLLRun : lynx0LLLLLLLHLLLLHHLLHLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHLLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHLLHTree : Tree 7 :=
  (Bits.readTree 5 0x41061f5a600e5a000000ef1c23a5030d4001fda1ea050ba1015f2000000762b11d28186a000fdd0009d0004392898c506ac02e84000001dd3c474a061a800477c21b552cd802b53000000764311d28186a0010930009e0004392016800dbba4c3e298623186230000000ff6023a5030d4003e2c0013a000872587cd30c4630c4600000020268474a061a8008158002740010e48033c036ee900728004185fb7c0a8fc0323c000000000026d1830d40041500013a0155ccb243085ac803c58000003b5508e940c3500075f042b6bb84002a42000000ecc423a5030d4001d5e0013c0008725862318623000000e2ed200000158ee23a5030d40182640017001b7749879a70c4630c4600000021328474a061a8008d10002740010e4b0c4630c460000030c460000003010c474a061a8034f94002e0036ee9006cc004185e504190dc0000000000000001368c186a001d190009e00aae6504f500a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLLHRun : lynx0LLLLLLLHLLLLHHLLHLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHLHLLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLHLLLLHHLLHLHLHLLLTree lynx0LLLLLLLHLLLLHHLLHLHLHLLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLLRun : lynx0LLLLLLLHLLLLHHLLHLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHLLLRun,lynx0LLLLLLLHLLLLHHLLHLHLHLLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHLBox 3 0xf424
def lynx0LLLLLLLHLLLLHHLLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 6 0x2acd803e68000000d7e623a5030d400365e1f412000000000006cc211d28186a001a34082600000000000000001ddf4474a061a80038243dcab63080008c000000ec3823a5030d4001bf60013a000872402ce02191c98a17f0c460000001ed70474a061a800f84030edc6188c6188c00000041f508e940c350010f80004e80021c90067808647200c5000830bf1d05a0bc0000000000000004abfc61a80077f40027402ab994127c029dec6f140000006bbf11d28186a001fc80ede000000de0e23a5030d4004332108b00000000000000003b2688e940c350006fd8408443d6800000000000f5c423a5030d40030100013c000872402d002191c987b13ac31180000008d5e11d28186a002c740008f0004392c39b2e40b986230000001187223a5030d4005fd00013a0008724019e02191c803780020c2fcbf000000000000000000001368c186a0023480009d00aae6504b800a77b1055a00127b6)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLHRun : lynx0LLLLLLLHLLLLHHLLHLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHLHLTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLLLHLLLLHHLLHLHLHLLTree lynx0LLLLLLLHLLLLHHLLHLHLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHLRun : lynx0LLLLLLLHLLLLHHLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHLLRun,lynx0LLLLLLLHLLLLHHLLHLHLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHBox 6 0x20c3

def lynx0LLLLLLLHLLLLHHLLHLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHHBox 3 0xf424

def lynx0LLLLLLLHLLLLHHLLHLHLHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLLHHLLHLHLHHLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHHLLTree : Tree 7 :=
  (Bits.readTree 5 0x116e500000000000000000000066c511d28186a001d480cbf4000000000000000000000332f88e940c35000d1c8005a806ddd240085240000000000000001d000474a061a8003f743c0803b1c3b37400000000000efe223a5030d4002dac00162000872517d80000000000000003a2608e940c350008fb044ee9e16800000000000e89423a5030d40021040013c000872402d001b7748063400624aff6480bec0000000000000000000008e940c35000fe9800590055732dc744000000000000000000001cc80474a061a8003abc32fd0000006ea3a00000000000e3e023a5030d4001d400016a000872586231862300000000000000001264423a5030d40142e60017001b77493026020000000000000000732011d28186a000eaf0b5d40000022a8a800000000003a2708e940c350007500005a80021c96188c6188c00000000000000004bfa88e940c350051d28005c006ddd20137001892be51801b150000000000000000000011d28186a002039000b300aae6505f300a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHHLLRun : lynx0LLLLLLLHLLLLHHLLHLHLHHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLLHHLLHLHLHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHHLBox 5 0x127b
def lynx0LLLLLLLHLLLLHHLLHLHLHHLHTree : Tree 7 :=
  (Bits.readTree 5 0xfd93000000888700000000000676411d28186a001bd80b5ca000000e0988000000000032e988e940c35000af88005a806ddd2416a2903c00000000000ea8a23a5030d4001fba1df34f3da00000000000753211d28186a000fdd0009d0004392892c5d04000000000001d37c474a061a800459c21ec4e98b00000000000757811d28186a0010930009e0004392016800dbba402fb0031257e224022880000000000000000000023a5030d4003e8e001660155ccb986e000001e64000000000000673d11d28186a0015210ac2045a026a6200000000000e8a423a5030d4001d7c10c6add2a800000000003a9308e940c350007578004f00021c96188c6188c00000000000000004d6608e940c350052ae8005c006ddd2012e801892bd91401b591303900000000000000011d28186a001c4f000b300aae65041d00a77b1)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHHLHRun : lynx0LLLLLLLHLLLLHHLLHLHLHHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHLHHLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLLLHLLLLHHLLHLHLHHLLTree lynx0LLLLLLLHLLLLHHLLHLHLHHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHHLRun : lynx0LLLLLLLHLLLLHHLLHLHLHHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHHLLRun,lynx0LLLLLLLHLLLLHHLLHLHLHHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHLHHBox 3 0xf424
def lynx0LLLLLLLHLLLLHHLLHLHLHHHTree : Tree 7 :=
  (Bits.readTree 6 0x72f00000000000019c24474a061a80063f43de2c000003c2e000000000001a464474a061a80070ec2337b000000000006a2a11d28186a00192a0e1f00693c0000000000000001d498474a061a8003824266b4000008cf9a00000000000ec3823a5030d4001bf60016a0008724032602191c8049a00624af61fa012c0137f200000000000000023a5030d4003b6a001680155cca081a014ef639bec474a061a8007afc351d88e940c3500107404f5a8000000000000000000001cfcc474a061a80037ec2a93e000007cb9e00000000000e64423a5030d4001e100016a0008724032c02191c9b240474a061a80084c0299b01ccf000000000000000073f311d28186a000dfb0ad9480000205ae800000000003a9308e940c350007398005a80021c900c980864720107001892bdac3013510000000000000000000011d28186a002125000b300aae65052a00a77b105a500127b6)
theorem lynx0LLLLLLLHLLLLHHLLHLHLHHHRun : lynx0LLLLLLLHLLLLHHLLHLHLHHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHLHHTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLLLHLLLLHHLLHLHLHHLTree lynx0LLLLLLLHLLLLHHLLHLHLHHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHHRun : lynx0LLLLLLLHLLLLHHLLHLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHHLRun,lynx0LLLLLLLHLLLLHHLLHLHLHHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLHLHTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLLLHLLLLHHLLHLHLHLTree lynx0LLLLLLLHLLLLHHLLHLHLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLHRun : lynx0LLLLLLLHLLLLHHLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLHLRun,lynx0LLLLLLLHLLLLHHLLHLHLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLHLTree : Tree 7 :=
  .fork 4 0x927c lynx0LLLLLLLHLLLLHHLLHLHLLTree lynx0LLLLLLLHLLLLHHLLHLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHLRun : lynx0LLLLLLLHLLLLHHLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLLRun,lynx0LLLLLLLHLLLLHHLLHLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHLHBox 5 0x13fb
def lynx0LLLLLLLHLLLLHHLLHLHHTree : Tree 7 :=
  (.leaf 0x1e116ad1300000000000628511d28186a000bef)
theorem lynx0LLLLLLLHLLLLHHLLHLHHRun : lynx0LLLLLLLHLLLLHHLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHLHTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLHLLLLHHLLHLHLTree lynx0LLLLLLLHLLLLHHLLHLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHLHRun : lynx0LLLLLLLHLLLLHHLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLHLRun,lynx0LLLLLLLHLLLLHHLLHLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLHLTree : Tree 7 :=
  .fork 0 0x8f8e lynx0LLLLLLLHLLLLHHLLHLLTree lynx0LLLLLLLHLLLLHHLLHLHTree
theorem lynx0LLLLLLLHLLLLHHLLHLRun : lynx0LLLLLLLHLLLLHHLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLLRun,lynx0LLLLLLLHLLLLHHLLHLHRun⟩

def lynx0LLLLLLLHLLLLHHLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLLHBox 6 0x4187
def lynx0LLLLLLLHLLLLHHLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x4b77000001882ec00000000001938c474a061a8000be4385b0000003c7b400000000001719c474a061a8006fd830f22000007e72600000000000bea623a5030d4001b4a0016a01e8489dfd6000001a82000000000000c3c023a5030d40038ec163d2000004057700000000000625c11d28186a000e200bd0300000000000000000000031da88e940c35000ccc86ed100000000000000000000019894474a061a8006a78002d4029dec406580049ed809dc03d09100d5c018929ec3dc000000000000000000000000026d1830d40032220016a0124f8b8d7400000482450000000000062a811d28186a000b8a000b5008f8e106da0013fb6)
theorem lynx0LLLLLLLHLLLLHHLLHHRun : lynx0LLLLLLLHLLLLHHLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLHLLLLHHLLHLTree lynx0LLLLLLLHLLLLHHLLHHTree
theorem lynx0LLLLLLLHLLLLHHLLHRun : lynx0LLLLLLLHLLLLHHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLHLRun,lynx0LLLLLLLHLLLLHHLLHHRun⟩
def lynx0LLLLLLLHLLLLHHLLTree : Tree 7 :=
  .fork 2 781 lynx0LLLLLLLHLLLLHHLLLTree lynx0LLLLLLLHLLLLHHLLHTree
theorem lynx0LLLLLLLHLLLLHHLLRun : lynx0LLLLLLLHLLLLHHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLLRun,lynx0LLLLLLLHLLLLHHLLHRun⟩

def lynx0LLLLLLLHLLLLHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHLBox 6 0x830e
def lynx0LLLLLLLHLLLLHHLHTree : Tree 7 :=
  (.leaf 0x14b8f000006353c0000000000029e4103ad186a0002ee)
theorem lynx0LLLLLLLHLLLLHHLHRun : lynx0LLLLLLLHLLLLHHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLHLLLLHHLLTree lynx0LLLLLLLHLLLLHHLHTree
theorem lynx0LLLLLLLHLLLLHHLRun : lynx0LLLLLLLHLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLLRun,lynx0LLLLLLLHLLLLHHLHRun⟩

def lynx0LLLLLLLHLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLLHHBox 2 0x61a
def lynx0LLLLLLLHLLLLHHHTree : Tree 7 :=
  (Bits.readTree 3 0x735c000000331f00000000000121e080e80c3500112b043b0c000001fed400000000000ae984074061a8008958002d4031255e2772003de0000000000000000de0e23a5030d4004d401eff00000000000000007c0f11d28186a002f030009d0041877017e00830e7b7550000015de600000000000dfa7101d0186a00b1ed000b40004392)
theorem lynx0LLLLLLLHLLLLHHHRun : lynx0LLLLLLLHLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLLHHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLLLHLLLLHHLTree lynx0LLLLLLLHLLLLHHHTree
theorem lynx0LLLLLLLHLLLLHHRun : lynx0LLLLLLLHLLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHHLRun,lynx0LLLLLLLHLLLLHHHRun⟩
def lynx0LLLLLLLHLLLLHTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLHLLLLHLTree lynx0LLLLLLLHLLLLHHTree
theorem lynx0LLLLLLLHLLLLHRun : lynx0LLLLLLLHLLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLHLRun,lynx0LLLLLLLHLLLLHHRun⟩
def lynx0LLLLLLLHLLLLTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLLLLLHLLLLLTree lynx0LLLLLLLHLLLLHTree
theorem lynx0LLLLLLLHLLLLRun : lynx0LLLLLLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLLRun,lynx0LLLLLLLHLLLLHRun⟩

def lynx0LLLLLLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLBox 3 0x124f8

def lynx0LLLLLLLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLHBox 0 0x5fb4
def lynx0LLLLLLLHLLLHLTree : Tree 7 :=
  (Bits.readTree 10 0xb7ff800002e8a480000010c10117e080e80c350007bf04d1a0000016867800000000000b4a84074061a8003df8002d4031255e5ec000000e92060000000000038ae203a030d40000000016a000c347fda403ce8000000000000000117944074061a80063642291000a740000000000000004495c474a061a801ec4034c4004df9508fc000000000026f70474a061a80089e8002d000bf68406500010e4aab3800000c884000000000000c72c23a5030d40000001678c05fe9bb7b0000000000018d5c474a061a8000ae425b9e00000c1aee00000000000d0ac23a5030d4000c2818da80000055a2700000000000673411d28186a0006db000b50155cc4f7e802600d2cd200000000000d7ac23a5030d4000d921edf00fba343a480000000000361f08e940c350003cf0005900aae6200c8801061bf18b019e2662ac0000000000000001368c186a000875000b300927c5bcd20155f59ca200000000000714b11d28186a000add000b4002fda105120013fb682ec019146e9cb0000000000067d811d28186a000000000b400030d306d1004187707b200061a3ad27014cb6d82a0000000000000001368c186a000000000b40061a850b3100830e7)
theorem lynx0LLLLLLLHLLLHLRun : lynx0LLLLLLLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLHBox 0 0x5fb4

def lynx0LLLLLLLHLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLHHBox 4 0x61a8
def lynx0LLLLLLLHLLLHHLTree : Tree 7 :=
  (.leaf 0xcc2c000006b1100000000000000001368c186a0003c3)
theorem lynx0LLLLLLLHLLLHHLRun : lynx0LLLLLLLHLLLHHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLHHBox 4 0x61a8

def lynx0LLLLLLLHLLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLLLHHHBox 2 0x61a
def lynx0LLLLLLLHLLLHHHLTree : Tree 7 :=
  (Bits.readTree 13 0x1180c14f000007c39600000000000188c101d0186a0000000f06900000701e3000000000005bae11d28186a00024c0ace60262aef58c00000000000c63023a5030d40004a21bf25c00000000001a9d4474a061a8000ce02434400000d545800000000000cc1a23a5030d40004981c06d800000000001a894474a061a800080839a4fd50e00000000000ceac23a5030d400049c1cb96c00000000001ab48474a061a8000b1839cc480000000000342288e940c35000112841de0000000000000000da8423a5030d40000001a3403e10f91b800000000000dd5023a5030d400049800160000872402f4027ac49c6ec31183f1dd000000680511d28186a00024c0009d0010617efbbe7e600000000000000008e940c350001210004e805573281e3803bd08824100093db02a580aae620303001061be940014c9744120000000000000001368c186a00026a000b300927c507c6008f8e108810013fb6096000418770a4000830e7)
theorem lynx0LLLLLLLHLLLHHHLRun : lynx0LLLLLLLHLLLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLLHHHBox 2 0x61a
def lynx0LLLLLLLHLLLHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x19780f17c00000458e4000000000004478203a030d400424e1b6c16f5800000662600000001bb8048c6203a030d40034061c3c1637a0000069822000000000004c2e203a030d40037ec0018802ab98963a0000004c03000000002e8072a0203a030d40031b20016801cab0fd106b7b0000011b128000000aff0000008e940a64f80daa0006100493e281c10047c70e2e1b11000000000000000000000060f6203a030d4003c6c001840027f6d793200000394f8000000000004f7c203a030d400370c0016801892af154a00e862c26400000000000d74c23a5030d40046b60016801061cf8c0a40c0000060944000000000004672109a0186a0019a808b6f0050e1609600000000000992611d28186a003c84000b400830e701a10004392)
theorem lynx0LLLLLLLHLLLHHHHRun : lynx0LLLLLLLHLLLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLLHHHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLLLHLLLHHHLTree lynx0LLLLLLLHLLLHHHHTree
theorem lynx0LLLLLLLHLLLHHHRun : lynx0LLLLLLLHLLLHHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLHHHLRun,lynx0LLLLLLLHLLLHHHHRun⟩
def lynx0LLLLLLLHLLLHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLHLLLHHLTree lynx0LLLLLLLHLLLHHHTree
theorem lynx0LLLLLLLHLLLHHRun : lynx0LLLLLLLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLHHLRun,lynx0LLLLLLLHLLLHHHRun⟩
def lynx0LLLLLLLHLLLHTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLLLLLHLLLHLTree lynx0LLLLLLLHLLLHHTree
theorem lynx0LLLLLLLHLLLHRun : lynx0LLLLLLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLHLRun,lynx0LLLLLLLHLLLHHRun⟩
def lynx0LLLLLLLHLLLTree : Tree 7 :=
  .fork 3 0x124f8 lynx0LLLLLLLHLLLLTree lynx0LLLLLLLHLLLHTree
theorem lynx0LLLLLLLHLLLRun : lynx0LLLLLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLLRun,lynx0LLLLLLLHLLLHRun⟩

def lynx0LLLLLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLLBox 1 0x872
def lynx0LLLLLLLHLLHTree : Tree 7 :=
  (.leaf 0x5bc5010c6000000000000000019cc101d0186a00022c)
theorem lynx0LLLLLLLHLLHRun : lynx0LLLLLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLLTree : Tree 7 :=
  .fork 1 0x872 lynx0LLLLLLLHLLLTree lynx0LLLLLLLHLLHTree
theorem lynx0LLLLLLLHLLRun : lynx0LLLLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLLRun,lynx0LLLLLLLHLLHRun⟩

def lynx0LLLLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLBox 0 0xbf68

def lynx0LLLLLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHBox 2 0x61a

def lynx0LLLLLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLBox 6 0x830e

def lynx0LLLLLLLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLBox 0 0x11f1c

def lynx0LLLLLLLHLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLBox 4 0x61a8
def lynx0LLLLLLLHLHLLLLTree : Tree 7 :=
  (.leaf 0x175300f837edfd000000000000000153d8186a000581)
theorem lynx0LLLLLLLHLHLLLLRun : lynx0LLLLLLLHLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLBox 4 0x61a8

def lynx0LLLLLLLHLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLHBox 6 0x4187

def lynx0LLLLLLLHLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLHLBox 3 0x124f8

def lynx0LLLLLLLHLHLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLHLLBox 5 0x13fb

def lynx0LLLLLLLHLHLLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLHLLLBox 0 0xef42

def lynx0LLLLLLLHLHLLLHLLLLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLHLLLLBox 4 0x927c
def lynx0LLLLLLLHLHLLLHLLLLLTree : Tree 7 :=
  (.leaf 0x10828573801f2700000000001368c186a000569)
theorem lynx0LLLLLLLHLHLLLHLLLLLRun : lynx0LLLLLLLHLHLLLHLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLHLLLHLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLHLLLLBox 4 0x927c

def lynx0LLLLLLLHLHLLLHLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHLLLHLLLLHBox 6 0x20c3
def lynx0LLLLLLLHLHLLLHLLLLHLTree : Tree 7 :=
  (Bits.readTree 11 0x1ef01c138c400000162f4474a061a800126c30d0143ba8029fb80000033c188e940c350002b307a61206b490000006a6f11d28186a0005d00f21d408754000000d1a023a5030d40009ec19e086496044c7000000699111d28186a0005640f9d720a7fe000000d23c23a5030d4000b321063800000144900000033c188e940c3500039f0417e3491204932000000ef6a23a5030d4002dfe1fe888177057f10000006df211d28186a0002b00009d00030d301670004392023100cb5e102ec0011bb603b500dbba4c311847d1900000068d011d28186a0004f60c3eb78623081324000000e4f223a5030d4000ac20013a0008724019e01b774803160020c2fb1180ddd0219900000000001368c186a0005a00009d00aae6506f000d755107ab00127b60874000872208a600f4244)
theorem lynx0LLLLLLLHLHLLLHLLLLHLRun : lynx0LLLLLLLHLHLLLHLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLHLLLHLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLHLLLLHBox 6 0x20c3
def lynx0LLLLLLLHLHLLLHLLLLHHTree : Tree 7 :=
  (Bits.readTree 8 0xf13d000000000000a96e23a5030d40009361e840000001540000000625c11d28186a0000000c75c18540000000000033c188e940c350002b3074e4700000000000669911d28186a0005d008b2f800003853980000000000321c88e940c350002b087585800000000000669111d28186a0004f60825c32938000000000019bc8474a061a8001d083f22f98f000000000000e0a623a5030d4000ac20013a000872402ce01b7748044400624afa6e7ff2600000000000000011d28186a00052a0009d00aae6503cc00d7551048700127b605500008722061900f4244)
theorem lynx0LLLLLLLHLHLLLHLLLLHHRun : lynx0LLLLLLLHLHLLLHLLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLLLHLLLLHTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLLLHLHLLLHLLLLHLTree lynx0LLLLLLLHLHLLLHLLLLHHTree
theorem lynx0LLLLLLLHLHLLLHLLLLHRun : lynx0LLLLLLLHLHLLLHLLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLHLLLLHLRun,lynx0LLLLLLLHLHLLLHLLLLHHRun⟩
def lynx0LLLLLLLHLHLLLHLLLLTree : Tree 7 :=
  .fork 4 0x927c lynx0LLLLLLLHLHLLLHLLLLLTree lynx0LLLLLLLHLHLLLHLLLLHTree
theorem lynx0LLLLLLLHLHLLLHLLLLRun : lynx0LLLLLLLHLHLLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLHLLLLLRun,lynx0LLLLLLLHLHLLLHLLLLHRun⟩

def lynx0LLLLLLLHLHLLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLHLLLBox 0 0xef42
def lynx0LLLLLLLHLHLLLHLLLHTree : Tree 7 :=
  (.leaf 0x80c0707ee7000000563411d28186a000636)
theorem lynx0LLLLLLLHLHLLLHLLLHRun : lynx0LLLLLLLHLHLLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLLLHLLLTree : Tree 7 :=
  .fork 0 0xef42 lynx0LLLLLLLHLHLLLHLLLLTree lynx0LLLLLLLHLHLLLHLLLHTree
theorem lynx0LLLLLLLHLHLLLHLLLRun : lynx0LLLLLLLHLHLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLHLLLLRun,lynx0LLLLLLLHLHLLLHLLLHRun⟩

def lynx0LLLLLLLHLHLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLHLLBox 5 0x13fb
def lynx0LLLLLLLHLHLLLHLLHTree : Tree 7 :=
  (.leaf 0xdb78bfc7034da000000586e11d28186a00056c)
theorem lynx0LLLLLLLHLHLLLHLLHRun : lynx0LLLLLLLHLHLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLLLHLLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLLLHLHLLLHLLLTree lynx0LLLLLLLHLHLLLHLLHTree
theorem lynx0LLLLLLLHLHLLLHLLRun : lynx0LLLLLLLHLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLHLLLRun,lynx0LLLLLLLHLHLLLHLLHRun⟩

def lynx0LLLLLLLHLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLHLBox 3 0x124f8
def lynx0LLLLLLLHLHLLLHLHTree : Tree 7 :=
  (.leaf 0x73da203dc7000000573111d28186a000407)
theorem lynx0LLLLLLLHLHLLLHLHRun : lynx0LLLLLLLHLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLLLHLTree : Tree 7 :=
  .fork 3 0x124f8 lynx0LLLLLLLHLHLLLHLLTree lynx0LLLLLLLHLHLLLHLHTree
theorem lynx0LLLLLLLHLHLLLHLRun : lynx0LLLLLLLHLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLHLLRun,lynx0LLLLLLLHLHLLLHLHRun⟩

def lynx0LLLLLLLHLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLLHBox 6 0x4187
def lynx0LLLLLLLHLHLLLHHTree : Tree 7 :=
  (Bits.readTree 6 0xe79ca000000000009ee023a5030d400080e1911c000021922c000000000014758474a061a80015b03dd0300000000000283208e940c3500031b06608000003cda680000000000260588e940c350002b087ace70000000000050f911d28186a00049b0f7230000075b77000000000004eec11d28186a000561000b400f4244016f00624a797d3000007df4a0000000000000001368c186a000569000b400927c5032f00ef42103ea0013fb604c90124f84)
theorem lynx0LLLLLLLHLHLLLHHRun : lynx0LLLLLLLHLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLLLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLLLHLHLLLHLTree lynx0LLLLLLLHLHLLLHHTree
theorem lynx0LLLLLLLHLHLLLHRun : lynx0LLLLLLLHLHLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLHLRun,lynx0LLLLLLLHLHLLLHHRun⟩
def lynx0LLLLLLLHLHLLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLHLHLLLLTree lynx0LLLLLLLHLHLLLHTree
theorem lynx0LLLLLLLHLHLLLRun : lynx0LLLLLLLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLLRun,lynx0LLLLLLLHLHLLLHRun⟩

def lynx0LLLLLLLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLLBox 0 0x11f1c
def lynx0LLLLLLLHLHLLHTree : Tree 7 :=
  (.leaf 0x77b10097cc000000495611d28186a0006ee)
theorem lynx0LLLLLLLHLHLLHRun : lynx0LLLLLLLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLHLHLLLTree lynx0LLLLLLLHLHLLHTree
theorem lynx0LLLLLLLHLHLLRun : lynx0LLLLLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLLRun,lynx0LLLLLLLHLHLLHRun⟩

def lynx0LLLLLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHLBox 6 0x830e
def lynx0LLLLLLLHLHLHTree : Tree 7 :=
  (.leaf 0x4a440000089249000000000002cec113a6186a000533)
theorem lynx0LLLLLLLHLHLHRun : lynx0LLLLLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLHLHLLTree lynx0LLLLLLLHLHLHTree
theorem lynx0LLLLLLLHLHLRun : lynx0LLLLLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLLRun,lynx0LLLLLLLHLHLHRun⟩

def lynx0LLLLLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHBox 2 0x61a

def lynx0LLLLLLLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHHBox 6 0x830e
def lynx0LLLLLLLHLHHLTree : Tree 7 :=
  (Bits.readTree 10 0x233a08e940c3500174b85a304074061a800cc5435bf000000000000000000000208d88e940c35001cb20005980927c243f800000163bc474a061a800db6829d708e940c35001a5305ad111d28186a00384408e6800000000000000028d388e940c35001e650004e807a12261e6200000081c211d28186a002f56000750008722c4000000004cc8000003e1488e940c3500124106220000000cc18000001f488474a061a800d040002740021c88059803d091008e400830de8520000000000000000000026d1830d400719a0013a0124f8a088c01de8430148000000a1f623a5030d4006ab213540000005487000000509911d28186a003e5d0009d00ef42101410013fb6062e0124f8406cf004187783b50000000000000000000000000153d8186a0032ae000b40061a850907011f1c1)
theorem lynx0LLLLLLLHLHHLRun : lynx0LLLLLLLHLHHLTree.run (check lynx0Rule) lynx0LLLLLLLHLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHHBox 6 0x830e

def lynx0LLLLLLLHLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHHHBox 0 0x11f1c

def lynx0LLLLLLLHLHHHLLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHHHLBox 4 0x61a8
def lynx0LLLLLLLHLHHHLLTree : Tree 7 :=
  (.leaf 0x3a405db200000000000000000000000001368c186a002d28)
theorem lynx0LLLLLLLHLHHHLLRun : lynx0LLLLLLLHLHHHLLTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLHHHLHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHHHLBox 4 0x61a8

def lynx0LLLLLLLHLHHHLHLBox : Block 7 := Tree.lower lynx0LLLLLLLHLHHHLHBox 6 0xc495
def lynx0LLLLLLLHLHHHLHLTree : Tree 7 :=
  (Bits.readTree 6 0x3ae44074061a800c4ec2d404074061a800b72c2088203a030d400654c1b78400000000000000000000020084074061a800d110002cc03d09136f500000000000000000000004e2080e80c35001ae6800598051e8becbf000000000000000000000000011d28186a003149000b300927c502ea00ef42185b800000000000000000000000001035f186a0035b9000b40013fb604420124f84)
theorem lynx0LLLLLLLHLHHHLHLRun : lynx0LLLLLLLHLHHHLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLLHLHHHLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHHHLHBox 6 0xc495
def lynx0LLLLLLLHLHHHLHHTree : Tree 7 :=
  (Bits.readTree 7 0x4034000000000000000000000000001edc4074061a800c388213000000000000000000000000000264080e80c3500162f84c1048fe8000000000000000000001100080e80c35000dad8572026ca800001eaed800000000001125880e80c35000e2400062000439160709cc700000000000000000000022d5101d0186a001df60d8413642000006d9a2000000000003f14203a030d4003d88001860010e44036401e84892d940000000000000000000004d40203a030d400389018fbc00000e2bb40000000000097504074061a8007120002cc0021c8a766c0000000000000000000009dd84074061a8007b4c2809000000d78f8000000000008c504074061a8007b10002d00021c88065003d09100d4c039561e2d03091800000000000000000000000008e940c350017740006180493e284000077a10ed1800000000000000000000000001032c186a003378000b30013fb609ce0124f84)
theorem lynx0LLLLLLLHLHHHLHHRun : lynx0LLLLLLLHLHHHLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHHHLHTree : Tree 7 :=
  .fork 6 0xc495 lynx0LLLLLLLHLHHHLHLTree lynx0LLLLLLLHLHHHLHHTree
theorem lynx0LLLLLLLHLHHHLHRun : lynx0LLLLLLLHLHHHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHHHLHLRun,lynx0LLLLLLLHLHHHLHHRun⟩
def lynx0LLLLLLLHLHHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLLHLHHHLLTree lynx0LLLLLLLHLHHHLHTree
theorem lynx0LLLLLLLHLHHHLRun : lynx0LLLLLLLHLHHHLTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHHHLLRun,lynx0LLLLLLLHLHHHLHRun⟩

def lynx0LLLLLLLHLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLLHLHHHBox 0 0x11f1c
def lynx0LLLLLLLHLHHHHTree : Tree 7 :=
  (.leaf 0x10b101d0186a002733)
theorem lynx0LLLLLLLHLHHHHRun : lynx0LLLLLLLHLHHHHTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHLHHHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLLLHLHHHLTree lynx0LLLLLLLHLHHHHTree
theorem lynx0LLLLLLLHLHHHRun : lynx0LLLLLLLHLHHHTree.run (check lynx0Rule) lynx0LLLLLLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHHHLRun,lynx0LLLLLLLHLHHHHRun⟩
def lynx0LLLLLLLHLHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLLHLHHLTree lynx0LLLLLLLHLHHHTree
theorem lynx0LLLLLLLHLHHRun : lynx0LLLLLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHHLRun,lynx0LLLLLLLHLHHHRun⟩
def lynx0LLLLLLLHLHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLLLHLHLTree lynx0LLLLLLLHLHHTree
theorem lynx0LLLLLLLHLHRun : lynx0LLLLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLHLRun,lynx0LLLLLLLHLHHRun⟩
def lynx0LLLLLLLHLTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLLLHLLTree lynx0LLLLLLLHLHTree
theorem lynx0LLLLLLLHLRun : lynx0LLLLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLLRun,lynx0LLLLLLLHLHRun⟩

def lynx0LLLLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLLHBox 1 0x10e5
def lynx0LLLLLLLHHTree : Tree 7 :=
  (.leaf 0x17000bfa011d800000000000000000b77101d0186a000000)
theorem lynx0LLLLLLLHHRun : lynx0LLLLLLLHHTree.run (check lynx0Rule) lynx0LLLLLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLLHTree : Tree 7 :=
  .fork 1 0x10e5 lynx0LLLLLLLHLTree lynx0LLLLLLLHHTree
theorem lynx0LLLLLLLHRun : lynx0LLLLLLLHTree.run (check lynx0Rule) lynx0LLLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLHLRun,lynx0LLLLLLLHHRun⟩
def lynx0LLLLLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLLLLLLTree lynx0LLLLLLLHTree
theorem lynx0LLLLLLLRun : lynx0LLLLLLLTree.run (check lynx0Rule) lynx0LLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLLRun,lynx0LLLLLLLHRun⟩

def lynx0LLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLLBox 2 0xc35

def lynx0LLLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLLHBox 0 0xbf68

def lynx0LLLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLLHLBox 3 0xc350
def lynx0LLLLLLHLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c3118000000000000000101d0186a0186a0)
theorem lynx0LLLLLLHLLRun : lynx0LLLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLLHLBox 3 0xc350

def lynx0LLLLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLHLHBox 0 0x5fb4

def lynx0LLLLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLLHLHLBox 0 0x2fda
def lynx0LLLLLLHLHLLTree : Tree 7 :=
  (Bits.readTree 10 0x2c5d2000000000000000083cbc01a7c4074061a80046803dea8119400000000000000000dba880e80c3500000006316600000000000000009a7a23bee203a030d401571c0016c0021ca540001c0493e130b73801152560510000000000062fd101d0186a0038f70cfc4800002239c00000000000329c880e80c350020fd8615f9c02d42ae1000000000000170f623a5030d40078a2001680010e45862318623186230000000000000000203a030d4030d400017002ab9880394004186f723402b9aba8ba00000000000000026d1830d4005842001680124f8a07160027f6c08d60021ca540001c0493e10134001061dfe670103d0000000000000000000009b46009c4009c4040daa00000000000000007d6f000001368c186a009763000b70010e52a0000e0249f0985b5480b02b286380000000000000009b4600d4400be60005a00087295000070124f8401190041877030e0061a8509fe00830e7)
theorem lynx0LLLLLLHLHLLRun : lynx0LLLLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLLHLHLBox 0 0x2fda

def lynx0LLLLLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLLHLHLHBox 6 0x830e
def lynx0LLLLLLHLHLHLTree : Tree 7 :=
  (Bits.readTree 4 0xe8ba045a00000000000000000343a203a030d40000001258c0000000000000000000008c70101d0186a008261000b50010e52c3118c3118c3118000000000000000101d0186a0186a0000b80124f84c274500ade00000000000000005f19880e80c35004da38005980087296188c6188c6188c000000000000000080e80c3500c3500005c00927c200e48020c3bc90ec00000000000000000000000004da3061a802549030c4630c4630c4600000000000000004da3061a8061a80002e00493e12090000000000000000000001368c186a00b5870009e004187702630061a85)
theorem lynx0LLLLLLHLHLHLRun : lynx0LLLLLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLLHLHLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLHLHLHBox 6 0x830e
def lynx0LLLLLLHLHLHHTree : Tree 7 :=
  (Bits.readTree 4 0x2658a1280000000000000000000000654880e80c350000000765040000000000000000e640171704074061a801a6ec002d4004394b0c4630c4630c4600000000000000004074061a8061a80002e00493e1269e000cec000000000000000025f2203a030d400000019c2700000000000000001f3806e41101d0186a007229000b50010e52c3118c3118c3118000000000000000101d0186a0186a0000b80124f84027a00c49579d18400000000000000012c98000004da3061a801c7e826b6e000000000000000000000000026d1803fcc0392a12e04000000000000000008fc000001368c186a00835c000b50010e52c3118c3118c31180000000000000001368c186a0186a0000b80124f84027a00c4957035c0061a85)
theorem lynx0LLLLLLHLHLHHRun : lynx0LLLLLLHLHLHHTree.run (check lynx0Rule) lynx0LLLLLLHLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLHLHLHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLHLHLHLTree lynx0LLLLLLHLHLHHTree
theorem lynx0LLLLLLHLHLHRun : lynx0LLLLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLHLHLRun,lynx0LLLLLLHLHLHHRun⟩
def lynx0LLLLLLHLHLTree : Tree 7 :=
  .fork 0 0x2fda lynx0LLLLLLHLHLLTree lynx0LLLLLLHLHLHTree
theorem lynx0LLLLLLHLHLRun : lynx0LLLLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLHLLRun,lynx0LLLLLLHLHLHRun⟩

def lynx0LLLLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLLHLHBox 0 0x5fb4

def lynx0LLLLLLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLLHLHHBox 3 0x124f8
def lynx0LLLLLLHLHHLTree : Tree 7 :=
  (Bits.readTree 6 0x1905ce30000000000000000000000dd0080e80c350018f286050ce530000000000000000000002603101d0186a004ead08baee00000000000000000000026c0101d0186a002cf5000b8008f8e1b1b4800000000000000000000100d080e80c3500232c8005a8009fdb0144000872945500000000000000000000001425080e80c3500208e845644000000000000000000000b7b84074061a8013c982de720000000000000000000005584203a030d40094580016a0027f6c032c0021ca404ec01892afb39b00000000000000000000000001368c186a004aa00c39d800000000000000000000000009b460c350029c60005a80624ab80cb0030d42cf2e023f40000000000000000627c203a030d400850c16ba0000000000000000000002474080e80c3500398e876d28039b80000000000000002cd5880e80c350035470005a0047c70fa9e0170e00000000000000003a1b101d0186a005c72000b30013fb602710010e52b344000018623000000075aa203a030d400850c10910000000000000000270c080e80c350034680004f000872900b48020c3beca4019c5000000000000000000001368c186a006aa1000b30061a8505c300830e7)
theorem lynx0LLLLLLHLHHLRun : lynx0LLLLLLHLHHLTree.run (check lynx0Rule) lynx0LLLLLLHLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLLHLHHBox 3 0x124f8

def lynx0LLLLLLHLHHHLBox : Block 7 := Tree.lower lynx0LLLLLLHLHHHBox 6 0x830e
def lynx0LLLLLLHLHHHLTree : Tree 7 :=
  (Bits.readTree 3 0x68fc00000000000000000000034c8203a030d4000000140984074061a801fcd00013c004394b0bc60203a030d40104fc0009e0021ca4010200830ef368c186a007faf0003d0061a85)
theorem lynx0LLLLLLHLHHHLRun : lynx0LLLLLLHLHHHLTree.run (check lynx0Rule) lynx0LLLLLLHLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHLHHHHBox : Block 7 := Tree.upper lynx0LLLLLLHLHHHBox 6 0x830e

def lynx0LLLLLLHLHHHHLBox : Block 7 := Tree.lower lynx0LLLLLLHLHHHHBox 4 0x61a8
def lynx0LLLLLLHLHHHHLTree : Tree 7 :=
  (Bits.readTree 2 0x2ea80d54e000000000000000000000000026d1804c2404c2416810000000000000000000000000000001368c186a0077ff000c50010e52d54e000000000000000000000000026d1804c2404c241368c186a007c310003d0010e52011c00c4957)
theorem lynx0LLLLLLHLHHHHLRun : lynx0LLLLLLHLHHHHLTree.run (check lynx0Rule) lynx0LLLLLLHLHHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHLHHHHHBox : Block 7 := Tree.upper lynx0LLLLLLHLHHHHBox 4 0x61a8
def lynx0LLLLLLHLHHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x142e02be00000000000000000000000d3f101d0186a00000008d1804b300000000000000000000016ca080e80c350030618006280087295a447f200000000000000000000002de84074061a8000000341e02fb00000000000000000000009550203a030d400e8c814fe090f3000000000000000000000500a101d0186a0042860c90831a58000000000000000000005049080e80c3500420300062800439100db00aae62728800000000000000000000094c2203a030d400dce6121e6000000000000000000000a806203a030d400850c19bf000000000000000000000275d44074061a801faec002cc0021c88064c055731009c4039561e850261880000000000000000000000000474a061a8017e80003100249f1418d000439481c84023e3876200fbf40000000000000000000002c184074061a800000031a005710000000000000000000000a9904074061a80180ec20b0d3ce000000000000000000000366a101d0186a005bfd000c2008f8e101b20010e5202a20013fb6c3cc0000000000000000000004da84074061a80000003ee2101d0186a007aae0004e0010e52012c00c4957)
theorem lynx0LLLLLLHLHHHHHRun : lynx0LLLLLLHLHHHHHTree.run (check lynx0Rule) lynx0LLLLLLHLHHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLHLHHHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLLLLHLHHHHLTree lynx0LLLLLLHLHHHHHTree
theorem lynx0LLLLLLHLHHHHRun : lynx0LLLLLLHLHHHHTree.run (check lynx0Rule) lynx0LLLLLLHLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLHHHHLRun,lynx0LLLLLLHLHHHHHRun⟩
def lynx0LLLLLLHLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLLHLHHHLTree lynx0LLLLLLHLHHHHTree
theorem lynx0LLLLLLHLHHHRun : lynx0LLLLLLHLHHHTree.run (check lynx0Rule) lynx0LLLLLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLHHHLRun,lynx0LLLLLLHLHHHHRun⟩
def lynx0LLLLLLHLHHTree : Tree 7 :=
  .fork 3 0x124f8 lynx0LLLLLLHLHHLTree lynx0LLLLLLHLHHHTree
theorem lynx0LLLLLLHLHHRun : lynx0LLLLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLHHLRun,lynx0LLLLLLHLHHHRun⟩
def lynx0LLLLLLHLHTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLLLLHLHLTree lynx0LLLLLLHLHHTree
theorem lynx0LLLLLLHLHRun : lynx0LLLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLHLRun,lynx0LLLLLLHLHHRun⟩
def lynx0LLLLLLHLTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLLLLHLLTree lynx0LLLLLLHLHTree
theorem lynx0LLLLLLHLRun : lynx0LLLLLLHLTree.run (check lynx0Rule) lynx0LLLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLLRun,lynx0LLLLLLHLHRun⟩

def lynx0LLLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLLHBox 0 0xbf68

def lynx0LLLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLLHHBox 3 0xc350
def lynx0LLLLLLHHLTree : Tree 7 :=
  (Bits.readTree 6 0x23c8430d400c3501217c186a00744d0003d00830e799306f670000000000000000000000000101d0186a005439088104cbc00000000000000000000014d0101d0186a006936000c40010e52c3118c3118000000000000000000001368c17213141ce000b80061a84e6700000000000000001141101d0186a0056640a3920000000000000000000003ad0203a030d400d854001660021ca586231862300000000000000000000026d182deb62a0420017000c350804be01892af0f200b7803c120000000000000000000026d1830d40097c60018800c350bb9600000000000000000f58203a030d400c33219f400000000000000004e90203a030d400de22001380021ca5736f0c460000000000000000000004da3061a8061a80002cc0186a13150000001b5e400000161d8474a061a801abf82d740000000000000001f1d0474a061a801eba800270004394b0c4630c460048723a4000000000000474a061a8061a80002e00186a10092001061de598000000000000000000001368c186a0050060009e0061a85058100830e70bc0011f1c1)
theorem lynx0LLLLLLHHLRun : lynx0LLLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLLHHBox 3 0xc350
def lynx0LLLLLLHHHTree : Tree 7 :=
  (Bits.readTree 6 0x2d200000000000000000000000000000021ff630d4008ba81742000000000000000000000000000d3f101d0186a000000080680000000000000000000000000130f080e80c3500277900062800872943a01dce0000000000000000000000dcd080e80c35002143046101fea000000000000000000000151d101d0186a005667000c30010e5201b30124f848c128c35002fb4840b80000000000000000000002ae7101d0186a0042860d5c00000000000000000000005d5c4074061a8016200002c8004394806440493e1007e8031255f5e00000000000000000000000000000009b460c35002c00800618030d428355008f8e0c4d7461a8014fc022ca630d400c60011856186a006e680003d0124f84d99a00000000002270c30d400eca0000ee00830ef368c186a005f8c0003d0061a8501b2011f1c1021b00830e7)
theorem lynx0LLLLLLHHHRun : lynx0LLLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLLHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLLLLHHLTree lynx0LLLLLLHHHTree
theorem lynx0LLLLLLHHRun : lynx0LLLLLLHHTree.run (check lynx0Rule) lynx0LLLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHHLRun,lynx0LLLLLLHHHRun⟩
def lynx0LLLLLLHTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLLHLTree lynx0LLLLLLHHTree
theorem lynx0LLLLLLHRun : lynx0LLLLLLHTree.run (check lynx0Rule) lynx0LLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLHLRun,lynx0LLLLLLHHRun⟩
def lynx0LLLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx0LLLLLLLTree lynx0LLLLLLHTree
theorem lynx0LLLLLLRun : lynx0LLLLLLTree.run (check lynx0Rule) lynx0LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLLRun,lynx0LLLLLLHRun⟩

def lynx0LLLLLHBox : Block 7 := Tree.upper lynx0LLLLLBox 4 0xc350

def lynx0LLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLHBox 4 0x124f8

def lynx0LLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLBox 2 0xc35

def lynx0LLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLBox 4 0xf424

def lynx0LLLLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLBox 1 0x10e5

def lynx0LLLLLHLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLBox 3 0xc350

def lynx0LLLLLHLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLBox 0 0xbf68
def lynx0LLLLLHLLLLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c31180000000000186a011d28186a000ac2)
theorem lynx0LLLLLHLLLLLLRun : lynx0LLLLLHLLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLBox 0 0xbf68

def lynx0LLLLLHLLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHBox 2 0x61a

def lynx0LLLLLHLLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLBox 4 0xdbba

def lynx0LLLLLHLLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLBox 0 0x11f1c

def lynx0LLLLLHLLLLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLBox 6 0x830e

def lynx0LLLLLHLLLLLHLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLBox 2 781
def lynx0LLLLLHLLLLLHLLLLLTree : Tree 7 :=
  (.leaf 0x264284c370351c00000186a011d28186a0002b8)
theorem lynx0LLLLLHLLLLLHLLLLLRun : lynx0LLLLLHLLLLLHLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLBox 2 781

def lynx0LLLLLHLLLLLHLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHBox 6 0x4187

def lynx0LLLLLHLLLLLHLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLBox 3 0x61a8
def lynx0LLLLLHLLLLLHLLLLHLLTree : Tree 7 :=
  (.leaf 0xc3118c31180000055d2300000186a011d28186a00a46d)
theorem lynx0LLLLLHLLLLLHLLLLHLLRun : lynx0LLLLLHLLLLLHLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLBox 3 0x61a8

def lynx0LLLLLHLLLLLHLLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLHBox 5 0x13fb

def lynx0LLLLLHLLLLLHLLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLHLBox 0 0xef42

def lynx0LLLLLHLLLLLHLLLLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLHLLBox 6 0x20c3

def lynx0LLLLLHLLLLLHLLLLHLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLHLLLBox 3 0x927c
def lynx0LLLLLHLLLLLHLLLLHLHLLLLTree : Tree 7 :=
  (.leaf 0xc3118c311800000933b7000001869f11d28186a00dee3)
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLLRun : lynx0LLLLLHLLLLLHLLLLHLHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHLLLLHLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLHLLLBox 3 0x927c

def lynx0LLLLLHLLLLLHLLLLHLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLHLLLHBox 1 0x872

def lynx0LLLLLHLLLLLHLLLLHLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHLHLLLHLBox 5 0x127b
def lynx0LLLLLHLLLLLHLLLLHLHLLLHLLTree : Tree 7 :=
  (Bits.readTree 4 0x7b300000006cec0000061a7c474a061a8007ce430812f0c4630c4600000061a80474a061a8006c3c002780010e4a278b65a7c311800000186a011d28186a0016d4086e70c4630c4600000061a80474a061a8006fb0002780010e4805a002ab9900990004185e2bf0918002f9f00000186a011d28186a0013d408a6914090138500000061a80474a061a8004a60002780010e4a80003805573261079e188c6188c000000c35008e940c35000edb8004f00021c950000700aae640103001061702ca00d7551)
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLHLLRun : lynx0LLLLLHLLLLLHLLLLHLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHLLLLHLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLHLLLHLBox 5 0x127b
def lynx0LLLLLHLLLLLHLLLLHLHLLLHLHTree : Tree 7 :=
  (Bits.readTree 4 0x3c8600000017d20000030d4023a5030d4003dde187d330c4630c4600000061a80474a061a8006d28002740010e4a151c3118c311800000186a011d28186a001687085770c462233a80000061a80474a061a8005400002780010e4805a002ab990098c004185e1303cde503ec600000186a011d28186a001223083012cfe81113c0000061a80474a061a80047d8002780010e4a8000380557326102e6188c6188c000000c35008e940c35000ef60004f00021c950000700aae640103001061702ca00d7551)
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLHLHRun : lynx0LLLLLHLLLLLHLLLLHLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLLHLHLLLHLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLHLLLLLHLLLLHLHLLLHLLTree lynx0LLLLLHLLLLLHLLLLHLHLLLHLHTree
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLHLRun : lynx0LLLLLHLLLLLHLLLLHLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLHLLLHLLRun,lynx0LLLLLHLLLLLHLLLLHLHLLLHLHRun⟩

def lynx0LLLLLHLLLLLHLLLLHLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLHLLLHBox 1 0x872
def lynx0LLLLLHLLLLLHLLLLHLHLLLHHTree : Tree 7 :=
  (.leaf 0x2fd5000000573100000186a011d28186a000000)
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLHHRun : lynx0LLLLLHLLLLLHLLLLHLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLLHLHLLLHTree : Tree 7 :=
  .fork 1 0x872 lynx0LLLLLHLLLLLHLLLLHLHLLLHLTree lynx0LLLLLHLLLLLHLLLLHLHLLLHHTree
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLHRun : lynx0LLLLLHLLLLLHLLLLHLHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLHLLLHLRun,lynx0LLLLLHLLLLLHLLLLHLHLLLHHRun⟩
def lynx0LLLLLHLLLLLHLLLLHLHLLLTree : Tree 7 :=
  .fork 3 0x927c lynx0LLLLLHLLLLLHLLLLHLHLLLLTree lynx0LLLLLHLLLLLHLLLLHLHLLLHTree
theorem lynx0LLLLLHLLLLLHLLLLHLHLLLRun : lynx0LLLLLHLLLLLHLLLLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLHLLLLRun,lynx0LLLLLHLLLLLHLLLLHLHLLLHRun⟩

def lynx0LLLLLHLLLLLHLLLLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLHLLBox 6 0x20c3
def lynx0LLLLLHLLLLLHLLLLHLHLLHTree : Tree 7 :=
  (Bits.readTree 7 0x2ef3000000000000000186a011d28186a0000000f4a8085480000000000c35008e940c35000f02847f81e4c4000000000030d4023a5030d40038460013c01aeaa3ee6000000000000000186a011d28186a001e6c0db811a08000000000000000c35008e940c35000f488457015336000000000030d4023a5030d400269a116f9ee9d00000000000c35008e940c3500094c0004f00021c950000700aae64019b0031257027400d7551033d00127b604d00008722c3118c31180000058bf700000186a011d28186a00cff5000b800927c4)
theorem lynx0LLLLLHLLLLLHLLLLHLHLLHRun : lynx0LLLLLHLLLLLHLLLLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLLHLHLLTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLHLLLLLHLLLLHLHLLLTree lynx0LLLLLHLLLLLHLLLLHLHLLHTree
theorem lynx0LLLLLHLLLLLHLLLLHLHLLRun : lynx0LLLLLHLLLLLHLLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLHLLLRun,lynx0LLLLLHLLLLLHLLLLHLHLLHRun⟩

def lynx0LLLLLHLLLLLHLLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLHLBox 0 0xef42
def lynx0LLLLLHLLLLLHLLLLHLHLHTree : Tree 7 :=
  (Bits.readTree 3 0xed90000000000000000c35008e940c350000000737416b58000000000061a80474a061a8006ed0002740021c8bfaa00000000000000030d4023a5030d40034d01f88059910000000000186a011d28186a001d700009d0008722016600927c4ed90000002d53000000c35008e940c35000000074f8038981334c0000061a80474a061a8007660002740021c8bf88000001343c0000030d4023a5030d40036c41f7202aa90513700000186a011d28186a001f870009d0008722016600927c402f80020c37)
theorem lynx0LLLLLHLLLLLHLLLLHLHLHRun : lynx0LLLLLHLLLLLHLLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLLHLHLTree : Tree 7 :=
  .fork 0 0xef42 lynx0LLLLLHLLLLLHLLLLHLHLLTree lynx0LLLLLHLLLLLHLLLLHLHLHTree
theorem lynx0LLLLLHLLLLLHLLLLHLHLRun : lynx0LLLLLHLLLLLHLLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLHLLRun,lynx0LLLLLHLLLLLHLLLLHLHLHRun⟩

def lynx0LLLLLHLLLLLHLLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHLHBox 5 0x13fb
def lynx0LLLLLHLLLLLHLLLLHLHHTree : Tree 7 :=
  (Bits.readTree 4 0x39160fdba000000000030d4023a5030d4000000192d32e9e0000000000186a011d28186a0015d50009d0008722fd40877e00000000000c35008e940c35000c4587cf8a12e4000000000061a80474a061a800622c002740021c8805980249f138ea17f120b4680000030d4023a5030d400000018bc3c81e06dc200000186a011d28186a0015d50009d0008722fbc8da9b84a07800000c35008e940c35000c4587bfcd89141b9a40000061a80474a061a800622c002740021c8805980249f100be000830deb4107e250000000000186a011d28186a0000000f34aa09b80000000000c35008e940c3500093b8004e80043916188c6188c0000000000000000c35008e940c35005f3e8005c00493e259ca0749e07ff60000030d4023a5030d40000001e435c4eb0727a00000186a011d28186a0012770009d0008722c3118c31180000088e98000001869f11d28186a00e057000b800927c4024b0020c3704c200ef421)
theorem lynx0LLLLLHLLLLLHLLLLHLHHRun : lynx0LLLLLHLLLLLHLLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLLHLHTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLHLLLLLHLLLLHLHLTree lynx0LLLLLHLLLLLHLLLLHLHHTree
theorem lynx0LLLLLHLLLLLHLLLLHLHRun : lynx0LLLLLHLLLLLHLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLHLRun,lynx0LLLLLHLLLLLHLLLLHLHHRun⟩
def lynx0LLLLLHLLLLLHLLLLHLTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLHLLLLLHLLLLHLLTree lynx0LLLLLHLLLLLHLLLLHLHTree
theorem lynx0LLLLLHLLLLLHLLLLHLRun : lynx0LLLLLHLLLLLHLLLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLLRun,lynx0LLLLLHLLLLLHLLLLHLHRun⟩

def lynx0LLLLLHLLLLLHLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHBox 6 0x4187

def lynx0LLLLLHLLLLLHLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHHBox 3 0x61a8
def lynx0LLLLLHLLLLLHLLLLHHLTree : Tree 7 :=
  (.leaf 0xc3118c31180000000000000001869f11d28186a008ad4)
theorem lynx0LLLLLHLLLLLHLLLLHHLRun : lynx0LLLLLHLLLLLHLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHHBox 3 0x61a8

def lynx0LLLLLHLLLLLHLLLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHLLLLHHHBox 5 0x13fb
def lynx0LLLLLHLLLLLHLLLLHHHLTree : Tree 7 :=
  (Bits.readTree 5 0x1f27a0000000000000000000030d4023a5030d40000001d6640000000000000000000030d4023a5030d40032da001680010e4587f4050d000000000000000061a80474a061a800622c24632000003413c000000000030d4023a5030d40031160016a0010e4403280124f89dd3000000000000000186a011d28186a0000000fc3c00000000000000000000186a011d28186a0019ac000b40008722801c0a214000000000061a80474a061a80062203f5615f46000000000030d4023a5030d40037b40013a0010e4402ce0124f88062000c494f7b1000000000000000000000186a011d28186a0000000c002000000f6dc80000000000c35008e940c3500093b8005a80043916188c6188c0000000000000000c34f88e940c350057fb0005c00493e2725c0a64800000000000000061a80474a061a80000002c7a4000004be7e000000000030d4023a5030d40024ee1901d00000000000000000000186a011d28186a001768000b500127b601960008722c3118c31180000000000000001869f11d28186a00b4ef000b800927c4035700624a705fd00ef421)
theorem lynx0LLLLLHLLLLLHLLLLHHHLRun : lynx0LLLLLHLLLLLHLLLLHHHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHLLLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLLHHHBox 5 0x13fb
def lynx0LLLLLHLLLLLHLLLLHHHHTree : Tree 7 :=
  (Bits.readTree 4 0xcb5700000013450000000000186a011d28186a0000000cee10000028fb60000000000186a011d28186a001481000b40008722ed65000002f0bf0000000000186a011d28186a000fcf0eca00000031beb0000000000186a011d28186a0015d5000b40008722019400927c4e380652380000000000c35008e940c35000000068ce00000111e500000000000c35008e940c35000aea8005a000439177805aefc000000000061a80474a061a8005a1c3d15000000d1828000000000061a80474a061a8005754002d00021c8805f40249f100c98018929e63ce0000000000000000000030d4023a5030d400000011b4f00000365da0000000000186a011d28186a001277000b50008722c3118c31180000000000000001869f11d28186a00b455000b800927c4864004080108bc000000000030d4023a5030d4000000129600000034fde0000000000186a011d28186a001277000b50008722c3118c3118000000000000000186a011d28186a00b93c000b800927c4027800624a7051e00ef421)
theorem lynx0LLLLLHLLLLLHLLLLHHHHRun : lynx0LLLLLHLLLLLHLLLLHHHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLLHHHTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLHLLLLLHLLLLHHHLTree lynx0LLLLLHLLLLLHLLLLHHHHTree
theorem lynx0LLLLLHLLLLLHLLLLHHHRun : lynx0LLLLLHLLLLLHLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHHHLRun,lynx0LLLLLHLLLLLHLLLLHHHHRun⟩
def lynx0LLLLLHLLLLLHLLLLHHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLLLLHLLLLLHLLLLHHLTree lynx0LLLLLHLLLLLHLLLLHHHTree
theorem lynx0LLLLLHLLLLLHLLLLHHRun : lynx0LLLLLHLLLLLHLLLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHHLRun,lynx0LLLLLHLLLLLHLLLLHHHRun⟩
def lynx0LLLLLHLLLLLHLLLLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLHLLLLLHLLLLHLTree lynx0LLLLLHLLLLLHLLLLHHTree
theorem lynx0LLLLLHLLLLLHLLLLHRun : lynx0LLLLLHLLLLLHLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLHLRun,lynx0LLLLLHLLLLLHLLLLHHRun⟩
def lynx0LLLLLHLLLLLHLLLLTree : Tree 7 :=
  .fork 2 781 lynx0LLLLLHLLLLLHLLLLLTree lynx0LLLLLHLLLLLHLLLLHTree
theorem lynx0LLLLLHLLLLLHLLLLRun : lynx0LLLLLHLLLLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLLRun,lynx0LLLLLHLLLLLHLLLLHRun⟩

def lynx0LLLLLHLLLLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLLBox 6 0x830e
def lynx0LLLLLHLLLLLHLLLHTree : Tree 7 :=
  (.leaf 0xf1f900b236ab430000000000186a010f92186a00051f)
theorem lynx0LLLLLHLLLLLHLLLHRun : lynx0LLLLLHLLLLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLHLLLLLHLLLLTree lynx0LLLLLHLLLLLHLLLHTree
theorem lynx0LLLLLHLLLLLHLLLRun : lynx0LLLLLHLLLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLLRun,lynx0LLLLLHLLLLLHLLLHRun⟩

def lynx0LLLLLHLLLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLLBox 0 0x11f1c
def lynx0LLLLLHLLLLLHLLHTree : Tree 7 :=
  (Bits.readTree 8 0x75d8000026b4e8000000000061a80474a061a80026f02314d32680000000000c35008e940c350004de07669e8c42dc3c0000061a80474a061a800274022ce5c3be940000061a80474a061a80029542864c8b480000000000c35008e940c350004de04411e86a99800000c35008e940c3500040c075e800000259c80000061a7c474a061a8004e502db91d2fa1ae8c0000030d4023a5030d40013780013a0010e4402cc0124f880444004186e05d2029dec2074a0027f6c08d400830ee0a6201061cf69dac0200767800000186a011d28186a00105b0009d0061a84)
theorem lynx0LLLLLHLLLLLHLLHRun : lynx0LLLLLHLLLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLHLLLLLHLLLTree lynx0LLLLLHLLLLLHLLHTree
theorem lynx0LLLLLHLLLLLHLLRun : lynx0LLLLLHLLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLLRun,lynx0LLLLLHLLLLLHLLHRun⟩

def lynx0LLLLLHLLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHLBox 4 0xdbba
def lynx0LLLLLHLLLLLHLHTree : Tree 7 :=
  (.leaf 0x264284b650503300000186a0101d0186a000512)
theorem lynx0LLLLLHLLLLLHLHRun : lynx0LLLLLHLLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHLTree : Tree 7 :=
  .fork 4 0xdbba lynx0LLLLLHLLLLLHLLTree lynx0LLLLLHLLLLLHLHTree
theorem lynx0LLLLLHLLLLLHLRun : lynx0LLLLLHLLLLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLLRun,lynx0LLLLLHLLLLLHLHRun⟩

def lynx0LLLLLHLLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHBox 2 0x61a

def lynx0LLLLLHLLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHHBox 0 0x11f1c

def lynx0LLLLLHLLLLLHHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHHLBox 6 0x830e

def lynx0LLLLLHLLLLLHHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLLHHLLBox 6 0x4187
def lynx0LLLLLHLLLLLHHLLLTree : Tree 7 :=
  (Bits.readTree 6 0x9a40000000000000000c35008e940c35001eac06b5800000000000000061a80474a061a800af00346a00e14000000000030d4023a5030d4006bb60013a0010e45862318623000000b54920000030d3e23a5030d4024324001700124f89b2a000000414000000186a011d28186a002c880d0a0000000104000000c35008e940c35001c128004e80043916188c6188c000006188c000000c35008e940c3500a40e0005c00493e20125001061b82600077a10d0f400000328680000061a80474a061a800fa00240c000000000000000186a011d28186a0039940e590000002ddb800000c35008e940c3500166786bec00000219dc0000061a80474a061a800e4a8002740021c8bf8976188c000006188c000000c35008e940c3500a9188005b80493e20124801061b81898077a1081ee0009fdb43b8ac3118000003477500000186a011d28186a00ea4e000b70061a84)
theorem lynx0LLLLLHLLLLLHHLLLRun : lynx0LLLLLHLLLLLHHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLLHHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHHLLBox 6 0x4187
def lynx0LLLLLHLLLLLHHLLHTree : Tree 7 :=
  (Bits.readTree 6 0x269400000000000000030d4023a5030d40070d012c3500000000000000000000186a011d28186a002f950b61401f5e00000000000000030d4023a5030d400536e1821a0003400000000000000030d4023a5030d4006900001680010e45862318623000000000000000030d3e203a030d401e514001700124f8804ee00c494e06b001de843483000000000000000186a011d28186a00399b098d00154d000000000000000186a011d28186a0034ce000b400ef421017d0013fb6c3118c31180000000000000001869f11d28186a00b8e4000b80061a84)
theorem lynx0LLLLLHLLLLLHHLLHRun : lynx0LLLLLHLLLLLHHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLHLLLLLHHLLLTree lynx0LLLLLHLLLLLHHLLHTree
theorem lynx0LLLLLHLLLLLHHLLRun : lynx0LLLLLHLLLLLHHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHHLLLRun,lynx0LLLLLHLLLLLHHLLHRun⟩

def lynx0LLLLLHLLLLLHHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHHLBox 6 0x830e
def lynx0LLLLLHLLLLLHHLHTree : Tree 7 :=
  (Bits.readTree 4 0x7a6500000000000000000000186a0101d0186a0030050985c800000000000000000000c350080e80c350015408005a8077a10d04180000000000000000000061a804074061a800983c002d4004fedb0c4630c46000000000000000061a804490c61a80278a0002e00186a12023c0000000000000000000061a804074061a800d0e823b3c0000000000000000000030d40203a030d4005ade0016a01de84334fe0000000000000000000030d402122030d4006c0416f3900000000000000000000186a011d28186a002d53000b500ef42101950013fb6c3118c3118000000000000000186a011d28186a00acfd000b80061a84043a00c4957)
theorem lynx0LLLLLHLLLLLHHLHRun : lynx0LLLLLHLLLLLHHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLHLLLLLHHLLTree lynx0LLLLLHLLLLLHHLHTree
theorem lynx0LLLLLHLLLLLHHLRun : lynx0LLLLLHLLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHHLLRun,lynx0LLLLLHLLLLLHHLHRun⟩

def lynx0LLLLLHLLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLLHHBox 0 0x11f1c
def lynx0LLLLLHLLLLLHHHTree : Tree 7 :=
  (Bits.readTree 2 0x1e2780032000000000000000061a804074061a800c144289200000000000000030d40203a030d40062500013a01892af2fd000000000000000186a011d28186a003dda0009d00830e7)
theorem lynx0LLLLLHLLLLLHHHRun : lynx0LLLLLHLLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLLHHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLHLLLLLHHLTree lynx0LLLLLHLLLLLHHHTree
theorem lynx0LLLLLHLLLLLHHRun : lynx0LLLLLHLLLLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHHLRun,lynx0LLLLLHLLLLLHHHRun⟩
def lynx0LLLLLHLLLLLHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLHLLLLLHLTree lynx0LLLLLHLLLLLHHTree
theorem lynx0LLLLLHLLLLLHRun : lynx0LLLLLHLLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLHLRun,lynx0LLLLLHLLLLLHHRun⟩
def lynx0LLLLLHLLLLLTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLHLLLLLLTree lynx0LLLLLHLLLLLHTree
theorem lynx0LLLLLHLLLLLRun : lynx0LLLLLHLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLLRun,lynx0LLLLLHLLLLLHRun⟩

def lynx0LLLLLHLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLBox 3 0xc350

def lynx0LLLLLHLLLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHBox 0 0xbf68

def lynx0LLLLLHLLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLBox 1 0x872

def lynx0LLLLLHLLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLBox 3 0x124f8

def lynx0LLLLLHLLLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLBox 0 0x5fb4
def lynx0LLLLLHLLLLHLLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c31180000000000186a011d28186a000498)
theorem lynx0LLLLLHLLLLHLLLLRun : lynx0LLLLLHLLLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLBox 0 0x5fb4

def lynx0LLLLLHLLLLHLLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHBox 2 0x61a

def lynx0LLLLLHLLLLHLLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLBox 6 0x830e

def lynx0LLLLLHLLLLHLLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLBox 2 781
def lynx0LLLLLHLLLLHLLLHLLLTree : Tree 7 :=
  (.leaf 0x57de01d9d7399a0000000000186a011d28186a000126)
theorem lynx0LLLLLHLLLLHLLLHLLLRun : lynx0LLLLLHLLLLHLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLBox 2 781

def lynx0LLLLLHLLLLHLLLHLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHBox 6 0x4187

def lynx0LLLLLHLLLLHLLLHLLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLBox 0 0x8f8e

def lynx0LLLLLHLLLLHLLLHLLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLLBox 5 0x13fb

def lynx0LLLLLHLLLLHLLLHLLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLLLBox 6 0x20c3
def lynx0LLLLLHLLLLHLLLHLLHLLLLTree : Tree 7 :=
  (Bits.readTree 7 0x47f8d2ed0000000000030d4023a5030d400139611fe0c84e82969000000c350080e80c350010bc841dc00000000000000030d4023a5030d4001894182d01dc62e0070000000000186a011d28186a001734000b100043929e8400000000000000061a80474a061a80033e824f15e8e60050c00000186a011d28186a000ced0009e00043920168010c8e4c326eeda1b862300000030d4023a5030d4006b360013a000872584b3786231862300000030d4023a5030d400473c0013c000872401a002191c803960020c2e0a0c01b774b32113065006a3000000c350080e80c35001020050a400000000000000030d4023a5030d40016e0154b0230d6404f0000000000186a011d28186a000b64000b10004392c3118c311800000765e800000186a011d28186a01002a000b8010c8e4c259bc3118c311800000186a011d28186a00287e0009e0004392c3118c311800000c311800000186a0112a5186a011824000b8010c8e401b40010617043f00dbba505090077a110b0500127b6c3118c311800000a155a00000186a0101d0186a00e915000b800f4244)
theorem lynx0LLLLLHLLLLHLLLHLLHLLLLRun : lynx0LLLLLHLLLLHLLLHLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHLLLHLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLLLBox 6 0x20c3
def lynx0LLLLLHLLLLHLLLHLLHLLLHTree : Tree 7 :=
  (Bits.readTree 7 0x588ec006953d95c000000000061a80474a061a800272c26b400e3d84c5280000000000c350080e80c3500114904efbc0000000000000000000061a80474a061a80031282b04a0000091a3c000000000030d4023a5030d4001a8a0016a0008725768100000000000000000000186a011d28186a000cfa0cbf40000020b2b00000000000c35008e940c350006768005a80021c900cb00864724a9601944000000000000000186a011d28186a000c4a0af6e000002577a80000000000c35008e940c350006470005a80021c952880450e00000000000000030d4023a5030d40019f419f89000003fe4e0000000000186a011d28186a000ced000b500043920193010c8e40353003125706d700dbba582ea0000009e798000000000061a804074061a8004ee42fa120000000000000000000030d4023a5030d40016e0197e800000490610000000000186a011d28186a000b64000b50004392c3118c3118000000000000000186a011d28186a00d47d000b8010c8e4944203fa000000000000000030d4023a5030d40016e019f8900000475150000000000186a011d28186a000b64000b50004392c3118c3118000000000000000186a011d28186a00d78a000b8010c8e402780031257051e00dbba506000077a110de200127b6c3118c3118000000000000000186a0101d0186a00ba7a000b800f4244)
theorem lynx0LLLLLHLLLLHLLLHLLHLLLHRun : lynx0LLLLLHLLLLHLLLHLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLLLTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLHLLLLHLLLHLLHLLLLTree lynx0LLLLLHLLLLHLLLHLLHLLLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLLLRun : lynx0LLLLLHLLLLHLLLHLLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLLLLRun,lynx0LLLLLHLLLLHLLLHLLHLLLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLLBox 5 0x13fb
def lynx0LLLLLHLLLLHLLLHLLHLLHTree : Tree 7 :=
  (.leaf 0x56d401b7160ffa0000000000186a011d28186a0009d5)
theorem lynx0LLLLLHLLLLHLLLHLLHLLHRun : lynx0LLLLLHLLLLHLLLHLLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLHLLLLHLLLHLLHLLLTree lynx0LLLLLHLLLLHLLLHLLHLLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLLRun : lynx0LLLLLHLLLLHLLLHLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLLLRun,lynx0LLLLLHLLLLHLLLHLLHLLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLBox 0 0x8f8e

def lynx0LLLLLHLLLLHLLLHLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLHBox 5 0x13fb

def lynx0LLLLLHLLLLHLLLHLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLHLBox 6 0x20c3

def lynx0LLLLLHLLLLHLLLHLLHLHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLHLLBox 3 0xf424

def lynx0LLLLLHLLLLHLLLHLLHLHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLHLLLBox 5 0x127b
def lynx0LLLLLHLLLLHLLLHLLHLHLLLLTree : Tree 7 :=
  (Bits.readTree 5 0x47f8000001411c0000030d40203a030d400480e108e80000005e1000000c35008e940c350007ee8420438aa0006ee0000030d4023a5030d4002f0a0013c000872519780000013e8000000c35008e940c350008fb0438a2e4e6033ca0000030d4023a5030d40032da0013c000872402d001b774987d1db4dfb0c4600000061a80474a061a800aeb4002740010e4b0824a369c70c4600000061a80474a061a8009ee8002780010e480340036ee90072c004185c13cc036ee966421354705d4a00000186a0101d0186a0021a209b9c0000002f5c0000061a80474a061a8003abc20e71cea20037200000186a011d28186a001a110009e0004392c3118c3118000007194300000186a011d28186a00c335000b800dbba4c213e6d487c311800000186a011d28186a0030ea0009e0004392c3118c311800000c311800000186a011d28186a00d71f000b800dbba401b40010617042c00dbba504f600a77b1)
theorem lynx0LLLLLHLLLLHLLLHLLHLHLLLLRun : lynx0LLLLLHLLLLHLLLHLLHLHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHLLLHLLHLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLHLLLBox 5 0x127b
def lynx0LLLLLHLLLLHLLLHLLHLHLLLHTree : Tree 7 :=
  (Bits.readTree 5 0x91b08a4202362c0000061a804074061a800723820840fad50073000000186a011d28186a000fed0f50285d300afa800000c35008e940c350007ee8004e80021c944c62835c017480000030d4023a5030d40023be10db29668015ab000000c35008e940c350008498004f00021c900b4006ddd261f15c3118c311800000186a011d28186a001f160009d0004392c3e6b86231862300000030d4023a5030d40040ac0013a0008724019e01b774803940020c2e09e201b774b299a480a8325b000000c350080e80c35000ae50490c216b600f1a0000030d4023a5030d4001d7c10adaee0c80a91800000c35008e940c350007578004f00021c96188c6188c0000038840800000c35008e940c3500627a0005c006ddd261e69c3118c311800000186a011d28186a0023440009d0004392c3118c311815e46c311800000186a011d28186a00d3fb000b800dbba401b30010617042b00dbba504f500a77b1)
theorem lynx0LLLLLHLLLLHLLLHLLHLHLLLHRun : lynx0LLLLLHLLLLHLLLHLLHLHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLHLLLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLHLLLLHLLLHLLHLHLLLLTree lynx0LLLLLHLLLLHLLLHLLHLHLLLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLHLLLRun : lynx0LLLLLHLLLLHLLLHLLHLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLHLLLLRun,lynx0LLLLLHLLLLHLLLHLLHLHLLLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLHLLBox 3 0xf424
def lynx0LLLLLHLLLLHLLLHLLHLHLLHTree : Tree 7 :=
  (Bits.readTree 6 0x2acdc03e6c0000030d4023a5030d400365e1cce2cc8305ca500000186a0101d0186a001bb80fa0980000000000c35008e940c35000d1a0413200000000000000030d4023a5030d4001c121ee55b1880004800000186a011d28186a000dfb0009d00043920167010c8e4c50c1862300000030d4023a5030d4007c201876e30c4630c4600000061a80474a061a80087c0002740010e48033c04323900628004185c0f58036ee94127c029dec6f1700000186a011d28186a001fc80f6a8000002e74800000c350080e80c35001321877200000186a011d28186a0021990845800000000000000061a80474a061a80037ec204221e6c0000000000186a011d28186a0018090009e00043920168010c8e4c3d89de188c000000c35008e940c3500163a0004780021c961cd97205dc311800000186a011d28186a002fe80009d000439200cf010c8e401bc001061703ef00dbba504b800a77b1055a00127b6)
theorem lynx0LLLLLHLLLLHLLLHLLHLHLLHRun : lynx0LLLLLHLLLLHLLLHLLHLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLHLLTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLHLLLLHLLLHLLHLHLLLTree lynx0LLLLLHLLLLHLLLHLLHLHLLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLHLLRun : lynx0LLLLLHLLLLHLLLHLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLHLLLRun,lynx0LLLLLHLLLLHLLLHLLHLHLLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLHLBox 6 0x20c3

def lynx0LLLLLHLLLLHLLLHLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLHLHBox 3 0xf424

def lynx0LLLLLHLLLLHLLLHLLHLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLLHLLHLHLHLBox 5 0x127b
def lynx0LLLLLHLLLLHLLLHLLHLHLHLLTree : Tree 7 :=
  (Bits.readTree 5 0x23fc000000000000000186a0101d0186a0021bf08b76000000000000000000000c35008e940c35000ea4065fa00000000000000000000061a80474a061a80068e4002d4036ee92c0852800000000000000061a80474a061a8003f743bfe03b1c3b374000000000030d4023a5030d4002dac00162000872517d8000000000000000c35008e940c350008fb044ee9e150000000000030d4023a5030d40021040013c000872402d001b7748063200624ae09b601b774b2788ce7680000000000c350080e80c35000f6f85c7440000000000000000000061a80474a061a8003abc32fd0000006ea5a000000000030d4023a5030d4001d400016a0008725862318623000000000000000030d4023a5030d40145fa0017001b7749e04c0600000000000000030d4023a5030d4001d5e16baf00000455040000000000186a011d28186a000ea0000b50004392c3118c3118000000000000000186a011d28186a00a569000b800dbba4026d0031257051300dbba505dd00a77b1)
theorem lynx0LLLLLHLLLLHLLLHLLHLHLHLLRun : lynx0LLLLLHLLLLHLLLHLLHLHLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHLLLHLLHLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLHLHLBox 5 0x127b
def lynx0LLLLLHLLLLHLLLHLLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x23e31bd860000000000186a0101d0186a001be30fd9600000088860000000000186a011d28186a001bd80b5ca000000e09900000000000c35008e940c35000af88005a806ddd2416a29028000000000030d4023a5030d4001fba1df34f3dc0000000000186a011d28186a000fdd0009d000439289305d048000000000061a7c474a061a800459821ed4e9800000000000186a011d28186a0010930009e0004392016800dbba402fb003125704bc00dbba59dedb9504000000000061a804074061a8002e78330e8000003cc84000000000030d4023a5030d4002a42157008b444d4dc000000000061a80474a061a8003af8218e5ba4b0000000000186a011d28186a000eaf0009e0004392c3118c31180000000000000001869f11d28186a00a747000b800dbba4025d0031257033e00dbba5040800a77b1)
theorem lynx0LLLLLHLLLLHLLLHLLHLHLHLHRun : lynx0LLLLLHLLLLHLLLHLLHLHLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLHLHLTree : Tree 7 :=
  .fork 5 0x127b lynx0LLLLLHLLLLHLLLHLLHLHLHLLTree lynx0LLLLLHLLLLHLLLHLLHLHLHLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLHLHLRun : lynx0LLLLLHLLLLHLLLHLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLHLHLLRun,lynx0LLLLLHLLLLHLLLHLLHLHLHLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLHLHBox 3 0xf424
def lynx0LLLLLHLLLLHLLLHLLHLHLHHTree : Tree 7 :=
  (Bits.readTree 6 0xe5e100000000000c35008e940c35000c7e87e30065d0ac12c000000000061a804074061a800687c3de30000003c208000000000061a80474a061a80070f02337d0000000000186a011d28186a00192a0e1e40694000000000000000061a80474a061a8003824266b4000008cf9e000000000030d4023a5030d4001bf60016a0008724032602191c8049a00624ae065a01b774a0814014ef6386a011d28186a001ebf09543000000000000000000000c350080e80c35000ffa061a80474a061a80083a027ae00000000000000000000030d4023a5030d4001bf6154a0000003e58a0000000000186a011d28186a000f08000b500043920196010c8e4c35008e940c3500109805330039a000000000000000030d4023a5030d4001bf615b2a0000040b190000000000186a011d28186a000e74000b500043920193010c8e402100031257044f00dbba5053000a77b105ad00127b6)
theorem lynx0LLLLLHLLLLHLLLHLLHLHLHHRun : lynx0LLLLLHLLLLHLLLHLLHLHLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLHLHTree : Tree 7 :=
  .fork 3 0xf424 lynx0LLLLLHLLLLHLLLHLLHLHLHLTree lynx0LLLLLHLLLLHLLLHLLHLHLHHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLHLHRun : lynx0LLLLLHLLLLHLLLHLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLHLHLRun,lynx0LLLLLHLLLLHLLLHLLHLHLHHRun⟩
def lynx0LLLLLHLLLLHLLLHLLHLHLTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLHLLLLHLLLHLLHLHLLTree lynx0LLLLLHLLLLHLLLHLLHLHLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLHLRun : lynx0LLLLLHLLLLHLLLHLLHLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLHLLRun,lynx0LLLLLHLLLLHLLLHLLHLHLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHLHBox 5 0x13fb
def lynx0LLLLLHLLLLHLLLHLLHLHHTree : Tree 7 :=
  (.leaf 0x1e126acfe0000000000186a011d28186a000bef)
theorem lynx0LLLLLHLLLLHLLLHLLHLHHRun : lynx0LLLLLHLLLLHLLLHLLHLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHLHTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLHLLLLHLLLHLLHLHLTree lynx0LLLLLHLLLLHLLLHLLHLHHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLHRun : lynx0LLLLLHLLLLHLLLHLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLHLRun,lynx0LLLLLHLLLLHLLLHLLHLHHRun⟩
def lynx0LLLLLHLLLLHLLLHLLHLTree : Tree 7 :=
  .fork 0 0x8f8e lynx0LLLLLHLLLLHLLLHLLHLLTree lynx0LLLLLHLLLLHLLLHLLHLHTree
theorem lynx0LLLLLHLLLLHLLLHLLHLRun : lynx0LLLLLHLLLLHLLLHLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLLRun,lynx0LLLLLHLLLLHLLLHLLHLHRun⟩

def lynx0LLLLLHLLLLHLLLHLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLLHBox 6 0x4187
def lynx0LLLLLHLLLLHLLLHLLHHTree : Tree 7 :=
  (Bits.readTree 6 0x25bba00000c41f2000000000030d4023a5030d40005f01c2e0000001e3d2000000000030d4023a5030d40037ec18798000003f3900000000000186a011d28186a000da5000b500f4244efee000000d40e0000000000186a011d28186a001c760b1e900000202bc80000000000c35008e940c3500071005e8180000000000000000000061a80474a061a8006664376940000000000000000000030d4023a5030d400353c0016a014ef62032c0024f6c04ee01e848806ae00c494f8d7600000482490000000000186a011d28186a000b8a000b5008f8e105f90013fb6)
theorem lynx0LLLLLHLLLLHLLLHLLHHRun : lynx0LLLLLHLLLLHLLLHLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLLHTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLHLLLLHLLLHLLHLTree lynx0LLLLLHLLLLHLLLHLLHHTree
theorem lynx0LLLLLHLLLLHLLLHLLHRun : lynx0LLLLLHLLLLHLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLHLRun,lynx0LLLLLHLLLLHLLLHLLHHRun⟩
def lynx0LLLLLHLLLLHLLLHLLTree : Tree 7 :=
  .fork 2 781 lynx0LLLLLHLLLLHLLLHLLLTree lynx0LLLLLHLLLLHLLLHLLHTree
theorem lynx0LLLLLHLLLLHLLLHLLRun : lynx0LLLLLHLLLLHLLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLLRun,lynx0LLLLLHLLLLHLLLHLLHRun⟩

def lynx0LLLLLHLLLLHLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHLBox 6 0x830e
def lynx0LLLLLHLLLLHLLLHLHTree : Tree 7 :=
  (.leaf 0x14b93000006353c0000000000186a0103b0186a0002ee)
theorem lynx0LLLLLHLLLLHLLLHLHRun : lynx0LLLLLHLLLLHLLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLHLLLLHLLLHLLTree lynx0LLLLLHLLLLHLLLHLHTree
theorem lynx0LLLLLHLLLLHLLLHLRun : lynx0LLLLLHLLLLHLLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLLRun,lynx0LLLLLHLLLLHLLLHLHRun⟩

def lynx0LLLLLHLLLLHLLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLLHBox 2 0x61a
def lynx0LLLLLHLLLLHLLLHHTree : Tree 7 :=
  (Bits.readTree 3 0x735e000000331e80000000000c350080e80c3500112b043b1c000001fecc000000000061a804074061a8008958002d4031255e276c003de00000000000000030d4023a5030d4004d401f00000000000000000186a011d28186a002f030009d0041877017e00830e7b7570000015dcd0000000000186a0101d0186a00b1ed000b40004392)
theorem lynx0LLLLLHLLLLHLLLHHRun : lynx0LLLLLHLLLLHLLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLLHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLHLLLLHLLLHLTree lynx0LLLLLHLLLLHLLLHHTree
theorem lynx0LLLLLHLLLLHLLLHRun : lynx0LLLLLHLLLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLHLRun,lynx0LLLLLHLLLLHLLLHHRun⟩
def lynx0LLLLLHLLLLHLLLTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLLLHLLLLHLLLLTree lynx0LLLLLHLLLLHLLLHTree
theorem lynx0LLLLLHLLLLHLLLRun : lynx0LLLLLHLLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLLRun,lynx0LLLLLHLLLLHLLLHRun⟩

def lynx0LLLLLHLLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLBox 3 0x124f8

def lynx0LLLLLHLLLLHLLHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHLLHBox 0 0x5fb4
def lynx0LLLLLHLLLLHLLHLTree : Tree 7 :=
  (Bits.readTree 8 0x16ffd000005d14b0000002182186a0101d0186a000f7e09a36800002d0cb80000000000c350080e80c350007bf0005a80624abcbd9800001d23c8000000000061a804074061a8000000002d4001868ffb08079d8000000000000000c350080e80c35000c6c845218014e8000000000000000c35008e940c35003d8806988009bf2a12a00000000000c35008e940c3500113c0005a0017ed080ca00021c95567c000019107c000000000061a80474a061a80000002cf080bfdb770e00000000000c35008e940c3500015b84b74800001835d4000000000061a80474a061a800185031b5400000ab4a2000000000030d4023a5030d4000db40016a02ab989efcc04c01a59b4000000000061a80474a061a8001b243dbc01f746878e0000000000186a011d28186a00079d000b20155cc401910020c37bcdb0155e59cac0000000000186a011d28186a000add000b4002fda104330013fb682f7019146e9c20000000000186a011d28186a000000000b400030d305f2004187706d300061a3097200830e7)
theorem lynx0LLLLLHLLLLHLLHLRun : lynx0LLLLLHLLLLHLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLLHBox 0 0x5fb4
def lynx0LLLLLHLLLLHLLHHTree : Tree 7 :=
  (Bits.readTree 13 0x5727800000ee5180000002ae8c350080e80c35000c6c862c2903c0000182548000000000061a804268061a800669c22db80143c5825c000000000061a80474a061a800f210002d0020c39c06840010e4a2e182a400000f8726000000000030d40203a030d40000001e0d800000e03c4000000000030d4023a5030d4000498159c004c59deb2c000000000061a80474a061a800094437e4a80000000000c35008e940c3500019c04869000001aa8ac000000000061a80474a061a8000930380db00000000000c35008e940c3500010107349faa1c000000000061a80474a061a80009383972d80000000000c35008e940c35000163078cdf66940203c0000061a804074061a800087439cc500000000000c35008e940c35000112841e000000000000000030d4023a5030d40000001a2e03e12f91c4000000000030d4023a5030d400049800160000872402f4027ac49c6ec31183f1dc00000186a011d28186a00024c0009d001061702fe00dbba503c70077a11048200127b6054b0155cc406060020c3706e7008f8e107a20013fb608810041877096100830e70a4e00061a3)
theorem lynx0LLLLLHLLLLHLLHHRun : lynx0LLLLLHLLLLHLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLLHTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLLLHLLLLHLLHLTree lynx0LLLLLHLLLLHLLHHTree
theorem lynx0LLLLLHLLLLHLLHRun : lynx0LLLLLHLLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLHLRun,lynx0LLLLLHLLLLHLLHHRun⟩
def lynx0LLLLLHLLLLHLLTree : Tree 7 :=
  .fork 3 0x124f8 lynx0LLLLLHLLLLHLLLTree lynx0LLLLLHLLLLHLLHTree
theorem lynx0LLLLLHLLLLHLLRun : lynx0LLLLLHLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLLRun,lynx0LLLLLHLLLLHLLHRun⟩

def lynx0LLLLLHLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHLBox 1 0x872
def lynx0LLLLLHLLLLHLHTree : Tree 7 :=
  (.leaf 0x5bc0010c7000000000000000186a0101d0186a00022c)
theorem lynx0LLLLLHLLLLHLHRun : lynx0LLLLLHLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHLTree : Tree 7 :=
  .fork 1 0x872 lynx0LLLLLHLLLLHLLTree lynx0LLLLLHLLLLHLHTree
theorem lynx0LLLLLHLLLLHLRun : lynx0LLLLLHLLLLHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLLRun,lynx0LLLLLHLLLLHLHRun⟩

def lynx0LLLLLHLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHBox 0 0xbf68

def lynx0LLLLLHLLLLHHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHBox 2 0x61a

def lynx0LLLLLHLLLLHHLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLBox 6 0x830e

def lynx0LLLLLHLLLLHHLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLLBox 0 0x11f1c

def lynx0LLLLLHLLLLHHLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLLLBox 6 0x4187

def lynx0LLLLLHLLLLHHLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLLLLBox 3 0x124f8

def lynx0LLLLLHLLLLHHLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLLLLLBox 5 0x13fb

def lynx0LLLLLHLLLLHHLLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLLLLLLBox 0 0xef42

def lynx0LLLLLHLLLLHHLLLLLLLLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHLLLLLLLBox 6 0x20c3
def lynx0LLLLLHLLLLHHLLLLLLLLTree : Tree 7 :=
  (Bits.readTree 11 0x1ef038138d40000061a80474a061a800126c30d0143bab029fd000000c35008e940c350002b307a61a06b4e00000186a011d28186a0005d00d6bc8a9305ff9800000c350080e80c350002890790f0043ae00000186a011d28186a0004f60cf04324e82265000000c35008e940c350002b207cec00540300000186a011d28186a0005990831c000000a2540000061a80474a061a8001cf820bf1a48e0249d00000186a011d28186a0016ff0ff4440bf02bfa000000c35008e940c350001580004e800186980b380021c901188065af081760008ddb01da806ddd26188c23e8b800000c35008e940c3500027b061f5bc31184098d00000186a011d28186a0005610009d000439200cf00dbba4018b0010617062700dbba506f000d755107ab00127b60874000872208a600f4244)
theorem lynx0LLLLLHLLLLHHLLLLLLLLRun : lynx0LLLLLHLLLLHHLLLLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHHLLLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLLLLLLLBox 6 0x20c3
def lynx0LLLLLHLLLLHHLLLLLLLHTree : Tree 7 :=
  (Bits.readTree 8 0xf13d4000000000030d4023a5030d40009361e84000000154300000186a011d28186a0000000c75c185580000000000c35008e940c350002b3074e4a0000000000186a011d28186a0005d00cf0c311d80000000000c350080e80c3500028904597c00001c29d8000000000061a80474a061a80015843ac2d00000000000c35008e940c3500027b0412e194a0000000000030d4023a5030d4000e841f907cc7b0000000000186a011d28186a0005610009d0004392016700dbba402220031257030300dbba503cc00d7551048700127b605500008722061900f4244)
theorem lynx0LLLLLHLLLLHHLLLLLLLHRun : lynx0LLLLLHLLLLHHLLLLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLLLLLLLTree : Tree 7 :=
  .fork 6 0x20c3 lynx0LLLLLHLLLLHHLLLLLLLLTree lynx0LLLLLHLLLLHHLLLLLLLHTree
theorem lynx0LLLLLHLLLLHHLLLLLLLRun : lynx0LLLLLHLLLLHHLLLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLLLLLLLRun,lynx0LLLLLHLLLLHHLLLLLLLHRun⟩

def lynx0LLLLLHLLLLHHLLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLLLLLLBox 0 0xef42
def lynx0LLLLLHLLLLHHLLLLLLHTree : Tree 7 :=
  (.leaf 0x80c1007eec00000186a011d28186a000636)
theorem lynx0LLLLLHLLLLHHLLLLLLHRun : lynx0LLLLLHLLLLHHLLLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLLLLLLTree : Tree 7 :=
  .fork 0 0xef42 lynx0LLLLLHLLLLHHLLLLLLLTree lynx0LLLLLHLLLLHHLLLLLLHTree
theorem lynx0LLLLLHLLLLHHLLLLLLRun : lynx0LLLLLHLLLLHHLLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLLLLLLRun,lynx0LLLLLHLLLLHHLLLLLLHRun⟩

def lynx0LLLLLHLLLLHHLLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLLLLLBox 5 0x13fb
def lynx0LLLLLHLLLLHHLLLLLHTree : Tree 7 :=
  (.leaf 0xdb78bfcd034dd00000186a011d28186a00056c)
theorem lynx0LLLLLHLLLLHHLLLLLHRun : lynx0LLLLLHLLLLHHLLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLLLLLTree : Tree 7 :=
  .fork 5 0x13fb lynx0LLLLLHLLLLHHLLLLLLTree lynx0LLLLLHLLLLHHLLLLLHTree
theorem lynx0LLLLLHLLLLHHLLLLLRun : lynx0LLLLLHLLLLHHLLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLLLLLRun,lynx0LLLLLHLLLLHHLLLLLHRun⟩

def lynx0LLLLLHLLLLHHLLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLLLLBox 3 0x124f8
def lynx0LLLLLHLLLLHHLLLLHTree : Tree 7 :=
  (.leaf 0x73da803dcb00000186a011d28186a000407)
theorem lynx0LLLLLHLLLLHHLLLLHRun : lynx0LLLLLHLLLLHHLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLLLLTree : Tree 7 :=
  .fork 3 0x124f8 lynx0LLLLLHLLLLHHLLLLLTree lynx0LLLLLHLLLLHHLLLLHTree
theorem lynx0LLLLLHLLLLHHLLLLRun : lynx0LLLLLHLLLLHHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLLLLRun,lynx0LLLLLHLLLLHHLLLLHRun⟩

def lynx0LLLLLHLLLLHHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLLLBox 6 0x4187
def lynx0LLLLLHLLLLHHLLLHTree : Tree 7 :=
  (Bits.readTree 5 0xe79ca000000000030d4023a5030d400080e1911c0000219238000000000061a80474a061a80015b03dd0500000000000c35008e940c3500031b0660a800003cda180000000000c35008e940c350002b087acea0000000000186a011d28186a00049b0f72b0000075b6c0000000000186a011d28186a000561000b400f4244016f00624a7024f00ef421030a0013fb603e90124f84)
theorem lynx0LLLLLHLLLLHHLLLHRun : lynx0LLLLLHLLLLHHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLLLTree : Tree 7 :=
  .fork 6 0x4187 lynx0LLLLLHLLLLHHLLLLTree lynx0LLLLLHLLLLHHLLLHTree
theorem lynx0LLLLLHLLLLHHLLLRun : lynx0LLLLLHLLLLHHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLLLRun,lynx0LLLLLHLLLLHHLLLHRun⟩

def lynx0LLLLLHLLLLHHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLLBox 0 0x11f1c
def lynx0LLLLLHLLLLHHLLHTree : Tree 7 :=
  (.leaf 0x77b1b097d200000186a011d28186a0006ee)
theorem lynx0LLLLLHLLLLHHLLHRun : lynx0LLLLLHLLLLHHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLLLHLLLLHHLLLTree lynx0LLLLLHLLLLHHLLHTree
theorem lynx0LLLLLHLLLLHHLLRun : lynx0LLLLLHLLLLHHLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLLRun,lynx0LLLLLHLLLLHHLLHRun⟩

def lynx0LLLLLHLLLLHHLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHLBox 6 0x830e
def lynx0LLLLLHLLLLHHLHTree : Tree 7 :=
  (.leaf 0x4a4300000892500000000000186a0113a9186a000533)
theorem lynx0LLLLLHLLLLHHLHRun : lynx0LLLLLHLLLLHHLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLHLLLLHHLLTree lynx0LLLLLHLLLLHHLHTree
theorem lynx0LLLLLHLLLLHHLRun : lynx0LLLLLHLLLLHHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLLRun,lynx0LLLLLHLLLLHHLHRun⟩

def lynx0LLLLLHLLLLHHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHBox 2 0x61a

def lynx0LLLLLHLLLLHHHLBox : Block 7 := Tree.lower lynx0LLLLLHLLLLHHHBox 6 0x830e
def lynx0LLLLLHLLLLHHHLTree : Tree 7 :=
  (Bits.readTree 8 0x61a80474a061a800ba5c30d40203a030d400662a1adfc0000000000000000000061a80474a061a800e590002cc0493e122020000030d3e23a5030d4006db4186a011d28186a0034a60c35008e940c35001c220473400000000000000061a80474a061a800f3280027403d09130f32000000c35008e940c350017ab8003a80043916204000000266c0000061a80474a061a8009208311200000066100000030d4023a5030d40068220013a0010e4402cc01e84880472004186e06fe01de84301500000030d4023a5030d4006ab41355000000548a00000186a011d28186a003e5d0009d00ef42101410013fb605690124f84060a00418770766011f1c1)
theorem lynx0LLLLLHLLLLHHHLRun : lynx0LLLLLHLLLLHHHLTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLLLLHHHHBox : Block 7 := Tree.upper lynx0LLLLLHLLLLHHHBox 6 0x830e
def lynx0LLLLLHLLLLHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x30d40203a030d4004e66100d0000000000000000000000000186a0101d0186a0030e2084c000000000000000000000000030d40203a030d40058be1302124020000000000000000000030d40203a030d40036b615c809b2a000007abb8000000000030d40203a030d4003890001880010e45820273300000000000000000000061a804074061a80077d836084d93000001b65d00000000000c350080e80c35000f6200061800439100d9007a1224b67800000000000000000000c350080e80c35000e24063ee0000038aef0000000000186a0101d0186a001c48000b300087229da100000000000000000000186a0101d0186a001ed30a0290000035e320000000000186a0101d0186a001ec4000b40008722019400f4244035300e5587071100ef421f9520000000000000000000030d40203a030d4006532001660027f6c11be0249f0986a0101d0186a00313b0c350080e80c350016e5861a804074061a800ca9836f3000000000000000000000c350080e80c35001a2200059807a1226deb00000000000000000000186a0101d0186a0035cd000b300a3d17020f00ef42186ce00000000000000000000186a0101d0186a003598000b40013fb6036c0124f8403e900c49570de5011f1c1)
theorem lynx0LLLLLHLLLLHHHHRun : lynx0LLLLLHLLLLHHHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLHLLLLHHHLTree lynx0LLLLLHLLLLHHHHTree
theorem lynx0LLLLLHLLLLHHHRun : lynx0LLLLLHLLLLHHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHHLRun,lynx0LLLLLHLLLLHHHHRun⟩
def lynx0LLLLLHLLLLHHTree : Tree 7 :=
  .fork 2 0x61a lynx0LLLLLHLLLLHHLTree lynx0LLLLLHLLLLHHHTree
theorem lynx0LLLLLHLLLLHHRun : lynx0LLLLLHLLLLHHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHHLRun,lynx0LLLLLHLLLLHHHRun⟩
def lynx0LLLLLHLLLLHTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLHLLLLHLTree lynx0LLLLLHLLLLHHTree
theorem lynx0LLLLLHLLLLHRun : lynx0LLLLLHLLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLHLRun,lynx0LLLLLHLLLLHHRun⟩
def lynx0LLLLLHLLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLLLHLLLLLTree lynx0LLLLLHLLLLHTree
theorem lynx0LLLLLHLLLLRun : lynx0LLLLLHLLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLLRun,lynx0LLLLLHLLLLHRun⟩

def lynx0LLLLLHLLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLLBox 1 0x10e5
def lynx0LLLLLHLLLHTree : Tree 7 :=
  (Bits.readTree 3 0xb640000000000000000c350080e80c350012048575400000000000000030d40203a030d40000000013c017ed03b7a000000000000000186a011d28186a002bf90009d00830e7ecc015e16127f0000000000186a011d28186a000000000b000061a3)
theorem lynx0LLLLLHLLLHRun : lynx0LLLLLHLLLHTree.run (check lynx0Rule) lynx0LLLLLHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLLTree : Tree 7 :=
  .fork 1 0x10e5 lynx0LLLLLHLLLLTree lynx0LLLLLHLLLHTree
theorem lynx0LLLLLHLLLRun : lynx0LLLLLHLLLTree.run (check lynx0Rule) lynx0LLLLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLLRun,lynx0LLLLLHLLLHRun⟩

def lynx0LLLLLHLLHBox : Block 7 := Tree.upper lynx0LLLLLHLLBox 4 0xf424
def lynx0LLLLLHLLHTree : Tree 7 :=
  (Bits.readTree 10 0x234180af33e76600000000000c3500704e0c350002b605058000001a5900000000000061a803827061a8000e3432c4800000e13e2000000107a30d40203a030d40000000016a00bf683862318623186230000000000030d40203a030d4001532001700186a0804f4017ed0329fbb7cf00000000000c350080e80c3500031c87307006c8b6c9100000000000c350080e80c350001af86f38394f00df000000186a0101d0186a00044e0990a23bb8044fc0000061a804074061a8001138002780493e10059401061de26302f10000000000000000186a0101d0186a0000000c6bd0000032a2a80000000000c350080e80c350000000005a80087296188c6188c6188c00000000000c350080e80c350002270005c00927c2615b0002e3ee0c5400000013a030d40203a030d400000012e6c031a0dc4b2000000000030d40203a030d40003761d575000005df360000000a35186a0101d0186a0000000a7cc01c846f8a60000000a96186a0101d0186a000000000b40020c370195002fda102750013fb603550010e52c3118c3118c31180000000000186a0101d0186a00044e000b80124f84046b0041877070e005fb41c3118c3118c31180000000000186a0101d0186a000a99000b800c35040a6300bf6810b2d00830e7)
theorem lynx0LLLLLHLLHRun : lynx0LLLLLHLLHTree.run (check lynx0Rule) lynx0LLLLLHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLLTree : Tree 7 :=
  .fork 4 0xf424 lynx0LLLLLHLLLTree lynx0LLLLLHLLHTree
theorem lynx0LLLLLHLLRun : lynx0LLLLLHLLTree.run (check lynx0Rule) lynx0LLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLLRun,lynx0LLLLLHLLHRun⟩

def lynx0LLLLLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLBox 2 0xc35

def lynx0LLLLLHLHLBox : Block 7 := Tree.lower lynx0LLLLLHLHBox 0 0xbf68

def lynx0LLLLLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLHLBox 3 0xc350
def lynx0LLLLLHLHLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c31180000000000000000e09c186a0186a0)
theorem lynx0LLLLLHLHLLRun : lynx0LLLLLHLHLLTree.run (check lynx0Rule) lynx0LLLLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLHLBox 3 0xc350

def lynx0LLLLLHLHLHLBox : Block 7 := Tree.lower lynx0LLLLLHLHLHBox 0 0x5fb4

def lynx0LLLLLHLHLHLLBox : Block 7 := Tree.lower lynx0LLLLLHLHLHLBox 0 0x2fda
def lynx0LLLLLHLHLHLLTree : Tree 7 :=
  (Bits.readTree 9 0x58ba4000000000000000107978c34f880e80c350008d007bd502328000000000000000186a0101d0186a0000000be278000001837c0000011bb461a804074061a8028bac002d8004394a8000380927c2616e6e022a4ac0b6000000000030d40203a030d40071ec19f890000057f180000000000186a0101d0186a001cfc0c2ae0405c0990c38000000000061a7c4074061a800bf14002d00021c8b0c4630c4630c4600000000000000003827061a8061a80002e00557310072800830df3f120000088e86000000000030d40203a030d40083f41857e700b50ab84400000000000c35008e940c35001e280005a00043916188c6188c6188c0000000000000000704e0c3500c3500005c00aae6200e5001061b8155807a12282c10009fdb033100087295000070124f8406c7004187708bb00830e7)
theorem lynx0LLLLLHLHLHLLRun : lynx0LLLLLHLHLHLLTree.run (check lynx0Rule) lynx0LLLLLHLHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLHLHLHBox : Block 7 := Tree.upper lynx0LLLLLHLHLHLBox 0 0x2fda
def lynx0LLLLLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 4 0x4cb1425000000000000000000000186a0101d0186a0000000eca000000000000000001cc78c350080e80c350034dd8005a80087296188c6188c6188c0000000000000000704e0c3500c3500005c00927c24d3c0019d800000000000000061a804074061a80000003384c00000000000000003e7030d3e203a030d400e4520016a0021ca58623186231862300000000000000001c13830d4030d40001700249f0804f401892afd17008b4400000000000000061a804074061a800000024b180000000000000000000030d40203a030d40104c20016a0021ca58623186231862300000000000000001c13830d4030d40001700249f0984e8a015bc000000000000000186a0101d0186a009b48000b30010e52c3118c3118c31180000000000000000e09c186a0186a0000b80124f8401c90041877046d00830e7)
theorem lynx0LLLLLHLHLHLHRun : lynx0LLLLLHLHLHLHTree.run (check lynx0Rule) lynx0LLLLLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLHLHLTree : Tree 7 :=
  .fork 0 0x2fda lynx0LLLLLHLHLHLLTree lynx0LLLLLHLHLHLHTree
theorem lynx0LLLLLHLHLHLRun : lynx0LLLLLHLHLHLTree.run (check lynx0Rule) lynx0LLLLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHLHLLRun,lynx0LLLLLHLHLHLHRun⟩

def lynx0LLLLLHLHLHHBox : Block 7 := Tree.upper lynx0LLLLLHLHLHBox 0 0x5fb4

def lynx0LLLLLHLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLHLHLHHBox 3 0x124f8
def lynx0LLLLLHLHLHHLTree : Tree 7 :=
  (Bits.readTree 5 0xc82e7180000000000000000000061a804074061a800c79430286729800000000000000000000c350080e80c35002756845d78000000000000000000000c350080e80c3500167a8005c0047c70d8dbc0000000000000000000061a804074061a8011964002d4004fed80a20004394a2a940000000000000000000061a804074061a801047422b220000000000000000000030d3e203a030d4009e4c16f3900000000000000000000186a0101d0186a004a2c000b50013fb601960010e52027600c49579e4c047e800000000000000061a804074061a8010a182d7500000000000000000000186a0101d0186a00731d0eda400737000000000000000186a0101d0186a006a8f000b4008f8e1f53802e1c00000000000000030d40203a030d400b8e6001660027f6c04e20021ca56688000030c4600000061a804074061a8010a182122000000000000000186a0101d0186a0068d00009e0010e520169004187704e400830e7)
theorem lynx0LLLLLHLHLHHLRun : lynx0LLLLLHLHLHHLTree.run (check lynx0Rule) lynx0LLLLLHLHLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLHLHLHHBox 3 0x124f8

def lynx0LLLLLHLHLHHHLBox : Block 7 := Tree.lower lynx0LLLLLHLHLHHHBox 6 0x830e
def lynx0LLLLLHLHLHHHLTree : Tree 7 :=
  (Bits.readTree 2 0x348400000000000000000000186a0101d0186a0000000c34f880e80c35003f9a0002880087296186a0101d0186a00827e000510010e5200830041877)
theorem lynx0LLLLLHLHLHHHLRun : lynx0LLLLLHLHLHHHLTree.run (check lynx0Rule) lynx0LLLLLHLHLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLHLHHHHBox : Block 7 := Tree.upper lynx0LLLLLHLHLHHHBox 6 0x830e
def lynx0LLLLLHLHLHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x285a057ca0000000000000000000030d40203a030d400000011a30096a00000000000000000000186a0101d0186a0060c3000c50010e52b488fe4000000000000000000000c350080e80c3500000007e4130c40000000000000000000030d401c13830d400cec41a0f017d8000000000000000000001869f101d0186a0074640a7e8487a800000000000000000000c34f880e80c350021428648418d300000000000000000000061a7c4074061a8021018003140021c8806d8055731394300000000000000000000186a0101d0186a006e74090f5000000000000000000001869f101d0186a0042850cdfa0000000000000000000030d40203a030d400fd76001660010e44032602ab98804e201cab0e0a8801e848a0c640021ca40e3e011f1c3b0e07e080000000000000000000030d40203a030d400000018d002b920000000000000000000030d40203a030d400c076105869e7000000000000000000000c34f880e80c35002dfe800610047c7080d9000872901510009fdb61f20000000000000000000030d40203a030d4000000186a0101d0186a007aae000510010e52012f00c4957)
theorem lynx0LLLLLHLHLHHHHRun : lynx0LLLLLHLHLHHHHTree.run (check lynx0Rule) lynx0LLLLLHLHLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLHLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLLLHLHLHHHLTree lynx0LLLLLHLHLHHHHTree
theorem lynx0LLLLLHLHLHHHRun : lynx0LLLLLHLHLHHHTree.run (check lynx0Rule) lynx0LLLLLHLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHLHHHLRun,lynx0LLLLLHLHLHHHHRun⟩
def lynx0LLLLLHLHLHHTree : Tree 7 :=
  .fork 3 0x124f8 lynx0LLLLLHLHLHHLTree lynx0LLLLLHLHLHHHTree
theorem lynx0LLLLLHLHLHHRun : lynx0LLLLLHLHLHHTree.run (check lynx0Rule) lynx0LLLLLHLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHLHHLRun,lynx0LLLLLHLHLHHHRun⟩
def lynx0LLLLLHLHLHTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLLLHLHLHLTree lynx0LLLLLHLHLHHTree
theorem lynx0LLLLLHLHLHRun : lynx0LLLLLHLHLHTree.run (check lynx0Rule) lynx0LLLLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHLHLRun,lynx0LLLLLHLHLHHRun⟩
def lynx0LLLLLHLHLTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLLLHLHLLTree lynx0LLLLLHLHLHTree
theorem lynx0LLLLLHLHLRun : lynx0LLLLLHLHLTree.run (check lynx0Rule) lynx0LLLLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHLLRun,lynx0LLLLLHLHLHRun⟩

def lynx0LLLLLHLHHBox : Block 7 := Tree.upper lynx0LLLLLHLHBox 0 0xbf68

def lynx0LLLLLHLHHLBox : Block 7 := Tree.lower lynx0LLLLLHLHHBox 3 0xc350
def lynx0LLLLLHLHHLTree : Tree 7 :=
  (Bits.readTree 5 0xc5000000000000000186a0101d0186a0065920c3500828f8c35003c43000288041873d2782bf8000000000000000000000c350080e80c35002df6044082660000000000000000000000c350080e80c3500349b0006200087296188c6188c00000000000000000000072ce8c3500c3500005c0030d427340000000000000000c350080e80c35002b31851cc00000000000000000000186a0101d0186a006c2a000b30010e52c3118c31182a2660000000000000000e09c186a0186a0000b80061a84025f00c4957dcc000000000000000186a0101d0186a0061980cfb000000000000000186a0101d0186a006f100009c0010e52c3118c31185e46f0000000000000000e09c186a0186a0000b80061a84c540000006d7b00000186a011d28186a006afd0b5e000000000000000186a011d28186a007aea0009c0010e52c3118c3118c31182b2d900000000000e09c186a0186a0000b80061a840248004187704bc00830e70a0b011f1c1)
theorem lynx0LLLLLHLHHLRun : lynx0LLLLLHLHHLTree.run (check lynx0Rule) lynx0LLLLLHLHHLBox = true :=
  by
    decide +kernel

def lynx0LLLLLHLHHHBox : Block 7 := Tree.upper lynx0LLLLLHLHHBox 3 0xc350
def lynx0LLLLLHLHHHTree : Tree 7 :=
  (Bits.readTree 5 0x41ac000000000000000000000000061a804074061a8014f702e84000000000000000000000000030d40203a030d4000000100d0000000000000000000000000186a0101d0186a004ef2000c50010e5287303ba100000000000000000000186a0101d0186a00428608c003fd40000000000000000000030d40203a030d400acce001860021ca403660249f0986a0101d0186a005e84081780000000000000000000030d40203a030d400850c1ab9000000000000000000000c350080e80c35002c4000059000872900c880927c2010700624ab82e7808f8e0e1a804074061a8015d5030d40203a030d400c43c186a0101d0186a006dc9000510124f8484da000001869f101d0186a0075510007800418770172011f1c101ef00830e7)
theorem lynx0LLLLLHLHHHRun : lynx0LLLLLHLHHHTree.run (check lynx0Rule) lynx0LLLLLHLHHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLLLHLHHLTree lynx0LLLLLHLHHHTree
theorem lynx0LLLLLHLHHRun : lynx0LLLLLHLHHTree.run (check lynx0Rule) lynx0LLLLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHHLRun,lynx0LLLLLHLHHHRun⟩
def lynx0LLLLLHLHTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLLLHLHLTree lynx0LLLLLHLHHTree
theorem lynx0LLLLLHLHRun : lynx0LLLLLHLHTree.run (check lynx0Rule) lynx0LLLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLHLRun,lynx0LLLLLHLHHRun⟩
def lynx0LLLLLHLTree : Tree 7 :=
  .fork 2 0xc35 lynx0LLLLLHLLTree lynx0LLLLLHLHTree
theorem lynx0LLLLLHLRun : lynx0LLLLLHLTree.run (check lynx0Rule) lynx0LLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLLRun,lynx0LLLLLHLHRun⟩

def lynx0LLLLLHHBox : Block 7 := Tree.upper lynx0LLLLLHBox 4 0x124f8
def lynx0LLLLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x8fa1ece24000000000061a803827061a8002dbc3879c00000d1c1e00000023ce30d401c13830d4000000161f407991dabb4000000000061a803827061a80017cc330b814ec8000000000000000c3500704e0c3500000007a83c000018490000000046c861a803827061a8000000002d4004394b0c4630c4630c460000000000061a803827061a8001f20002e00493e130b2b3026ed71a7300000021dd186a00e09c186a000000000b40010e52c3118c3118c31180000000000186a00e09c186a0007c8000b80124f8401ca0041877046e005fb41c3118c3118c31180000000000186a00e09c186a001449000b800c3504063100830e7071200bf681)
theorem lynx0LLLLLHHRun : lynx0LLLLLHHTree.run (check lynx0Rule) lynx0LLLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLLLHTree : Tree 7 :=
  .fork 4 0x124f8 lynx0LLLLLHLTree lynx0LLLLLHHTree
theorem lynx0LLLLLHRun : lynx0LLLLLHTree.run (check lynx0Rule) lynx0LLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLHLRun,lynx0LLLLLHHRun⟩
def lynx0LLLLLTree : Tree 7 :=
  .fork 4 0xc350 lynx0LLLLLLTree lynx0LLLLLHTree
theorem lynx0LLLLLRun : lynx0LLLLLTree.run (check lynx0Rule) lynx0LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLLRun,lynx0LLLLLHRun⟩

def lynx0LLLLHBox : Block 7 := Tree.upper lynx0LLLLBox 1 0x21ca
def lynx0LLLLHTree : Tree 7 :=
  (Bits.readTree 6 0x20ff630d40000001b100000061a804074061a800d4a42e8800000000000000030d40203a030d400b91a0013a00c35091d28116d404c2409cf8000000f9380000000000000000000085b3884d001e8700062808f8e0e3300000067d0000000000012076130b005c340009b00830e7ee019ec300000000000000011d28186a0032170009c000c35302bd00c35058479ac3118000005bc0f0000002e5e11d28186a000000000b800bf681050900c3504)
theorem lynx0LLLLHRun : lynx0LLLLHTree.run (check lynx0Rule) lynx0LLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLLTree : Tree 7 :=
  .fork 1 0x21ca lynx0LLLLLTree lynx0LLLLHTree
theorem lynx0LLLLRun : lynx0LLLLTree.run (check lynx0Rule) lynx0LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLLRun,lynx0LLLLHRun⟩

def lynx0LLLHBox : Block 7 := Tree.upper lynx0LLLBox 2 0x186a

def lynx0LLLHLBox : Block 7 := Tree.lower lynx0LLLHBox 4 0xc350

def lynx0LLLHLLBox : Block 7 := Tree.lower lynx0LLLHLBox 0 0xbf68

def lynx0LLLHLLLBox : Block 7 := Tree.lower lynx0LLLHLLBox 3 0xc350
def lynx0LLLHLLLTree : Tree 7 :=
  (.leaf 0xc3118c3118c31180000000000000000e09c186a0186a0)
theorem lynx0LLLHLLLRun : lynx0LLLHLLLTree.run (check lynx0Rule) lynx0LLLHLLLBox = true :=
  by
    decide +kernel

def lynx0LLLHLLHBox : Block 7 := Tree.upper lynx0LLLHLLBox 3 0xc350

def lynx0LLLHLLHLBox : Block 7 := Tree.lower lynx0LLLHLLHBox 0 0x5fb4

def lynx0LLLHLLHLLBox : Block 7 := Tree.lower lynx0LLLHLLHLBox 0 0x2fda
def lynx0LLLHLLHLLTree : Tree 7 :=
  (Bits.readTree 11 0xaf9460000000000000001b72630d40203a030d4027cca17b1dc000030c4630c4600050c4074061a800000024b1e00000000000000004c270c350080e80c3500975a0616c16022e4b26b600000000001981a203a030d400e92a12524800000000000000023d3061a7c4074061a80437e030a63a03c817459d0000004bb900000101d0186a0186a0000b40008722c3118c3118c31180000000000000000e09c186a0186a0000b80155cc401ca0020c37a0c84000000000000000149a20000023a5030d401f8e218519d0305b3ec430000004a9d8000008e940c3500c3500005a00043916188c6188c6188c000000000000000080e80c3500c3500005c00aae6200e5001061b815680493e282c30009fdb033300087295000070124f8406cb0041877aff0200000000000000018c660000026d1830d40210ce185b9580afcb1b7480000000000000009b46037e2037e20005a00087295000070124f840119004187701fc0061a8509d60021ca20aa500830e7)
theorem lynx0LLLHLLHLLRun : lynx0LLLHLLHLLTree.run (check lynx0Rule) lynx0LLLHLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLHLLHLHBox : Block 7 := Tree.upper lynx0LLLHLLHLBox 0 0x2fda
def lynx0LLLHLLHLHTree : Tree 7 :=
  (Bits.readTree 2 0x7b940b85810314000000000000000000004074004e200338c3a7ac000000000000000040d822f5c203a030d401d1760016a004394576ae00001862300000000000203a000292002921cff0000000000000001869e101d0186a0138b00009d0021ca2016900830e7)
theorem lynx0LLLHLLHLHRun : lynx0LLLHLLHLHTree.run (check lynx0Rule) lynx0LLLHLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLHLLHLTree : Tree 7 :=
  .fork 0 0x2fda lynx0LLLHLLHLLTree lynx0LLLHLLHLHTree
theorem lynx0LLLHLLHLRun : lynx0LLLHLLHLTree.run (check lynx0Rule) lynx0LLLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLLHLLRun,lynx0LLLHLLHLHRun⟩

def lynx0LLLHLLHHBox : Block 7 := Tree.upper lynx0LLLHLLHBox 0 0x5fb4
def lynx0LLLHLLHHTree : Tree 7 :=
  (Bits.readTree 5 0x4e640000000000000000000000000000003c60861a803040400314008728a886400000000000000000000047da203a030d40119da0016a004394401c20249f0923e0000001bda00000000000000003f66203a030d4010e0e129f44074061a8031e4c2c9000006200000000000000005b80203a030d40120460016a0249f0802600043944044001892afca200000000000000000000000000000023a50138800e2c215d180000000000000000000000000474a061a802a01c002cc0087288068c0186a1691800000000000000005102203a030d4010e0e17d444074061a80342a437fe0000000000000000c0ec203a030d4018b5c0013a0249f09bc59000000000004074061a8061a803e8400000e9bbc0000000000203a030d4030d400013a0249f08028800830efb580000000c0400000000001368c186a00b0ea0009d0061a8503510021ca2041a00830e7)
theorem lynx0LLLHLLHHRun : lynx0LLLHLLHHTree.run (check lynx0Rule) lynx0LLLHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLHLLHTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLHLLHLTree lynx0LLLHLLHHTree
theorem lynx0LLLHLLHRun : lynx0LLLHLLHTree.run (check lynx0Rule) lynx0LLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLLHLRun,lynx0LLLHLLHHRun⟩
def lynx0LLLHLLTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLHLLLTree lynx0LLLHLLHTree
theorem lynx0LLLHLLRun : lynx0LLLHLLTree.run (check lynx0Rule) lynx0LLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLLLRun,lynx0LLLHLLHRun⟩

def lynx0LLLHLHBox : Block 7 := Tree.upper lynx0LLLHLBox 0 0xbf68

def lynx0LLLHLHLBox : Block 7 := Tree.lower lynx0LLLHLHBox 0 0x11f1c
def lynx0LLLHLHLTree : Tree 7 :=
  (Bits.readTree 3 0x22a8000000000000000000000000000000203a022ece0e53e16d800000000000000000000000000000042a8861a80244180030c008728a03a01adb00e57e13a180000000000413a861a8029678001dc00872880380020c39f01a00000011360000000000000000000023a5022de2128901369000000000000000000000000000000102d5186a00e30c000c50021ca2f840000012bf6000000000023a502e216153f015f0101d0186a00eb900004d0021ca2011400830e702f600c3504)
theorem lynx0LLLHLHLRun : lynx0LLLHLHLTree.run (check lynx0Rule) lynx0LLLHLHLBox = true :=
  by
    decide +kernel

def lynx0LLLHLHHBox : Block 7 := Tree.upper lynx0LLLHLHBox 0 0x11f1c

def lynx0LLLHLHHLBox : Block 7 := Tree.lower lynx0LLLHLHHBox 2 0x249f

def lynx0LLLHLHHLLBox : Block 7 := Tree.lower lynx0LLLHLHHLBox 4 0x61a8
def lynx0LLLHLHHLLTree : Tree 7 :=
  (Bits.readTree 3 0x65b40000000000000000000000000000002605a30d400b4401ae5800000000000000000000000000000097708886603713800630061a82474a00ea600d79037d5000000000011d280693404fb7000760021ca2e02000000000012a030c6ba05f9a0007400c3504017f00830e7)
theorem lynx0LLLHLHHLLRun : lynx0LLLHLHHLLTree.run (check lynx0Rule) lynx0LLLHLHHLLBox = true :=
  by
    decide +kernel

def lynx0LLLHLHHLHBox : Block 7 := Tree.upper lynx0LLLHLHHLBox 4 0x61a8
def lynx0LLLHLHHLHTree : Tree 7 :=
  (Bits.readTree 4 0x11a00000000000000000000000000000000f6520c350053a5095280000000000000000000000000000007df088d52830e0000628010e5147c0000000000000000000000000000000203a029cf8105d21761000000000000000000000000000000101d0186a008b7a000c50021ca201b700c35049cbb0000000000101d0186a0071820e4e000000000000000000000542c00000000002192e28762109da10b4f16bea0941e0003d0021ca2014000c350401e400830e7b09800000000000000000000000000000080e80271001c44858780000000000000000000000000000004074035e141590800314008728b20200000000000000000000000000000011d2810334070510c47800000000000000000000000000000085768a0fb03d3d800628010e5100db8061a8240740138800eb24203a0131c60aff40007a004394555d000000000011d2810e37071b40007500c3504014700830e7050c00927c5)
theorem lynx0LLLHLHHLHRun : lynx0LLLHLHHLHTree.run (check lynx0Rule) lynx0LLLHLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLHLHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLHLHHLLTree lynx0LLLHLHHLHTree
theorem lynx0LLLHLHHLRun : lynx0LLLHLHHLTree.run (check lynx0Rule) lynx0LLLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLHHLLRun,lynx0LLLHLHHLHRun⟩

def lynx0LLLHLHHHBox : Block 7 := Tree.upper lynx0LLLHLHHBox 2 0x249f

def lynx0LLLHLHHHLBox : Block 7 := Tree.lower lynx0LLLHLHHHBox 1 0x21ca
def lynx0LLLHLHHHLTree : Tree 7 :=
  (Bits.readTree 2 0x13060000000000000000000000000000000f55a0c739076450d7f0000000000000000000000000000000f418186a0186a0000c400c3504ddfa0000000000100c6186a00b6270007800830e7)
theorem lynx0LLLHLHHHLRun : lynx0LLLHLHHHLTree.run (check lynx0Rule) lynx0LLLHLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLHLHHHHBox : Block 7 := Tree.upper lynx0LLLHLHHHBox 1 0x21ca

def lynx0LLLHLHHHHLBox : Block 7 := Tree.lower lynx0LLLHLHHHHBox 4 0x61a8
def lynx0LLLHLHHHHLTree : Tree 7 :=
  (Bits.readTree 2 0x171e00000000000000000000000000000008db50286082825066d800000000000000000c46000000000023a500caf80c9e80018c0186a09f50340000000000474a0263b82622c2be004dc0000000000000000a0c7000000000011d28064f4064f4000d600c3504017d00830e7)
theorem lynx0LLLHLHHHHLRun : lynx0LLLHLHHHHLTree.run (check lynx0Rule) lynx0LLLHLHHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLHLHHHHHBox : Block 7 := Tree.upper lynx0LLLHLHHHHBox 4 0x61a8

def lynx0LLLHLHHHHHLBox : Block 7 := Tree.lower lynx0LLLHLHHHHHBox 6 0x830e
def lynx0LLLHLHHHHHLTree : Tree 7 :=
  (Bits.readTree 4 0x6101d00657c064f40ec3c03f98000000000000000000000000000000413042bf202bf20003680186a10050c030d41279a80000000000101d00cebe091c70f6890000000000101d00cebe091c70007800c3504011e0032af292a00000000000000000000734dd000000000010dce11d2811d28000d80041877)
theorem lynx0LLLHLHHHHHLRun : lynx0LLLHLHHHHHLTree.run (check lynx0Rule) lynx0LLLHLHHHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLHLHHHHHHBox : Block 7 := Tree.upper lynx0LLLHLHHHHHBox 6 0x830e
def lynx0LLLHLHHHHHHTree : Tree 7 :=
  (Bits.readTree 9 0x43dc000000000000000000000000000000384b01a1e8151d03f000000000000000000000000000000003dd04186a017fec39fe0000000000000000274e00000000001fc1e0f6920f5500018a0124f88036a0147a2f0a9800000000000000000000000000000080e8084d004d018006300a77b0c6a8000000000000000000000000000000203a01c18e10c8c0018c0027f6da2d0000000000000000000000000000000f80707bde075a5000c50032af2ad3a000000000000000000000000000000203a01674a1674a0018e00c35080b520186a090fa000000000000000000000000000000080e8025ac8254b85f880000000000000000000000000000004074014d8014a40003140493e12a5a000000000000000000000000000000101d00658e065040914500000000000000000000000000000010d490b5710b571000c80061a8401ba00c3504039d00927c50a6300c4957)
theorem lynx0LLLHLHHHHHHRun : lynx0LLLHLHHHHHHTree.run (check lynx0Rule) lynx0LLLHLHHHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLHLHHHHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLHLHHHHHLTree lynx0LLLHLHHHHHHTree
theorem lynx0LLLHLHHHHHRun : lynx0LLLHLHHHHHTree.run (check lynx0Rule) lynx0LLLHLHHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLHHHHHLRun,lynx0LLLHLHHHHHHRun⟩
def lynx0LLLHLHHHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLLHLHHHHLTree lynx0LLLHLHHHHHTree
theorem lynx0LLLHLHHHHRun : lynx0LLLHLHHHHTree.run (check lynx0Rule) lynx0LLLHLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLHHHHLRun,lynx0LLLHLHHHHHRun⟩
def lynx0LLLHLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx0LLLHLHHHLTree lynx0LLLHLHHHHTree
theorem lynx0LLLHLHHHRun : lynx0LLLHLHHHTree.run (check lynx0Rule) lynx0LLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLHHHLRun,lynx0LLLHLHHHHRun⟩
def lynx0LLLHLHHTree : Tree 7 :=
  .fork 2 0x249f lynx0LLLHLHHLTree lynx0LLLHLHHHTree
theorem lynx0LLLHLHHRun : lynx0LLLHLHHTree.run (check lynx0Rule) lynx0LLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLHHLRun,lynx0LLLHLHHHRun⟩
def lynx0LLLHLHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLHLHLTree lynx0LLLHLHHTree
theorem lynx0LLLHLHRun : lynx0LLLHLHTree.run (check lynx0Rule) lynx0LLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLHLRun,lynx0LLLHLHHRun⟩
def lynx0LLLHLTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLHLLTree lynx0LLLHLHTree
theorem lynx0LLLHLRun : lynx0LLLHLTree.run (check lynx0Rule) lynx0LLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLLRun,lynx0LLLHLHRun⟩

def lynx0LLLHHBox : Block 7 := Tree.upper lynx0LLLHBox 4 0xc350

def lynx0LLLHHLBox : Block 7 := Tree.lower lynx0LLLHHBox 0 0xbf68

def lynx0LLLHHLLBox : Block 7 := Tree.lower lynx0LLLHHLBox 0 0x5fb4

def lynx0LLLHHLLLBox : Block 7 := Tree.lower lynx0LLLHHLLBox 0 0x2fda

def lynx0LLLHHLLLLBox : Block 7 := Tree.lower lynx0LLLHHLLLBox 6 0x830e

def lynx0LLLHHLLLLLBox : Block 7 := Tree.lower lynx0LLLHHLLLLBox 3 0xc350
def lynx0LLLHHLLLLLTree : Tree 7 :=
  (.leaf 5)
theorem lynx0LLLHHLLLLLRun : lynx0LLLHHLLLLLTree.run (check lynx0Rule) lynx0LLLHHLLLLLBox = true :=
  by
    decide +kernel

def lynx0LLLHHLLLLHBox : Block 7 := Tree.upper lynx0LLLHHLLLLBox 3 0xc350

def lynx0LLLHHLLLLHLBox : Block 7 := Tree.lower lynx0LLLHHLLLLHBox 1 0x21ca

def lynx0LLLHHLLLLHLLBox : Block 7 := Tree.lower lynx0LLLHHLLLLHLBox 4 0x124f8
def lynx0LLLHHLLLLHLLTree : Tree 7 :=
  (Bits.readTree 8 0xfbfd40000000000000001de5c61a802d69061a8051d0830b60b011725935e0000000000186a0101d0186a0074950c119c000009c4ac0000010e3461a803827061a802fdd430aa36017206825b0000000000186a00e09c0eb680c903000b40008722c3118c3118c31180000000000000000b5a4186a0186a0000b80155cc401ca0020c378a4ba0000000000000001058830d401c13830d4022d8218547a80dc2b5fe5000000046180000080e80c3500c3500005a00043916188c6188c6188c0000000000000000704e0c3500c3500005c00aae6200e5001061b8156807a12282c28009fdb033280087295000070124f8406ca0041877)
theorem lynx0LLLHHLLLLHLLRun : lynx0LLLHHLLLLHLLTree.run (check lynx0Rule) lynx0LLLHHLLLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLLHHLLLLHLHBox : Block 7 := Tree.upper lynx0LLLHHLLLLHLBox 4 0x124f8
def lynx0LLLHHLLLLHLHTree : Tree 7 :=
  (Bits.readTree 8 0x67994000003f2b6000000a8ae30d4016b4830d401d188185826809063465900000000000c35005ad20c35000e2f8592101638b987200000016878c35005ad20c350000000406d400000a294400000025d030d4016b4830d4008d1e1854a200be53585300000000980c3500704e0c35004f9a0005a00043916188c6188c6188c00000000000000005ad20c3500c3500005c00aae6200e5001061b815600aae6281c60009fdb023600087295000070124f8404d10041877)
theorem lynx0LLLHHLLLLHLHRun : lynx0LLLHHLLLLHLHTree.run (check lynx0Rule) lynx0LLLHHLLLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLLHHLLLLHLTree : Tree 7 :=
  .fork 4 0x124f8 lynx0LLLHHLLLLHLLTree lynx0LLLHHLLLLHLHTree
theorem lynx0LLLHHLLLLHLRun : lynx0LLLHHLLLLHLTree.run (check lynx0Rule) lynx0LLLHHLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLLLLHLLRun,lynx0LLLHHLLLLHLHRun⟩

def lynx0LLLHHLLLLHHBox : Block 7 := Tree.upper lynx0LLLHHLLLLHBox 1 0x21ca
def lynx0LLLHHLLLLHHTree : Tree 7 :=
  (.leaf 0x5ec7700000c3118c3118186a0101d0186a000000)
theorem lynx0LLLHHLLLLHHRun : lynx0LLLHHLLLLHHTree.run (check lynx0Rule) lynx0LLLHHLLLLHHBox = true :=
  by
    decide +kernel
def lynx0LLLHHLLLLHTree : Tree 7 :=
  .fork 1 0x21ca lynx0LLLHHLLLLHLTree lynx0LLLHHLLLLHHTree
theorem lynx0LLLHHLLLLHRun : lynx0LLLHHLLLLHTree.run (check lynx0Rule) lynx0LLLHHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLLLLHLRun,lynx0LLLHHLLLLHHRun⟩
def lynx0LLLHHLLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLLHHLLLLLTree lynx0LLLHHLLLLHTree
theorem lynx0LLLHHLLLLRun : lynx0LLLHHLLLLTree.run (check lynx0Rule) lynx0LLLHHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLLLLLRun,lynx0LLLHHLLLLHRun⟩

def lynx0LLLHHLLLHBox : Block 7 := Tree.upper lynx0LLLHHLLLBox 6 0x830e
def lynx0LLLHHLLLHTree : Tree 7 :=
  (Bits.readTree 2 0x21130000015949400000000030c46061a804074061a80000002e2e60000000000000000796a8c34f85ad20c350077340005b8010e5150000700c3504)
theorem lynx0LLLHHLLLHRun : lynx0LLLHHLLLHTree.run (check lynx0Rule) lynx0LLLHHLLLHBox = true :=
  by
    decide +kernel
def lynx0LLLHHLLLTree : Tree 7 :=
  .fork 6 0x830e lynx0LLLHHLLLLTree lynx0LLLHHLLLHTree
theorem lynx0LLLHHLLLRun : lynx0LLLHHLLLTree.run (check lynx0Rule) lynx0LLLHHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLLLLRun,lynx0LLLHHLLLHRun⟩

def lynx0LLLHHLLHBox : Block 7 := Tree.upper lynx0LLLHHLLBox 0 0x2fda
def lynx0LLLHHLLHTree : Tree 7 :=
  (Bits.readTree 4 0xf4f012dc822730000000000000000c3500704e0c3500000007128c0000000000000000730c61a7c31fd861a8037670002d4008728a800038061a825dc7800006188c000000c350080e80c35000000052c180a700dadb80000000000c35005ad20c3500711a856d7009488000000000000000c34f0704e0c35008fe30005a00927c280ca0010e5150000700c3504029300830e7)
theorem lynx0LLLHHLLHRun : lynx0LLLHHLLHTree.run (check lynx0Rule) lynx0LLLHHLLHBox = true :=
  by
    decide +kernel
def lynx0LLLHHLLTree : Tree 7 :=
  .fork 0 0x2fda lynx0LLLHHLLLTree lynx0LLLHHLLHTree
theorem lynx0LLLHHLLRun : lynx0LLLHHLLTree.run (check lynx0Rule) lynx0LLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLLLRun,lynx0LLLHHLLHRun⟩

def lynx0LLLHHLHBox : Block 7 := Tree.upper lynx0LLLHHLBox 0 0x5fb4
def lynx0LLLHHLHTree : Tree 7 :=
  (Bits.readTree 6 0x8fee00000000000000030d4016b4830d40000001157300000000000000000000186a00b5a4186a009ed9000b50021ca299f80000000000000000000000000c350074b30c35005fdd000628010e51510dc0000000000000000000061a804074061a80233b4002d4008728803840493e1247800000037b400000000000000061a804074061a8021c1c30d3e1d21030d401875816487000300000000000000001869f101d0186a009022000b50124f8401320021ca2022200c4957044c0124f85c3118c3118c311800000000001869f07ef4186a011fad000b800c3504a460000000000000000c350080e80c3500438387e9c00000000000000061a802d69061a8031e2430d401c13830d401979c160201b6f000000000000000186a00ec33186a00bc1c000b10124f848db00000061a7c3827061a8036c9022db00000019ee00000186a00e09c186a00c2860009e0124f8401400041877029a0124f8503630021ca2c3118c3118c31180000000000186a007ef4186a0114ac000b800c3504051000830e7)
theorem lynx0LLLHHLHRun : lynx0LLLHHLHTree.run (check lynx0Rule) lynx0LLLHHLHBox = true :=
  by
    decide +kernel
def lynx0LLLHHLTree : Tree 7 :=
  .fork 0 0x5fb4 lynx0LLLHHLLTree lynx0LLLHHLHTree
theorem lynx0LLLHHLRun : lynx0LLLHHLTree.run (check lynx0Rule) lynx0LLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLLRun,lynx0LLLHHLHRun⟩

def lynx0LLLHHHBox : Block 7 := Tree.upper lynx0LLLHHBox 0 0xbf68

def lynx0LLLHHHLBox : Block 7 := Tree.lower lynx0LLLHHHBox 0 0x11f1c
def lynx0LLLHHHLTree : Tree 7 :=
  (Bits.readTree 3 0x2fec000000000000000000000000061a803827061a80204742b0000000000000000000000000030d401c13830d401181400182004394516700000000000000000000000001869f101d0186a00b7b30a508000000c5a8000000000000000c34f880e80c350054f2000628010e5100db0061a8261a804034061a80258802df2800000c35007c938c3500528c0003b8010e5161a804074061a8031df02097000000000000000186a0101d0186a009f360009e0021ca2011b00c3504023b00830e7)
theorem lynx0LLLHHHLRun : lynx0LLLHHHLTree.run (check lynx0Rule) lynx0LLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLLHHHHBox : Block 7 := Tree.upper lynx0LLLHHHBox 0 0x11f1c
def lynx0LLLHHHHTree : Tree 7 :=
  (Bits.readTree 7 0x7ab80000000000000000000000000c34f8704e0c35003f7987ab80000000000000000000000000c34f8704e0c35003f79800620010e516c1400000000000000061a802d69061a802204c3488000000000000000000000000061a803827061a802786025a0000000000000000000000000186a00e09c186a009ada000c20032af2d4ee000000000000000000000000030d40203a030d401e3a60018e00c3508054a01892ae05a20249f0b44700000000000000000000000001869f10022186a00a526000c50021ca2048b00c3504c3500704e0c35004662061a803827061a802331000144008728b3620000013c3e0000030d401c13830d4015f74186a00e09c186a00a3c10c35007f318c350054ef0002880195797da203066000000000000000000000000030d40203a030d401e3a6001b400c3509862300000030d401f50a30d402ec4c000f800830ee04f80249f0b86a00f4d1186a00ae39000510021ca203c200c350404bc00830e7)
theorem lynx0LLLHHHHRun : lynx0LLLHHHHTree.run (check lynx0Rule) lynx0LLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLLHHHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLLHHHLTree lynx0LLLHHHHTree
theorem lynx0LLLHHHRun : lynx0LLLHHHTree.run (check lynx0Rule) lynx0LLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHHLRun,lynx0LLLHHHHRun⟩
def lynx0LLLHHTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLLHHLTree lynx0LLLHHHTree
theorem lynx0LLLHHRun : lynx0LLLHHTree.run (check lynx0Rule) lynx0LLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHHLRun,lynx0LLLHHHRun⟩
def lynx0LLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx0LLLHLTree lynx0LLLHHTree
theorem lynx0LLLHRun : lynx0LLLHTree.run (check lynx0Rule) lynx0LLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLHLRun,lynx0LLLHHRun⟩
def lynx0LLLTree : Tree 7 :=
  .fork 2 0x186a lynx0LLLLTree lynx0LLLHTree
theorem lynx0LLLRun : lynx0LLLTree.run (check lynx0Rule) lynx0LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLLRun,lynx0LLLHRun⟩

def lynx0LLHBox : Block 7 := Tree.upper lynx0LLBox 2 0x30d4

def lynx0LLHLBox : Block 7 := Tree.lower lynx0LLHBox 4 0xc350

def lynx0LLHLLBox : Block 7 := Tree.lower lynx0LLHLBox 0 0xbf68
def lynx0LLHLLTree : Tree 7 :=
  (Bits.readTree 5 0x2aee00000000000000005dbc00000000000f3cb186a013c5c0b0e00000000000000000000000000704e0c3500c350000588010e516d60000005a2380000000000386b461a8061a8000274020c39f0c4630c4630c4600000000000000002d69061a8061a80002e0030d4135e8c0466881e380000000000000002d69061a8061a80201d980000000000000005a2c0000002d69061a8061a802f24d000006188c6188c060278704e0c35005bb88682c03d1d2eb9c80000068ce800000704e0c3500c3500005a0010e5150000700c350401b600830e7029a002fda1037a005fb41)
theorem lynx0LLHLLRun : lynx0LLHLLTree.run (check lynx0Rule) lynx0LLHLLBox = true :=
  by
    decide +kernel

def lynx0LLHLHBox : Block 7 := Tree.upper lynx0LLHLBox 0 0xbf68

def lynx0LLHLHLBox : Block 7 := Tree.lower lynx0LLHLHBox 1 0x21ca
def lynx0LLHLHLTree : Tree 7 :=
  (Bits.readTree 2 0xb45b000000e09c17d651420b0825a1c13830d4020cba0009e023e383011000000066300000000000e09c186a0186a00009d00c3504)
theorem lynx0LLHLHLRun : lynx0LLHLHLTree.run (check lynx0Rule) lynx0LLHLHLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHBox : Block 7 := Tree.upper lynx0LLHLHBox 1 0x21ca

def lynx0LLHLHHLBox : Block 7 := Tree.lower lynx0LLHLHHBox 3 0xc350

def lynx0LLHLHHLLBox : Block 7 := Tree.lower lynx0LLHLHHLBox 0 0x11f1c
def lynx0LLHLHHLLTree : Tree 7 :=
  (.leaf 0x1d5c00000010a600000000000000000000101d013fa21298b)
theorem lynx0LLHLHHLLRun : lynx0LLHLHHLLTree.run (check lynx0Rule) lynx0LLHLHHLLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHLHBox : Block 7 := Tree.upper lynx0LLHLHHLBox 0 0x11f1c

def lynx0LLHLHHLHLBox : Block 7 := Tree.lower lynx0LLHLHHLHBox 2 0x493e

def lynx0LLHLHHLHLLBox : Block 7 := Tree.lower lynx0LLHLHHLHLBox 3 0x61a8
def lynx0LLHLHHLHLLTree : Tree 7 :=
  (.leaf 0xed5000000000000000000000000000000116081482014820)
theorem lynx0LLHLHHLHLLRun : lynx0LLHLHHLHLLTree.run (check lynx0Rule) lynx0LLHLHHLHLLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHLHLHBox : Block 7 := Tree.upper lynx0LLHLHHLHLBox 3 0x61a8

def lynx0LLHLHHLHLHLBox : Block 7 := Tree.lower lynx0LLHLHHLHLHBox 6 0x830e
def lynx0LLHLHHLHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x1f15000000000000000382310000000000080e809a6309a63065f50000000000000006394f0000000000101d010d1d10d1d000c700927c5ae20927b00000000000000060f080000000000110a11036a1036a000d80061a85)
theorem lynx0LLHLHHLHLHLRun : lynx0LLHLHHLHLHLTree.run (check lynx0Rule) lynx0LLHLHHLHLHLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHLHLHHBox : Block 7 := Tree.upper lynx0LLHLHHLHLHBox 6 0x830e
def lynx0LLHLHHLHLHHTree : Tree 7 :=
  (Bits.readTree 9 0x45228000000000000001a8db8000000000038ecc58de058de0310c0000000000000000000000000000001d1ae30d4030d400018a00655e4037401892af147e0000000000000006079700000000001093d1482014820000c90061a859e2f0000000000000003c07000000000000e1640ea600ea60093ce000000000000000352710000000000101d00d8b20d8b2000c800927c5b0410000000000000004d87400000000000e1781220612206000c8014ef61c86200000000000000036bf600000000001ea6a146761456c1938c0000000000000006da9800000000004074027100271000031c0249f162688000000000000000d1d9800000000003c03836584364c800320053bd86def00000000000000005ff500000000000f0e7088ca088ca09fb80000000000000002953e0000000000203a012b6e12b6e0018e0124f8b8d30000000000000000000000000000000efe109853097e4000c5014ef6102aa003b21205840036ee3e653000000000000000731f400000000000fdcd12f9f12f9f000c80013fb6bb38000000000000000000000000000000752805766857668006280195797307000000000000000202620000000000104000a3c10a3c1000c70061a850b3800c49570b64003d093)
theorem lynx0LLHLHHLHLHHRun : lynx0LLHLHHLHLHHTree.run (check lynx0Rule) lynx0LLHLHHLHLHHBox = true :=
  by
    decide +kernel
def lynx0LLHLHHLHLHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLHLHHLHLHLTree lynx0LLHLHHLHLHHTree
theorem lynx0LLHLHHLHLHRun : lynx0LLHLHHLHLHTree.run (check lynx0Rule) lynx0LLHLHHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHLHLHLRun,lynx0LLHLHHLHLHHRun⟩
def lynx0LLHLHHLHLTree : Tree 7 :=
  .fork 3 0x61a8 lynx0LLHLHHLHLLTree lynx0LLHLHHLHLHTree
theorem lynx0LLHLHHLHLRun : lynx0LLHLHHLHLTree.run (check lynx0Rule) lynx0LLHLHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHLHLLRun,lynx0LLHLHHLHLHRun⟩

def lynx0LLHLHHLHHBox : Block 7 := Tree.upper lynx0LLHLHHLHBox 2 0x493e
def lynx0LLHLHHLHHTree : Tree 7 :=
  (Bits.readTree 1 0x2ba5c000000000000000d6f8c00000000003fc0c61a8061a803f7f0000000000000004c2a800000000000ff03186a0186a0000c600830e7)
theorem lynx0LLHLHHLHHRun : lynx0LLHLHHLHHTree.run (check lynx0Rule) lynx0LLHLHHLHHBox = true :=
  by
    decide +kernel
def lynx0LLHLHHLHTree : Tree 7 :=
  .fork 2 0x493e lynx0LLHLHHLHLTree lynx0LLHLHHLHHTree
theorem lynx0LLHLHHLHRun : lynx0LLHLHHLHTree.run (check lynx0Rule) lynx0LLHLHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHLHLRun,lynx0LLHLHHLHHRun⟩
def lynx0LLHLHHLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLHLHHLLTree lynx0LLHLHHLHTree
theorem lynx0LLHLHHLRun : lynx0LLHLHHLTree.run (check lynx0Rule) lynx0LLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHLLRun,lynx0LLHLHHLHRun⟩

def lynx0LLHLHHHBox : Block 7 := Tree.upper lynx0LLHLHHBox 3 0xc350

def lynx0LLHLHHHLBox : Block 7 := Tree.lower lynx0LLHLHHHBox 6 0x830e
def lynx0LLHLHHHLTree : Tree 7 :=
  (.leaf 0xc31180000000000101d01412c1412c)
theorem lynx0LLHLHHHLRun : lynx0LLHLHHHLTree.run (check lynx0Rule) lynx0LLHLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHHHBox : Block 7 := Tree.upper lynx0LLHLHHHBox 6 0x830e

def lynx0LLHLHHHHLBox : Block 7 := Tree.lower lynx0LLHLHHHHBox 6 0xc495

def lynx0LLHLHHHHLLBox : Block 7 := Tree.lower lynx0LLHLHHHHLBox 2 0x493e

def lynx0LLHLHHHHLLLBox : Block 7 := Tree.lower lynx0LLHLHHHHLLBox 4 0x61a8
def lynx0LLHLHHHHLLLTree : Tree 7 :=
  (Bits.readTree 3 0x2cb38000000000000001274a00000000000407402e2102e0082cb200000000000000011bad4000000000041be0311543115438a280000000000000014aa68000000000080e8057e4057e400063801957900dd80927c2746000000000000000039dc30000000000112ef1037a102d6000c7011f1c1)
theorem lynx0LLHLHHHHLLLRun : lynx0LLHLHHHHLLLTree.run (check lynx0Rule) lynx0LLHLHHHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHHHLLHBox : Block 7 := Tree.upper lynx0LLHLHHHHLLBox 4 0x61a8

def lynx0LLHLHHHHLLHLBox : Block 7 := Tree.lower lynx0LLHLHHHHLLHBox 2 0x3d09

def lynx0LLHLHHHHLLHLLBox : Block 7 := Tree.lower lynx0LLHLHHHHLLHLBox 1 0x32af
def lynx0LLHLHHHHLLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x17820000000000000000503500000000000704e037e6837e6870fa0000000000000001ff5e00000000001d02013880138800018c0249f093220000000000000000000000000000001c138186961714600188023e383bc20000000000000000000000000000000e5840520b0520b0c25800000000000000000000000000000075e883a5903a590006280927c26cd0000000000000000000000000000000e53c0a1760a106000c3011f1c102a50036ee3)
theorem lynx0LLHLHHHHLLHLLRun : lynx0LLHLHHHHLLHLLTree.run (check lynx0Rule) lynx0LLHLHHHHLLHLLBox = true :=
  by
    decide +kernel

def lynx0LLHLHHHHLLHLHBox : Block 7 := Tree.upper lynx0LLHLHHHHLLHLBox 1 0x32af
def lynx0LLHLHHHHLLHLHTree : Tree 7 :=
  (Bits.readTree 9 0x6186ca3c0000000000000030c46000000000003b1d424e1424e142a5c800000000000000100d980000000000704e04eff04ee80625f00000000000000025b1300000000000e3f109c4009c40000c700aae6501ba003b21202af00f424402e100a3d1787e00000000000000002ec9600000000001c138146b8145ac0018e029dec3745a000000000000000c311800000000000e8ac0ab6a0ab6a000c90013fb604f50124f84a0f0000000000000000185b00000000000704e058ac852d280062808f8e0e1ec1c000000000000000bc0480000000000407402cd582cc280031c028f45f2c480000000000000012ac18000000000080e80598d859698006380a77b0ddd6c0000000000000030c4600000000000407402c4e02c4e000324004fed80b6c0493e131ff0000000000000000f0400000000000101d00b3210b2d9000c6011f1c103ff00927c5)
theorem lynx0LLHLHHHHLLHLHRun : lynx0LLHLHHHHLLHLHTree.run (check lynx0Rule) lynx0LLHLHHHHLLHLHBox = true :=
  by
    decide +kernel
def lynx0LLHLHHHHLLHLTree : Tree 7 :=
  .fork 1 0x32af lynx0LLHLHHHHLLHLLTree lynx0LLHLHHHHLLHLHTree
theorem lynx0LLHLHHHHLLHLRun : lynx0LLHLHHHHLLHLTree.run (check lynx0Rule) lynx0LLHLHHHHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHHHLLHLLRun,lynx0LLHLHHHHLLHLHRun⟩

def lynx0LLHLHHHHLLHHBox : Block 7 := Tree.upper lynx0LLHLHHHHLLHBox 2 0x3d09
def lynx0LLHLHHHHLLHHTree : Tree 7 :=
  (Bits.readTree 3 0x9d5b0000000000000004418b00000000000e09c0ea600ea600928f00000000000000040f6d00000000000719b8b1bc0b1bc0595c8000000000000002c49d80000000000704e091d8891d880064001957900de80927c267c100000000000000036b1900000000000e09c186a015842000c7011f1c1)
theorem lynx0LLHLHHHHLLHHRun : lynx0LLHLHHHHLLHHTree.run (check lynx0Rule) lynx0LLHLHHHHLLHHBox = true :=
  by
    decide +kernel
def lynx0LLHLHHHHLLHTree : Tree 7 :=
  .fork 2 0x3d09 lynx0LLHLHHHHLLHLTree lynx0LLHLHHHHLLHHTree
theorem lynx0LLHLHHHHLLHRun : lynx0LLHLHHHHLLHTree.run (check lynx0Rule) lynx0LLHLHHHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHHHLLHLRun,lynx0LLHLHHHHLLHHRun⟩
def lynx0LLHLHHHHLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0LLHLHHHHLLLTree lynx0LLHLHHHHLLHTree
theorem lynx0LLHLHHHHLLRun : lynx0LLHLHHHHLLTree.run (check lynx0Rule) lynx0LLHLHHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHHHLLLRun,lynx0LLHLHHHHLLHRun⟩

def lynx0LLHLHHHHLHBox : Block 7 := Tree.upper lynx0LLHLHHHHLBox 2 0x493e
def lynx0LLHLHHHHLHTree : Tree 7 :=
  (.leaf 0xc7f700000000000000066aa400000000000fa23186a0186a0)
theorem lynx0LLHLHHHHLHRun : lynx0LLHLHHHHLHTree.run (check lynx0Rule) lynx0LLHLHHHHLHBox = true :=
  by
    decide +kernel
def lynx0LLHLHHHHLTree : Tree 7 :=
  .fork 2 0x493e lynx0LLHLHHHHLLTree lynx0LLHLHHHHLHTree
theorem lynx0LLHLHHHHLRun : lynx0LLHLHHHHLTree.run (check lynx0Rule) lynx0LLHLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHHHLLRun,lynx0LLHLHHHHLHRun⟩

def lynx0LLHLHHHHHBox : Block 7 := Tree.upper lynx0LLHLHHHHBox 6 0xc495
def lynx0LLHLHHHHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx0LLHLHHHHHRun : lynx0LLHLHHHHHTree.run (check lynx0Rule) lynx0LLHLHHHHHBox = true :=
  by
    decide +kernel
def lynx0LLHLHHHHTree : Tree 7 :=
  .fork 6 0xc495 lynx0LLHLHHHHLTree lynx0LLHLHHHHHTree
theorem lynx0LLHLHHHHRun : lynx0LLHLHHHHTree.run (check lynx0Rule) lynx0LLHLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHHHLRun,lynx0LLHLHHHHHRun⟩
def lynx0LLHLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLHLHHHLTree lynx0LLHLHHHHTree
theorem lynx0LLHLHHHRun : lynx0LLHLHHHTree.run (check lynx0Rule) lynx0LLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHHLRun,lynx0LLHLHHHHRun⟩
def lynx0LLHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLHLHHLTree lynx0LLHLHHHTree
theorem lynx0LLHLHHRun : lynx0LLHLHHTree.run (check lynx0Rule) lynx0LLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHHLRun,lynx0LLHLHHHRun⟩
def lynx0LLHLHTree : Tree 7 :=
  .fork 1 0x21ca lynx0LLHLHLTree lynx0LLHLHHTree
theorem lynx0LLHLHRun : lynx0LLHLHTree.run (check lynx0Rule) lynx0LLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLHLRun,lynx0LLHLHHRun⟩
def lynx0LLHLTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLHLLTree lynx0LLHLHTree
theorem lynx0LLHLRun : lynx0LLHLTree.run (check lynx0Rule) lynx0LLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLLRun,lynx0LLHLHRun⟩

def lynx0LLHHBox : Block 7 := Tree.upper lynx0LLHBox 4 0xc350

def lynx0LLHHLBox : Block 7 := Tree.lower lynx0LLHHBox 0 0xbf68
def lynx0LLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x1e000000000000000000000000030d4018c0230d402112017d8024e400000000000000030d401803c30d401e70c1806401d7800274000000000030d400fde82bdbe2b3161c20202152735de000000000030d3e0fde8268f2268f2101d100f5659c1f0000000000186a00aedf0fa240f92a000b5002fda10195005fb4102750010e5203510021ca2c3118c3118c311800000000001869f0520813f3f13cfe000b800c3504)
theorem lynx0LLHHLRun : lynx0LLHHLTree.run (check lynx0Rule) lynx0LLHHLBox = true :=
  by
    decide +kernel

def lynx0LLHHHBox : Block 7 := Tree.upper lynx0LLHHBox 0 0xbf68

def lynx0LLHHHLBox : Block 7 := Tree.lower lynx0LLHHHBox 4 0x124f8

def lynx0LLHHHLLBox : Block 7 := Tree.lower lynx0LLHHHLBox 2 0x493e

def lynx0LLHHHLLLBox : Block 7 := Tree.lower lynx0LLHHHLLBox 0 0x11f1c
def lynx0LLHHHLLLTree : Tree 7 :=
  (Bits.readTree 3 0x5ab80000000000000000000000000c34f8704e0c350069f3061a80338ec61a8035f7400144008728bb8000000061a803103c61a8042900001e0020c39fdca0000003b7000000000000000030d401c13830d40226161b58000001b11200000186a00e09c186a0138540009d00830e7018e00c3504)
theorem lynx0LLHHHLLLRun : lynx0LLHHHLLLTree.run (check lynx0Rule) lynx0LLHHHLLLBox = true :=
  by
    decide +kernel

def lynx0LLHHHLLHBox : Block 7 := Tree.upper lynx0LLHHHLLBox 0 0x11f1c

def lynx0LLHHHLLHLBox : Block 7 := Tree.lower lynx0LLHHHLLHBox 6 0x830e
def lynx0LLHHHLLHLTree : Tree 7 :=
  (Bits.readTree 1 0xd67a00000061a7c3827061a803babc303d2000001869f0e09c186a0116df0007a00c3504)
theorem lynx0LLHHHLLHLRun : lynx0LLHHHLLHLTree.run (check lynx0Rule) lynx0LLHHHLLHLBox = true :=
  by
    decide +kernel

def lynx0LLHHHLLHHBox : Block 7 := Tree.upper lynx0LLHHHLLHBox 6 0x830e

def lynx0LLHHHLLHHLBox : Block 7 := Tree.lower lynx0LLHHHLLHHBox 0 0x14ef6
def lynx0LLHHHLLHHLTree : Tree 7 :=
  (Bits.readTree 3 0x14eb00000000000000006729800000c3500704e0c350071e78006300624abe1a4000000000000000000000669630d401c13830d40207fc0018c0043945f0a0000000000000000000000000186a00e09c186a00f73c000c500c3504)
theorem lynx0LLHHHLLHHLRun : lynx0LLHHHLLHHLTree.run (check lynx0Rule) lynx0LLHHHLLHHLBox = true :=
  by
    decide +kernel

def lynx0LLHHHLLHHHBox : Block 7 := Tree.upper lynx0LLHHHLLHHBox 0 0x14ef6

def lynx0LLHHHLLHHHLBox : Block 7 := Tree.lower lynx0LLHHHLLHHHBox 3 0xc350
def lynx0LLHHHLLHHHLTree : Tree 7 :=
  (Bits.readTree 8 0xab600000000000000000000000001869f0b5a4186a00e3130a0300000000000000003bd640000030d401c13830d401f65a17754000000000000000a020600000000001c13830d4030d40001900124f8803760147a2e03ce01e848b6ff2000000000000000b981e0000030d401c13830d4026f70001900027f6d5360000000000000000000000000186a00e09c186a00f03a000c50032af2a6700000000000000000000000000000000e09c186a0186a0000c80061a8405b000c4957becf186a0186a00003c0021ca2)
theorem lynx0LLHHHLLHHHLRun : lynx0LLHHHLLHHHLTree.run (check lynx0Rule) lynx0LLHHHLLHHHLBox = true :=
  by
    decide +kernel

def lynx0LLHHHLLHHHHBox : Block 7 := Tree.upper lynx0LLHHHLLHHHBox 3 0xc350
def lynx0LLHHHLLHHHHTree : Tree 7 :=
  (Bits.readTree 9 0x61c1f8000000000000000769d000000c3500704e0c3500613600063001957974b0000000000000000000000000186a00b5a4186a00d0bb0abd20000000000000002a3320000030d401c13830d401add217bf0000000000000000710d40000061a7c3827061a803a0fc35fc000000000000000000000000030d3e1c13830d401ba6a0018a0054784037001e8488055600655e586ab80000000000000002b21500000186a00e09c186a00f03a000c700f4244a37640000030d401c13830d401d2f013168000000000000000ac8540000061a803827061a803c0e830d3e1c13830d401ba6a000a20054784028801e848803d600655e406200147a2e0c2601e848b8940000000000000000b66a40000061a7c3827061a803fd440031c004fed81fd40493e102464031255f4f80000000000000000000004925186a00e09c186a0105a8000c60021ca2)
theorem lynx0LLHHHLLHHHHRun : lynx0LLHHHLLHHHHTree.run (check lynx0Rule) lynx0LLHHHLLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLHHHLLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx0LLHHHLLHHHLTree lynx0LLHHHLLHHHHTree
theorem lynx0LLHHHLLHHHRun : lynx0LLHHHLLHHHTree.run (check lynx0Rule) lynx0LLHHHLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHHLLHHHLRun,lynx0LLHHHLLHHHHRun⟩
def lynx0LLHHHLLHHTree : Tree 7 :=
  .fork 0 0x14ef6 lynx0LLHHHLLHHLTree lynx0LLHHHLLHHHTree
theorem lynx0LLHHHLLHHRun : lynx0LLHHHLLHHTree.run (check lynx0Rule) lynx0LLHHHLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHHLLHHLRun,lynx0LLHHHLLHHHRun⟩
def lynx0LLHHHLLHTree : Tree 7 :=
  .fork 6 0x830e lynx0LLHHHLLHLTree lynx0LLHHHLLHHTree
theorem lynx0LLHHHLLHRun : lynx0LLHHHLLHTree.run (check lynx0Rule) lynx0LLHHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHHLLHLRun,lynx0LLHHHLLHHRun⟩
def lynx0LLHHHLLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0LLHHHLLLTree lynx0LLHHHLLHTree
theorem lynx0LLHHHLLRun : lynx0LLHHHLLTree.run (check lynx0Rule) lynx0LLHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHHLLLRun,lynx0LLHHHLLHRun⟩

def lynx0LLHHHLHBox : Block 7 := Tree.upper lynx0LLHHHLBox 2 0x493e
def lynx0LLHHHLHTree : Tree 7 :=
  (Bits.readTree 3 0x7d8f0000000000000002a5c900000186a00b5a4186a012b890cb6f0000000000016b4830d4030d40000f601061cf11f0000000000000000289d00000000000612b0c3500c350000630061a825d0000000000000000000000a874186a0186a00009b0021ca2)
theorem lynx0LLHHHLHRun : lynx0LLHHHLHTree.run (check lynx0Rule) lynx0LLHHHLHBox = true :=
  by
    decide +kernel
def lynx0LLHHHLTree : Tree 7 :=
  .fork 2 0x493e lynx0LLHHHLLTree lynx0LLHHHLHTree
theorem lynx0LLHHHLRun : lynx0LLHHHLTree.run (check lynx0Rule) lynx0LLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHHLLRun,lynx0LLHHHLHRun⟩

def lynx0LLHHHHBox : Block 7 := Tree.upper lynx0LLHHHBox 4 0x124f8
def lynx0LLHHHHTree : Tree 7 :=
  (Bits.readTree 3 0x6480000000000000001869f0b5a4186a00ecf90c34f8466a0c35008938800288010e517b2000000000000000061a7c246cc61a804389000274030d413270000007981000001869f0b5a4186a010e5f0963306c6f800000c34f83f7a0c350089da800468010e5168fc000006b5180000061a7c27c6461a8049f40257e0988107b6300000186a007ef4186a0114ac0009e0021ca2016700c350402e600830e7)
theorem lynx0LLHHHHRun : lynx0LLHHHHTree.run (check lynx0Rule) lynx0LLHHHHBox = true :=
  by
    decide +kernel
def lynx0LLHHHTree : Tree 7 :=
  .fork 4 0x124f8 lynx0LLHHHLTree lynx0LLHHHHTree
theorem lynx0LLHHHRun : lynx0LLHHHTree.run (check lynx0Rule) lynx0LLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHHLRun,lynx0LLHHHHRun⟩
def lynx0LLHHTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LLHHLTree lynx0LLHHHTree
theorem lynx0LLHHRun : lynx0LLHHTree.run (check lynx0Rule) lynx0LLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHHLRun,lynx0LLHHHRun⟩
def lynx0LLHTree : Tree 7 :=
  .fork 4 0xc350 lynx0LLHLTree lynx0LLHHTree
theorem lynx0LLHRun : lynx0LLHTree.run (check lynx0Rule) lynx0LLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLHLRun,lynx0LLHHRun⟩
def lynx0LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx0LLLTree lynx0LLHTree
theorem lynx0LLRun : lynx0LLTree.run (check lynx0Rule) lynx0LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLLRun,lynx0LLHRun⟩

def lynx0LHBox : Block 7 := Tree.upper lynx0LBox 2 0x61a8

def lynx0LHLBox : Block 7 := Tree.lower lynx0LHBox 0 0xbf68
def lynx0LHLTree : Tree 7 :=
  (Bits.readTree 8 0x2fcb0000002b8f000000000006d3a186a0186a008d500000010be800000000001e460c3500c3500731402a72000000000000000000000516e30d4030d40111f6007f4a13f6000000000030cf8033cc30924308fe1672000000469830000000000186a0020ca1768f176890a7f6014b2538d90000000000186a0020ca1768f176890d11e013aa5accc0000000000186a0020fe1705117015000b4002fda1019400830e70275005fb41c54c000001401d80000000000c35000dac0bf888bf7486ef4020e13c99c0000000000186a00194d1813718137000b300830e701940124f840515000872205f30010e52c3118c3118c311800000000000000000000186a0186a0000b800c350407a00021ca2)
theorem lynx0LHLRun : lynx0LHLTree.run (check lynx0Rule) lynx0LHLBox = true :=
  by
    decide +kernel

def lynx0LHHBox : Block 7 := Tree.upper lynx0LHBox 0 0xbf68

def lynx0LHHLBox : Block 7 := Tree.lower lynx0LHHBox 4 0xc350
def lynx0LHHLTree : Tree 7 :=
  (Bits.readTree 5 0x3a830000000000000001e569000000000008f22186a0186a008430000000000000000000008f0c186a0186a00009c00c3504beb50000000000000004dad700000000000b5a4186a0186a00d6a00000000000000006bc0800000000002d69061a8061a8000318047c707d2f9800000000005ad20c3500c3500003d8041873c850000000000000000000000000000000330f861a8061a8000314030d4100d480249f0e9ec000000000000000000001109030d4030d401f07000000a64300000000000806e186a0186a00009d00830e701660021ca2)
theorem lynx0LHHLRun : lynx0LHHLTree.run (check lynx0Rule) lynx0LHHLBox = true :=
  by
    decide +kernel

def lynx0LHHHBox : Block 7 := Tree.upper lynx0LHHBox 4 0xc350
def lynx0LHHHTree : Tree 7 :=
  (Bits.readTree 5 0x12a70000000000000000bbf3000000000005d34186a0186a008e80000000f1c0000000000000000c350025d88bae10bae107c1c0000056e2400000000000cdf461a8061a8000274020c39e2de0000002ce2000000000000000000000e7ea30d4030d40183800000151ce000000000005cdf186a0186a00009d00830e7018e0124f85034800c3504f96a00000000000000001fb2186a0186a008b1081270800000000000abe0c3500c350000468041873c2fe000000000000000000000776030d4030d40118500000000000000000000017e20c3500c3500004f0041873cc846241800000000000000003ee030d4030d400013c0021ca404640186a0807460043945c138000000000000000979680000061a741fbd0534b453368380c0000000000000000875e0000030d400fde82c158287780018a023e38342d800000061a781fbd05023850238001ec020c39f9ce00000000000000030d340f68830d402ddd413c2000000000000000000001565c30d4030d40001380249f0a02ca0186a0937d861a8061a8026331077a00000000000000005a1f186a0186a00009e00c350401050021ca2052100927c3)
theorem lynx0LHHHRun : lynx0LHHHTree.run (check lynx0Rule) lynx0LHHHBox = true :=
  by
    decide +kernel
def lynx0LHHTree : Tree 7 :=
  .fork 4 0xc350 lynx0LHHLTree lynx0LHHHTree
theorem lynx0LHHRun : lynx0LHHTree.run (check lynx0Rule) lynx0LHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LHHLRun,lynx0LHHHRun⟩
def lynx0LHTree : Tree 7 :=
  .fork 0 0xbf68 lynx0LHLTree lynx0LHHTree
theorem lynx0LHRun : lynx0LHTree.run (check lynx0Rule) lynx0LHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LHLRun,lynx0LHHRun⟩
def lynx0LTree : Tree 7 :=
  .fork 2 0x61a8 lynx0LLTree lynx0LHTree
theorem lynx0LRun : lynx0LTree.run (check lynx0Rule) lynx0LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LLRun,lynx0LHRun⟩

def lynx0HBox : Block 7 := Tree.upper lynx0Box 2 0xc350

def lynx0HLBox : Block 7 := Tree.lower lynx0HBox 0 0xbf68
def lynx0HLTree : Tree 7 :=
  (Bits.readTree 8 0x1107c06138000000000000000000000617861a8061a802774007c4800000000000000000000062f0c3500c350077aa028e400000000000000000000013de30d4030d40177ea0006e9a2700000000000000000000030d4030d40162d800000a99420000000000000000104a30d4030d40001680249f07524600000589bb000000039a00000007a8186a0186a00f1da00db941ee900000000000000000000186a0186a00d26e0138c5cd0d00000000000000000583186a0186a0000b4002fda1019400830e70275005fb41b2a90000022496000000000000000003e58c3500c3500581080cdc251eb000000000000000001ef8c3500c35007b0701da34a65f0000000000000000092a186a0186a0000b30124f83019300830e702740124f8406d5000872207b30010e5208920021ca2c3118c3118c311800000000000000000000186a0186a0000b800c3504)
theorem lynx0HLRun : lynx0HLTree.run (check lynx0Rule) lynx0HLBox = true :=
  by
    decide +kernel

def lynx0HHBox : Block 7 := Tree.upper lynx0HBox 0 0xbf68

def lynx0HHLBox : Block 7 := Tree.lower lynx0HHBox 2 0x124f8

def lynx0HHLLBox : Block 7 := Tree.lower lynx0HHLBox 4 0xc350

def lynx0HHLLLBox : Block 7 := Tree.lower lynx0HHLLBox 1 0x21ca
def lynx0HHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x3dcb00000234ed00000000000000001b58186a0186a008472c02af4000000000001f4061a8061a8000238020c39f3e57000000000000000034bc186a0186a00008e00f4243f8000000000000000000000010e30c3500c35007d98322880000000000000000628061a8061a80327100000000000000000000012af186a0186a00009e011f1c1016700830e797449fd1c0000000000000000511461a8061a8000278004394a61506fef00000000000000003806186a0186a00009e00f424303c400c3504)
theorem lynx0HHLLLRun : lynx0HHLLLTree.run (check lynx0Rule) lynx0HHLLLBox = true :=
  by
    decide +kernel

def lynx0HHLLHBox : Block 7 := Tree.upper lynx0HHLLBox 1 0x21ca

def lynx0HHLLHLBox : Block 7 := Tree.lower lynx0HHLLHBox 3 0xc350

def lynx0HHLLHLLBox : Block 7 := Tree.lower lynx0HHLLHLBox 2 0xf424
def lynx0HHLLHLLTree : Tree 7 :=
  (Bits.readTree 5 0x15a0000000afc00000000000316d8c3500c35004b800da40000001a4c000000000000000000000994830d4030d401c5c00000000000106c00000044d7000000000004c2c186a0186a0000d900830e79d50000000000009cc00b04000000000000000024a80c3500c350040de000000000002db42020801392000000000008d5c30d4030d40140001c047c7040434020c39c084800c3512145000000000000dc90000000000000000000005fa4186a0186a0000da0061a85051f0061a84)
theorem lynx0HHLLHLLRun : lynx0HHLLHLLTree.run (check lynx0Rule) lynx0HHLLHLLBox = true :=
  by
    decide +kernel

def lynx0HHLLHLHBox : Block 7 := Tree.upper lynx0HHLLHLBox 2 0xf424

def lynx0HHLLHLHLBox : Block 7 := Tree.lower lynx0HHLLHLHBox 0 0x11f1c
def lynx0HHLLHLHLTree : Tree 7 :=
  (.leaf 0x34800000000000000000000002e5d186a0186a0)
theorem lynx0HHLLHLHLRun : lynx0HHLLHLHLTree.run (check lynx0Rule) lynx0HHLLHLHLBox = true :=
  by
    decide +kernel

def lynx0HHLLHLHHBox : Block 7 := Tree.upper lynx0HHLLHLHBox 0 0x11f1c

def lynx0HHLLHLHHLBox : Block 7 := Tree.lower lynx0HHLLHLHHBox 3 0x61a8

def lynx0HHLLHLHHLLBox : Block 7 := Tree.lower lynx0HHLLHLHHLBox 4 0x61a8
def lynx0HHLLHLHHLLTree : Tree 7 :=
  (Bits.readTree 7 0x2c80007400000002680000000000000000000003ebb186a0186a0089e00000000000072a00000037cf000000000003ddf186a0186a0000d800830e7ff8003998000000a0184eca80000000000000001bef0c3500c3500517a0000000000015fc3095e00000000000000006fbc30d4030d40140001c053bd86a720000000000007578c32780000000000000001b8c0c3500c3500006d8009fdb5495000000000000c5720ad0000000000000000034bc186a0186a0000db00418779ea8000000000005eb07a658049d800000000000a77861a8061a800036800cabc81084020c39e23d000000000000a061a07800000000000000004512186a0186a0000da010c8e3062c0030d44)
theorem lynx0HHLLHLHHLLRun : lynx0HHLLHLHHLLTree.run (check lynx0Rule) lynx0HHLLHLHHLLBox = true :=
  by
    decide +kernel

def lynx0HHLLHLHHLHBox : Block 7 := Tree.upper lynx0HHLLHLHHLBox 4 0x61a8
def lynx0HHLLHLHHLHTree : Tree 7 :=
  (Bits.readTree 7 0x107800000000000000000000000000000000000020ed186a0186a00eba000000000000dc20000004f9c00000000000697830d4030d40001ae02191c7a0e0012c0000001e6505159000000000000000025c6186a0186a008ff800bf40000005280339e40000000000000000c8b861a8061a8023060000000000029d43323800000000000000004d0e30d4030d40001b200655e403be01892ae04160124f8b11b8000000000003d7c2b2580000000000000000ab5061a8061a80354a00000000000144f094fa00000000000000002331186a0186a0000da003b212af3c000000000001572c839a00000000000000004fbc30d4030d40001b60030d492bf800000000000ef00d4e3802b5800000000000c1c0c3500c350044900000000000039982f6b00183a00000000000410430d4030d40001b40124f8a03c000655e409e801061cf5d9000a70000001716000000000000000000000371e186a0186a00bb3a000000000001d5a1a8460000000000000000697830d4030d40177580000000000080191eb3000000000000000018650c3500c3500006d001d9097cbc000000000006d7886b2407bfc00000000000a92461a8061a800036400cabc80b98020c39c0fac043238c311c00c3513b4c0000000000000000000002f93186a0186a00009e014ef61)
theorem lynx0HHLLHLHHLHRun : lynx0HHLLHLHHLHTree.run (check lynx0Rule) lynx0HHLLHLHHLHBox = true :=
  by
    decide +kernel
def lynx0HHLLHLHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0HHLLHLHHLLTree lynx0HHLLHLHHLHTree
theorem lynx0HHLLHLHHLRun : lynx0HHLLHLHHLTree.run (check lynx0Rule) lynx0HHLLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLHLHHLLRun,lynx0HHLLHLHHLHRun⟩

def lynx0HHLLHLHHHBox : Block 7 := Tree.upper lynx0HHLLHLHHBox 3 0x61a8
def lynx0HHLLHLHHHTree : Tree 7 :=
  (.leaf 0x39e8186a0186a0)
theorem lynx0HHLLHLHHHRun : lynx0HHLLHLHHHTree.run (check lynx0Rule) lynx0HHLLHLHHHBox = true :=
  by
    decide +kernel
def lynx0HHLLHLHHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0HHLLHLHHLTree lynx0HHLLHLHHHTree
theorem lynx0HHLLHLHHRun : lynx0HHLLHLHHTree.run (check lynx0Rule) lynx0HHLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLHLHHLRun,lynx0HHLLHLHHHRun⟩
def lynx0HHLLHLHTree : Tree 7 :=
  .fork 0 0x11f1c lynx0HHLLHLHLTree lynx0HHLLHLHHTree
theorem lynx0HHLLHLHRun : lynx0HHLLHLHTree.run (check lynx0Rule) lynx0HHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLHLHLRun,lynx0HHLLHLHHRun⟩
def lynx0HHLLHLTree : Tree 7 :=
  .fork 2 0xf424 lynx0HHLLHLLTree lynx0HHLLHLHTree
theorem lynx0HHLLHLRun : lynx0HHLLHLTree.run (check lynx0Rule) lynx0HHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLHLLRun,lynx0HHLLHLHRun⟩

def lynx0HHLLHHBox : Block 7 := Tree.upper lynx0HHLLHBox 3 0xc350
def lynx0HHLLHHTree : Tree 7 :=
  (Bits.readTree 1 0x4a0a0000000000000000000000000000000a5f430d4030d40144890000000000051d9186a0186a00007900830e7)
theorem lynx0HHLLHHRun : lynx0HHLLHHTree.run (check lynx0Rule) lynx0HHLLHHBox = true :=
  by
    decide +kernel
def lynx0HHLLHTree : Tree 7 :=
  .fork 3 0xc350 lynx0HHLLHLTree lynx0HHLLHHTree
theorem lynx0HHLLHRun : lynx0HHLLHTree.run (check lynx0Rule) lynx0HHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLHLRun,lynx0HHLLHHRun⟩
def lynx0HHLLTree : Tree 7 :=
  .fork 1 0x21ca lynx0HHLLLTree lynx0HHLLHTree
theorem lynx0HHLLRun : lynx0HHLLTree.run (check lynx0Rule) lynx0HHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLLRun,lynx0HHLLHRun⟩

def lynx0HHLHBox : Block 7 := Tree.upper lynx0HHLBox 4 0xc350

def lynx0HHLHLBox : Block 7 := Tree.lower lynx0HHLHBox 1 0x21ca
def lynx0HHLHLTree : Tree 7 :=
  (Bits.readTree 6 0xe28140c80000006ea800000000000000000000c3500c35007dcc0000000000000000000002e7461a8061a80245f1392e00000000000000000de2186a0186a00bf280000000000000000000001dd061a8061a8000278047c70405a0020c39e3650f8b500000000000000000000186a0186a00009e0010e5283900000000000000000000008c4061a8061a8026790225100000000000000000c9e186a0186a0093900000000000000000000006edc61a8061a80002780493e172ed0000000000000000000001305186a0186a00009e011f1c1023200830e7a548073e5111b400000000000000005d9461a8061a80264204a10000000000000000007d0186a0186a00009e00830e7017c0010e5204a400f424307cb00c3504)
theorem lynx0HHLHLRun : lynx0HHLHLTree.run (check lynx0Rule) lynx0HHLHLBox = true :=
  by
    decide +kernel

def lynx0HHLHHBox : Block 7 := Tree.upper lynx0HHLHBox 1 0x21ca

def lynx0HHLHHLBox : Block 7 := Tree.lower lynx0HHLHHBox 4 0x124f8

def lynx0HHLHHLLBox : Block 7 := Tree.lower lynx0HHLHHLBox 2 0xf424
def lynx0HHLHHLLTree : Tree 7 :=
  (Bits.readTree 6 0x1179800000000000000053d500000000000100ec61a8061a803efa0000002d5e000000000000000000000697830d4030d4012cb000000342b000000000000000000000369f186a0186a0000c5011f1c101b600c3504c2fa6000000000002e0e000000000000000000000697830d4030d40186d3400000000000148d0b7fb00000000000000002d10186a0186a0000db0061a84010d004187785ce000002db7e00000000000697830d4030d400013e023e38205ba0186a08061e01061cf6d00000000000000000000000000000000bb2461a8061a8029c0000003114000000000000000000000697830d4030d40001820186a097fc0000000000029d7186a0186a00ef600bd2000000000000000015e68c3500c35006f48800000000000f988c3500c350058900000000000076641afb4311b0000000000008e1061a8061a80003640186a1005f401061dfa1e000000000000000000000260c186a0186a00009e011f1c1031000c350403b100830e7058d0032af2)
theorem lynx0HHLHHLLRun : lynx0HHLHHLLTree.run (check lynx0Rule) lynx0HHLHHLLBox = true :=
  by
    decide +kernel

def lynx0HHLHHLHBox : Block 7 := Tree.upper lynx0HHLHHLBox 2 0xf424
def lynx0HHLHHLHTree : Tree 7 :=
  (Bits.readTree 7 0x19aa00000000000000000000000000000002d9c30d4030d401794186a0186a00a53402a640000005b60157ac00000000000000006d6061a8061a803c5413b840000000000000000362e30d4030d400013a00655e4034600c3508041001892af00f00000035ac0000000000000000000001b22186a0186a0000c5011f1c1032500c35048dd000000000001b22186a0186a00dcd0000000000000000000000279000000000001d9a186a0186a00b1780000000000057842c08000000000000000006d6061a8061a80003680186a12b1c00000105f80000000000051b861a8061a803a8623ec80000000000000000331430d4030d400013a00c350802ca00655e406de0186a0986140dc000000000004ca862e5805e740000000000064c061a8061a800036c0186a13e3c000004cbdc0000000000050a461a8061a802469000000000001c871fab307279000000000001053186a0186a009d7c000000000007678523a01edb4000000000005eb861a8061a8000368043238c07800186a100aa000cabc80f84030d410104c01061dfa3700000106c3000000000000dfc186a0186a00009e011f1c1091800830e7)
theorem lynx0HHLHHLHRun : lynx0HHLHHLHTree.run (check lynx0Rule) lynx0HHLHHLHBox = true :=
  by
    decide +kernel
def lynx0HHLHHLTree : Tree 7 :=
  .fork 2 0xf424 lynx0HHLHHLLTree lynx0HHLHHLHTree
theorem lynx0HHLHHLRun : lynx0HHLHHLTree.run (check lynx0Rule) lynx0HHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLHHLLRun,lynx0HHLHHLHRun⟩

def lynx0HHLHHHBox : Block 7 := Tree.upper lynx0HHLHHBox 4 0x124f8
def lynx0HHLHHHTree : Tree 7 :=
  (Bits.readTree 6 0x20a40000000ca40000000000000000000005fa461a8061a80353a000000370a000000000000000000000171630d4030d400018a0186a09fe00000003f24000000000005fa461a8061a80291000000000000c98914cc05de68000000000003e80c3500c3500401a05b9c00000000000000002f0230d4030d401a5a0000010a4300000000000185d186a0186a00e8000000000007be85430c4a0a800000000000590c61a8061a80003480186a10066c01061df9d50000000000000000000001b58186a0186a00009e011f1c1032f00f4243043200c350404f900830e7)
theorem lynx0HHLHHHRun : lynx0HHLHHHTree.run (check lynx0Rule) lynx0HHLHHHBox = true :=
  by
    decide +kernel
def lynx0HHLHHTree : Tree 7 :=
  .fork 4 0x124f8 lynx0HHLHHLTree lynx0HHLHHHTree
theorem lynx0HHLHHRun : lynx0HHLHHTree.run (check lynx0Rule) lynx0HHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLHHLRun,lynx0HHLHHHRun⟩
def lynx0HHLHTree : Tree 7 :=
  .fork 1 0x21ca lynx0HHLHLTree lynx0HHLHHTree
theorem lynx0HHLHRun : lynx0HHLHTree.run (check lynx0Rule) lynx0HHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLHLRun,lynx0HHLHHRun⟩
def lynx0HHLTree : Tree 7 :=
  .fork 4 0xc350 lynx0HHLLTree lynx0HHLHTree
theorem lynx0HHLRun : lynx0HHLTree.run (check lynx0Rule) lynx0HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLLRun,lynx0HHLHRun⟩

def lynx0HHHBox : Block 7 := Tree.upper lynx0HHBox 2 0x124f8

def lynx0HHHLBox : Block 7 := Tree.lower lynx0HHHBox 3 0xc350

def lynx0HHHLLBox : Block 7 := Tree.lower lynx0HHHLBox 4 0xc350

def lynx0HHHLLLBox : Block 7 := Tree.lower lynx0HHHLLBox 1 0x21ca
def lynx0HHHLLLTree : Tree 7 :=
  (Bits.readTree 4 0x249410e54000000000000000003bc186a0186a00f2281e110000000000000000061a0c3500c35004c842fac20209800000000000193e30d4030d4012460a259800000000000000009df0c3500c3500004f0030d4280b40041873811880aae61cd78021060611a000000000000000001a5186a0186a0000b3011f1c1)
theorem lynx0HHHLLLRun : lynx0HHHLLLTree.run (check lynx0Rule) lynx0HHHLLLBox = true :=
  by
    decide +kernel

def lynx0HHHLLHBox : Block 7 := Tree.upper lynx0HHHLLBox 1 0x21ca

def lynx0HHHLLHLBox : Block 7 := Tree.lower lynx0HHHLLHBox 2 0x155cc

def lynx0HHHLLHLLBox : Block 7 := Tree.lower lynx0HHHLLHLBox 0 0x11f1c
def lynx0HHHLLHLLTree : Tree 7 :=
  (.leaf 0x392500000000000000000000018bb186a0186a0)
theorem lynx0HHHLLHLLRun : lynx0HHHLLHLLTree.run (check lynx0Rule) lynx0HHHLLHLLBox = true :=
  by
    decide +kernel

def lynx0HHHLLHLHBox : Block 7 := Tree.upper lynx0HHHLLHLBox 0 0x11f1c

def lynx0HHHLLHLHLBox : Block 7 := Tree.lower lynx0HHHLLHLHBox 3 0x61a8

def lynx0HHHLLHLHLLBox : Block 7 := Tree.lower lynx0HHHLLHLHLBox 4 0x61a8
def lynx0HHHLLHLHLLTree : Tree 7 :=
  (Bits.readTree 8 0x42c000380000000000000000000000000000000a08861a8061a8035a00000000000000000000000000000000000003ce430d4030d40001b201061cf642005360000000d220354000000000000000000e680c3500c35007830013fc0000004bf84c4040000000000000000bc0061a8061a80240a005ae000000173309554000000000000000029de186a0186a00c30c01e400000005548397f00000000000000000d08461a8061a800036800c35140780004fed80b94031255c0c4404f588e645800000000000cae868a200000000000000000dac0c3500c35004c6800000000000274a0e20a0000000000000000570a30d4030d401f678000000000009810837e000000000000000013bb8c3500c3500006d0020c3bc632000000000000ce14910100000000000000002a9a186a0186a0000db00186a402e7013d62303ee00830e7a44800000000000fa28fefd80000000000000000c770c3500c3500402e0000000000039a8439380000000000000000487e30d4030d40001b4027ac4603be00655e414780061a898f0004e0000003dfd0000000000000000000002ae8186a0186a0000d5014ef61)
theorem lynx0HHHLLHLHLLRun : lynx0HHHLLHLHLLTree.run (check lynx0Rule) lynx0HHHLLHLHLLBox = true :=
  by
    decide +kernel

def lynx0HHHLLHLHLHBox : Block 7 := Tree.upper lynx0HHHLLHLHLBox 4 0x61a8
def lynx0HHHLLHLHLHTree : Tree 7 :=
  (Bits.readTree 6 0xa478000000000002d900000000000000000000009fb0c3500c35004e1a000000000003e5619f76000000000000000017d430d4030d4017be804578000000ba4850a700000000000000000dac0c3500c350070c83e49c00000000000000006d6061a8061a800027400cabcaed00000000000015e80f98700000000000000001b58186a0186a0091ba000000000002ed031174000000000000000032a430d4030d40001b600830efadc000000000007b545317400000000000000006a5461a8061a802a60000000000001f451a77f0000000000000000132e186a0186a0000da004187701dd0032af203ea00830e705b9013d62306bf0030d44d4e00686000000425f0000000000000000000001265186a0186a0000d8014ef61)
theorem lynx0HHHLLHLHLHRun : lynx0HHHLLHLHLHTree.run (check lynx0Rule) lynx0HHHLLHLHLHBox = true :=
  by
    decide +kernel
def lynx0HHHLLHLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx0HHHLLHLHLLTree lynx0HHHLLHLHLHTree
theorem lynx0HHHLLHLHLRun : lynx0HHHLLHLHLTree.run (check lynx0Rule) lynx0HHHLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLLHLHLLRun,lynx0HHHLLHLHLHRun⟩

def lynx0HHHLLHLHHBox : Block 7 := Tree.upper lynx0HHHLLHLHBox 3 0x61a8
def lynx0HHHLLHLHHTree : Tree 7 :=
  (.leaf 0x7aa0000000000000000000000000000000000001fc2186a0186a0)
theorem lynx0HHHLLHLHHRun : lynx0HHHLLHLHHTree.run (check lynx0Rule) lynx0HHHLLHLHHBox = true :=
  by
    decide +kernel
def lynx0HHHLLHLHTree : Tree 7 :=
  .fork 3 0x61a8 lynx0HHHLLHLHLTree lynx0HHHLLHLHHTree
theorem lynx0HHHLLHLHRun : lynx0HHHLLHLHTree.run (check lynx0Rule) lynx0HHHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLLHLHLRun,lynx0HHHLLHLHHRun⟩
def lynx0HHHLLHLTree : Tree 7 :=
  .fork 0 0x11f1c lynx0HHHLLHLLTree lynx0HHHLLHLHTree
theorem lynx0HHHLLHLRun : lynx0HHHLLHLTree.run (check lynx0Rule) lynx0HHHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLLHLLRun,lynx0HHHLLHLHRun⟩

def lynx0HHHLLHHBox : Block 7 := Tree.upper lynx0HHHLLHBox 2 0x155cc
def lynx0HHHLLHHTree : Tree 7 :=
  (Bits.readTree 5 0xb81800000000000fbb87651000000000000000000000c3500c35005b800000000000000000000007138c3500c35005abc00000000000410007964000000000000000018bc30d4030d40001b400c3508034401892ae039c00c350b34200000034df00000000000000000000008ec186a0186a0000c5011f1c19d0800000000000f0d12bb2838658000000000000000c3500c350076a00000010348000000000006a88c3500c35005624000000000003df420baa0000000000000000167c30d4030d40001b400c3509a510000014d02000000000000d2f186a0186a00acd00000000000077f87474c13cf0000000000002a1061a8061a80003680186a10068c01061dc0dc40186a17cd5000000000000000000000083b186a0186a00009e011f1c1054000830e7)
theorem lynx0HHHLLHHRun : lynx0HHHLLHHTree.run (check lynx0Rule) lynx0HHHLLHHBox = true :=
  by
    decide +kernel
def lynx0HHHLLHTree : Tree 7 :=
  .fork 2 0x155cc lynx0HHHLLHLTree lynx0HHHLLHHTree
theorem lynx0HHHLLHRun : lynx0HHHLLHTree.run (check lynx0Rule) lynx0HHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLLHLRun,lynx0HHHLLHHRun⟩
def lynx0HHHLLTree : Tree 7 :=
  .fork 1 0x21ca lynx0HHHLLLTree lynx0HHHLLHTree
theorem lynx0HHHLLRun : lynx0HHHLLTree.run (check lynx0Rule) lynx0HHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLLLRun,lynx0HHHLLHRun⟩

def lynx0HHHLHBox : Block 7 := Tree.upper lynx0HHHLBox 4 0xc350
def lynx0HHHLHTree : Tree 7 :=
  (Bits.readTree 7 0x74f400000000000680435a9000000000000000001f4061a8061a802546c04d90000000000000000000000000061a8061a80002d0008728b31a6de1e19c1a00000000000000030d4030d40105d16e0c06a060000000000000000c3500c35006ad00000000000071e47173000000000000000001f4061a8061a803436000003571e00000000000000030d4030d401e8e000000000001bcc25bff06ef6000000000000000186a0186a0000d90061a8401a2004187702a70124f85f720000000000000000000000000061a8061a8000278047c70410ec055730e64220385000c2000000000000000186a0186a00009e0021ca205ce00830e7)
theorem lynx0HHHLHRun : lynx0HHHLHTree.run (check lynx0Rule) lynx0HHHLHBox = true :=
  by
    decide +kernel
def lynx0HHHLTree : Tree 7 :=
  .fork 4 0xc350 lynx0HHHLLTree lynx0HHHLHTree
theorem lynx0HHHLRun : lynx0HHHLTree.run (check lynx0Rule) lynx0HHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLLRun,lynx0HHHLHRun⟩

def lynx0HHHHBox : Block 7 := Tree.upper lynx0HHHBox 3 0xc350
def lynx0HHHHTree : Tree 7 :=
  (Bits.readTree 1 0xc0c8000000000000000000000000000000078e8c3500c35004674000001d22900000000000000000000186a0186a0000b30021ca2)
theorem lynx0HHHHRun : lynx0HHHHTree.run (check lynx0Rule) lynx0HHHHBox = true :=
  by
    decide +kernel
def lynx0HHHTree : Tree 7 :=
  .fork 3 0xc350 lynx0HHHLTree lynx0HHHHTree
theorem lynx0HHHRun : lynx0HHHTree.run (check lynx0Rule) lynx0HHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHHLRun,lynx0HHHHRun⟩
def lynx0HHTree : Tree 7 :=
  .fork 2 0x124f8 lynx0HHLTree lynx0HHHTree
theorem lynx0HHRun : lynx0HHTree.run (check lynx0Rule) lynx0HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HHLRun,lynx0HHHRun⟩
def lynx0HTree : Tree 7 :=
  .fork 0 0xbf68 lynx0HLTree lynx0HHTree
theorem lynx0HRun : lynx0HTree.run (check lynx0Rule) lynx0HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0HLRun,lynx0HHRun⟩
def lynx0Tree : Tree 7 :=
  .fork 2 0xc350 lynx0LTree lynx0HTree
theorem lynx0Run : lynx0Tree.run (check lynx0Rule) lynx0Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx0LRun,lynx0HRun⟩

end
end Wren.Lynx
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section

def lynx1Rule : Rule := ⟨0x153d8,0xaf0,0x1bf44,0x57e40,0x7724,0x11558,0,0⟩

def lynx1Box : Block 7 := ![(0x17ed0,0x19640),(0,0x4394),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]

def lynx1LBox : Block 7 := Tree.lower lynx1Box 2 0xc350

def lynx1LLBox : Block 7 := Tree.lower lynx1LBox 2 0x61a8

def lynx1LLLBox : Block 7 := Tree.lower lynx1LLBox 2 0x30d4

def lynx1LLLLBox : Block 7 := Tree.lower lynx1LLLBox 2 0x186a

def lynx1LLLLLBox : Block 7 := Tree.lower lynx1LLLLBox 4 0xc350

def lynx1LLLLLLBox : Block 7 := Tree.lower lynx1LLLLLBox 2 0xc35

def lynx1LLLLLLLBox : Block 7 := Tree.lower lynx1LLLLLLBox 2 0x61a
def lynx1LLLLLLLTree : Tree 7 :=
  (Bits.readTree 7 0x180480000000000000000000000000000008b8f8c3500000004c2e00000000008f20b0000002a6d00000101d0186a0005e2084d0000000000119430000000000000000203a030d4000bc40018e0249f090fd5200000000000000022f4830d4000d700012001892af5c70000000000391350000000da58000009b460c35000288800630030d4281b40010e51742a000000000000000023a50186a002430103d3c0000000000000002374830d400189000120004394402940186a09c69cc000000000000000474a061a800209c2343c00000000000000009499084d001413853b7000000000000021108e940c3500081a04e707872918000000f9388e940c3500055d845b3484ac7800000089b88e940c350013fc8712c31180a1be000000420711d28186a0010340009b0010e5201570061a8402130041877836ee000000000000000153d8186a000ce0000900061a85038b0021ca2044600c3504050100830e7)
theorem lynx1LLLLLLLRun : lynx1LLLLLLLTree.run (check lynx1Rule) lynx1LLLLLLLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHBox : Block 7 := Tree.upper lynx1LLLLLLBox 2 0x61a

def lynx1LLLLLLHLBox : Block 7 := Tree.lower lynx1LLLLLLHBox 6 0x830e
def lynx1LLLLLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x112bd186a000000081028c3500000004359461a800b75c000f4004394a52c4074061a8000000245101d0186a0026ec0004a0010e5200c20124f84925a8c350020700001e8020c3bcda3061a8009750000f40186a140998008728a46ae186a007d1011417186a00308508e9407875823710001e8030d42533c474a061a800d7c023a501d97609fbe0007a00c3508016c00830ef53d806555022d70003d0061a8501f10021ca2025a00c3504)
theorem lynx1LLLLLLHLRun : lynx1LLLLLLHLTree.run (check lynx1Rule) lynx1LLLLLLHLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHHBox : Block 7 := Tree.upper lynx1LLLLLLHBox 6 0x830e

def lynx1LLLLLLHHLBox : Block 7 := Tree.lower lynx1LLLLLLHHBox 3 0xc350
def lynx1LLLLLLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x23a5011e84044181d70000000000000000000000000000000203a0186a0034c41e2a0000000000000000000000000000002066c29cde04400001880021ca5e84000000000000000000000000000000114930dd220321c000c50061a8480e8061a80122804074030d4009140000f4004394a33ba1b34e070ca0007a00c3508021e01892af368c07fe2019940003d0061a8504490021ca2)
theorem lynx1LLLLLLHHLRun : lynx1LLLLLLHHLTree.run (check lynx1Rule) lynx1LLLLLLHHLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHHHBox : Block 7 := Tree.upper lynx1LLLLLLHHBox 3 0xc350

def lynx1LLLLLLHHHLBox : Block 7 := Tree.lower lynx1LLLLLLHHHBox 1 0x21ca

def lynx1LLLLLLHHHLLBox : Block 7 := Tree.lower lynx1LLLLLLHHHLBox 4 0x61a8
def lynx1LLLLLLHHHLLTree : Tree 7 :=
  (Bits.readTree 3 0x19ab00000000000000000000000000000004da3061a8000000361800000000000000000000001e78000009b460c3500125c80063800872942910000000000000000000000000000001368c186a0000000886400000000000000000000000000000026d181dace03a6c0018e0021ca403740249f09368c186a0022ba0003d00c4957)
theorem lynx1LLLLLLHHHLLRun : lynx1LLLLLLHHHLLTree.run (check lynx1Rule) lynx1LLLLLLHHHLLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHHHLHBox : Block 7 := Tree.upper lynx1LLLLLLHHHLBox 4 0x61a8

def lynx1LLLLLLHHHLHLBox : Block 7 := Tree.lower lynx1LLLLLLHHHLHBox 6 0xc495
def lynx1LLLLLLHHHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x10585186a000000088078c350015c78001e800872956a203a030d4000000102fa186a0024350003d0010e5200b30124f84)
theorem lynx1LLLLLLHHHLHLRun : lynx1LLLLLLHHHLHLTree.run (check lynx1Rule) lynx1LLLLLLHHHLHLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHHHLHHBox : Block 7 := Tree.upper lynx1LLLLLLHHHLHBox 6 0xc495

def lynx1LLLLLLHHHLHHLBox : Block 7 := Tree.lower lynx1LLLLLLHHHLHHBox 3 0x124f8

def lynx1LLLLLLHHHLHHLLBox : Block 7 := Tree.lower lynx1LLLLLLHHHLHHLBox 1 0x10e5
def lynx1LLLLLLHHHLHHLLTree : Tree 7 :=
  (Bits.readTree 10 0x4e400000000000000000000000000006b2101d0186a0022070b86c00000000000d206000000000000c14203a030d4004d6c1557400000000030c4600000000000088a44074061a8009ad80031c0010e4abbb00000000000000000000000000039b880e80c350013f10400007000439200fa010c8e48f50000000000000000000000000001082203a030d400465a0018e01eb74f3d24000000000000000000000000000000407405af3c07cb00031c02ab99617b0000000000000000000000000002a9880e80c3500119500063800abdb02dc8004391441d0000000000000000000000000008d8101d0186a0025cf0883a0000000000000000000000000011b0203a030d4004b9e0018e0010e44037401e8489390203a030d4004a0c1390203a030d4004a0c000980010e45047f186a0023920003d00f4244012d00e5587a4ea00000000000000000000000000000023a5002710021aa16274000000000000000000000000000000474a045f84074640031c0021c8a31c00000000000000000000000000000008e940c350010d500063807a122474a061a800725c000f4039561c0c580249f16da70000000000000000000000000000001099b186a00290c000c60013fb6)
theorem lynx1LLLLLLHHHLHHLLRun : lynx1LLLLLLHHHLHHLLTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHLLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHHHLHHLHBox : Block 7 := Tree.upper lynx1LLLLLLHHHLHHLBox 1 0x10e5
def lynx1LLLLLLHHHLHHLHTree : Tree 7 :=
  (.leaf 0x357f0000000000000000000000000000001036f186a000000)
theorem lynx1LLLLLLHHHLHHLHRun : lynx1LLLLLLHHHLHHLHTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHLHBox = true :=
  by
    decide +kernel
def lynx1LLLLLLHHHLHHLTree : Tree 7 :=
  .fork 1 0x10e5 lynx1LLLLLLHHHLHHLLTree lynx1LLLLLLHHHLHHLHTree
theorem lynx1LLLLLLHHHLHHLRun : lynx1LLLLLLHHHLHHLTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLHHLLRun,lynx1LLLLLLHHHLHHLHRun⟩

def lynx1LLLLLLHHHLHHHBox : Block 7 := Tree.upper lynx1LLLLLLHHHLHHBox 3 0x124f8

def lynx1LLLLLLHHHLHHHLBox : Block 7 := Tree.lower lynx1LLLLLLHHHLHHHBox 1 0x10e5

def lynx1LLLLLLHHHLHHHLLBox : Block 7 := Tree.lower lynx1LLLLLLHHHLHHHLBox 5 0x13fb
def lynx1LLLLLLHHHLHHHLLTree : Tree 7 :=
  (Bits.readTree 4 0x8262c000000000000000000000000000465880e80c3500000004cc2000000000000000000000000000424101d0186a002310000c7000872201ba0155cc4894b0c350015898001e8072ac3c127000000000000000000000061c0000011d28186a0026e3000c700927c5)
theorem lynx1LLLLLLHHHLHHHLLRun : lynx1LLLLLLHHHLHHHLLTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHHLLBox = true :=
  by
    decide +kernel

def lynx1LLLLLLHHHLHHHLHBox : Block 7 := Tree.upper lynx1LLLLLLHHHLHHHLBox 5 0x13fb
def lynx1LLLLLLHHHLHHHLHTree : Tree 7 :=
  (Bits.readTree 9 0x20bbdc0000000000000000000000000015fa203a030d4000000105c3600000000000690300000025720060a101d0186a0026b60aaba0000000001862300000008c18042fa203a030d4004d6c0018e00087240374027ac49373101d0186a0020490004d00f5ba7bfa40000000000000000000001f1800000203a030d40041a60018e0155ccb5640000000000000000000000150400f444074061a8008cec0031c0055ed8112c0021c8814f805573120e2a101d0186a000000095d880e80c35000fee000268004391006280aae62007b8072ac3c19678000000000000000000000569800000474a004e200435432f280000000000000000000009148000008e9409c6b00f4f00063800439100dd00aae6278f0000011d28186a0023850005f00e5587027700927c5)
theorem lynx1LLLLLLHHHLHHHLHRun : lynx1LLLLLLHHHLHHHLHTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHHLHBox = true :=
  by
    decide +kernel
def lynx1LLLLLLHHHLHHHLTree : Tree 7 :=
  .fork 5 0x13fb lynx1LLLLLLHHHLHHHLLTree lynx1LLLLLLHHHLHHHLHTree
theorem lynx1LLLLLLHHHLHHHLRun : lynx1LLLLLLHHHLHHHLTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLHHHLLRun,lynx1LLLLLLHHHLHHHLHRun⟩

def lynx1LLLLLLHHHLHHHHBox : Block 7 := Tree.upper lynx1LLLLLLHHHLHHHBox 1 0x10e5
def lynx1LLLLLLHHHLHHHHTree : Tree 7 :=
  (.leaf 0x5a3700000000000000000000000000000010878186a000000)
theorem lynx1LLLLLLHHHLHHHHRun : lynx1LLLLLLHHHLHHHHTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLLLLHHHLHHHTree : Tree 7 :=
  .fork 1 0x10e5 lynx1LLLLLLHHHLHHHLTree lynx1LLLLLLHHHLHHHHTree
theorem lynx1LLLLLLHHHLHHHRun : lynx1LLLLLLHHHLHHHTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLHHHLRun,lynx1LLLLLLHHHLHHHHRun⟩
def lynx1LLLLLLHHHLHHTree : Tree 7 :=
  .fork 3 0x124f8 lynx1LLLLLLHHHLHHLTree lynx1LLLLLLHHHLHHHTree
theorem lynx1LLLLLLHHHLHHRun : lynx1LLLLLLHHHLHHTree.run (check lynx1Rule) lynx1LLLLLLHHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLHHLRun,lynx1LLLLLLHHHLHHHRun⟩
def lynx1LLLLLLHHHLHTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLLLLLHHHLHLTree lynx1LLLLLLHHHLHHTree
theorem lynx1LLLLLLHHHLHRun : lynx1LLLLLLHHHLHTree.run (check lynx1Rule) lynx1LLLLLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLHLRun,lynx1LLLLLLHHHLHHRun⟩
def lynx1LLLLLLHHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx1LLLLLLHHHLLTree lynx1LLLLLLHHHLHTree
theorem lynx1LLLLLLHHHLRun : lynx1LLLLLLHHHLTree.run (check lynx1Rule) lynx1LLLLLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLLRun,lynx1LLLLLLHHHLHRun⟩

def lynx1LLLLLLHHHHBox : Block 7 := Tree.upper lynx1LLLLLLHHHBox 1 0x21ca
def lynx1LLLLLLHHHHTree : Tree 7 :=
  (.leaf 0x34e80000000000000000000000000000001171f186a000000)
theorem lynx1LLLLLLHHHHRun : lynx1LLLLLLHHHHTree.run (check lynx1Rule) lynx1LLLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLLLLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLLLLLHHHLTree lynx1LLLLLLHHHHTree
theorem lynx1LLLLLLHHHRun : lynx1LLLLLLHHHTree.run (check lynx1Rule) lynx1LLLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHHLRun,lynx1LLLLLLHHHHRun⟩
def lynx1LLLLLLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLLLLHHLTree lynx1LLLLLLHHHTree
theorem lynx1LLLLLLHHRun : lynx1LLLLLLHHTree.run (check lynx1Rule) lynx1LLLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHHLRun,lynx1LLLLLLHHHRun⟩
def lynx1LLLLLLHTree : Tree 7 :=
  .fork 6 0x830e lynx1LLLLLLHLTree lynx1LLLLLLHHTree
theorem lynx1LLLLLLHRun : lynx1LLLLLLHTree.run (check lynx1Rule) lynx1LLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLHLRun,lynx1LLLLLLHHRun⟩
def lynx1LLLLLLTree : Tree 7 :=
  .fork 2 0x61a lynx1LLLLLLLTree lynx1LLLLLLHTree
theorem lynx1LLLLLLRun : lynx1LLLLLLTree.run (check lynx1Rule) lynx1LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLLRun,lynx1LLLLLLHRun⟩

def lynx1LLLLLHBox : Block 7 := Tree.upper lynx1LLLLLBox 2 0xc35

def lynx1LLLLLHLBox : Block 7 := Tree.lower lynx1LLLLLHBox 6 0x830e
def lynx1LLLLLHLTree : Tree 7 :=
  (Bits.readTree 3 0x89b00c35000000046fd861a8012a28000f4008728a3a501adb00b6b01cba0000000000000000000003a4e000000000026d180c35006bc6001b000c350b1d280cdd3059bc0003d0021ca201aa00c3504)
theorem lynx1LLLLLHLRun : lynx1LLLLLHLTree.run (check lynx1Rule) lynx1LLLLLHLBox = true :=
  by
    decide +kernel

def lynx1LLLLLHHBox : Block 7 := Tree.upper lynx1LLLLLHBox 6 0x830e

def lynx1LLLLLHHLBox : Block 7 := Tree.lower lynx1LLLLLHHBox 3 0xc350
def lynx1LLLLLHHLTree : Tree 7 :=
  (Bits.readTree 7 0xfdf000000000000000000000000000000101d007f3d031cc0b0c80000000000000000000000000000008c6205a9d027d2800628030d4200da80624abf34c000000000000000000000000000000203a0224d0098c010650000000000000000000000000000000474a038a68116d00031c0249f1637c8000000000000000000000000000000861e0c35002fa8800638009fdb734c000000000000000000000000000000203a0224d0098c00018c0021ca5ef0000000000000000000000000000000108720803e04870000c50061a8481b28571981c578421401fd8c120d4000f40186a100298031255c1584008728ac1600000000000000000000000000000026d180bc12054541c920000000000000000000000000000001368c081de0305d000c50021ca201b60061a85)
theorem lynx1LLLLLHHLRun : lynx1LLLLLHHLTree.run (check lynx1Rule) lynx1LLLLLHHLBox = true :=
  by
    decide +kernel

def lynx1LLLLLHHHBox : Block 7 := Tree.upper lynx1LLLLLHHBox 3 0xc350

def lynx1LLLLLHHHLBox : Block 7 := Tree.lower lynx1LLLLLHHHBox 1 0x21ca

def lynx1LLLLLHHHLLBox : Block 7 := Tree.lower lynx1LLLLLHHHLBox 4 0x61a8
def lynx1LLLLLHHHLLTree : Tree 7 :=
  (Bits.readTree 3 0x353f80000000000000000000006938000008e94018e3811e9070180000000000000000000000e9e000001368c0eb0c036c5000c70010e52a1fe00000000000000000000000000000023a501cc9e06d040018e0249f091d280790a02b060003d00c4957)
theorem lynx1LLLLLHHHLLRun : lynx1LLLLLHHHLLTree.run (check lynx1Rule) lynx1LLLLLHHHLLBox = true :=
  by
    decide +kernel

def lynx1LLLLLHHHLHBox : Block 7 := Tree.upper lynx1LLLLLHHHLBox 4 0x61a8

def lynx1LLLLLHHHLHLBox : Block 7 := Tree.lower lynx1LLLLLHHHLHBox 6 0xc495
def lynx1LLLLLHHHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x80e8009c4003b604155861a800fd7c000f4004394a03a02d7f40932a101d00f1f90432e0003d0010e5200a60124f84)
theorem lynx1LLLLLHHHLHLRun : lynx1LLLLLHHHLHLTree.run (check lynx1Rule) lynx1LLLLLHHHLHLBox = true :=
  by
    decide +kernel

def lynx1LLLLLHHHLHHBox : Block 7 := Tree.upper lynx1LLLLLHHHLHBox 6 0xc495
def lynx1LLLLLHHHLHHTree : Tree 7 :=
  (Bits.readTree 7 0x6193000000000000000000000000000000101d00138800da00836e10000000000000000000000e1800000080e80c3500266805e740000000000000000000002c1401e82101d0186a004cd9000c7000872201ba0155cc4f1e007a6203a030d4007ad2000be01cab0fc2bc00000000000000000000036e000000429c05bd9c0f5703c780000082b008379819c18002f8072ac380a900493e2cac800000000000000000000000000000010e9f186a004645000c70013fb604e80010e52e980000000000000000000000000000000407402c93c0cbe836e4000000000000000000000000000000080e80c3500267b05e740000000000000000000000000021a0101d0186a004d24000c70008722af24000000000000000000000000000000203a030d40099cc105a80000000000000000000000000000004074061a8061a800031c0021c8806e803d091203a030d4008dae12ca080e80c350026920002700043916b7e000000000000000000000000000000203a0261600894e0018c01e8488035201cab0f0a84000000000000000000000000000000474a0384180daa40031c0249f16eaf000000000000000000000000000000101d01031503c82000c60013fb6075a0010e52084c0124f84)
theorem lynx1LLLLLHHHLHHRun : lynx1LLLLLHHHLHHTree.run (check lynx1Rule) lynx1LLLLLHHHLHHBox = true :=
  by
    decide +kernel
def lynx1LLLLLHHHLHTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLLLLHHHLHLTree lynx1LLLLLHHHLHHTree
theorem lynx1LLLLLHHHLHRun : lynx1LLLLLHHHLHTree.run (check lynx1Rule) lynx1LLLLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLHHHLHLRun,lynx1LLLLLHHHLHHRun⟩
def lynx1LLLLLHHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx1LLLLLHHHLLTree lynx1LLLLLHHHLHTree
theorem lynx1LLLLLHHHLRun : lynx1LLLLLHHHLTree.run (check lynx1Rule) lynx1LLLLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLHHHLLRun,lynx1LLLLLHHHLHRun⟩

def lynx1LLLLLHHHHBox : Block 7 := Tree.upper lynx1LLLLLHHHBox 1 0x21ca
def lynx1LLLLLHHHHTree : Tree 7 :=
  (.leaf 0x3fc0000000000000000000000000000000117bb186a000000)
theorem lynx1LLLLLHHHHRun : lynx1LLLLLHHHHTree.run (check lynx1Rule) lynx1LLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLLLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLLLLHHHLTree lynx1LLLLLHHHHTree
theorem lynx1LLLLLHHHRun : lynx1LLLLLHHHTree.run (check lynx1Rule) lynx1LLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLHHHLRun,lynx1LLLLLHHHHRun⟩
def lynx1LLLLLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLLLHHLTree lynx1LLLLLHHHTree
theorem lynx1LLLLLHHRun : lynx1LLLLLHHTree.run (check lynx1Rule) lynx1LLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLHHLRun,lynx1LLLLLHHHRun⟩
def lynx1LLLLLHTree : Tree 7 :=
  .fork 6 0x830e lynx1LLLLLHLTree lynx1LLLLLHHTree
theorem lynx1LLLLLHRun : lynx1LLLLLHTree.run (check lynx1Rule) lynx1LLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLHLRun,lynx1LLLLLHHRun⟩
def lynx1LLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx1LLLLLLTree lynx1LLLLLHTree
theorem lynx1LLLLLRun : lynx1LLLLLTree.run (check lynx1Rule) lynx1LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLLRun,lynx1LLLLLHRun⟩

def lynx1LLLLHBox : Block 7 := Tree.upper lynx1LLLLBox 4 0xc350

def lynx1LLLLHLBox : Block 7 := Tree.lower lynx1LLLLHBox 2 0xc35

def lynx1LLLLHLLBox : Block 7 := Tree.lower lynx1LLLLHLBox 2 0x61a
def lynx1LLLLHLLTree : Tree 7 :=
  (Bits.readTree 7 0x556a000000000000000000000000030d40203a030d40000001dae000000000096d800000001b4b186a0101d0186a0004e6000c50021ca281b800000000000c35008e940c35001b03042b8100000000000c350080e80c35000698000480010e5100a48061a824b0d200000000000c35008e940c35000402854da90000000000186a011d28186a0036060872e188c00000000000c3500704e0c35000cc3853b7580000000000c35008e940c3500081a04e71207296000000c35008e940c3500055d845b3884acb800000c35008e940c350013fc8712c31180a1c500000186a011d28186a0010340009b0010e5201570061a840213004187702cf0124f8503980021ca2045300c3504050f00830e7)
theorem lynx1LLLLHLLRun : lynx1LLLLHLLTree.run (check lynx1Rule) lynx1LLLLHLLBox = true :=
  by
    decide +kernel

def lynx1LLLLHLHBox : Block 7 := Tree.upper lynx1LLLLHLBox 2 0x61a

def lynx1LLLLHLHLBox : Block 7 := Tree.lower lynx1LLLLHLHBox 6 0x830e
def lynx1LLLLHLHLTree : Tree 7 :=
  (Bits.readTree 6 0x186a0101d0186a0000000e3440000061a803827061a801cf1430d40203a030d40000001869f101d0186a002d97000510010e52c350080e80c35000000061a804074061a8009bb000144004394803380493e130c350080e80c3500180c80028800872961a804074061a800000030d40203a030d400540a000a20021ca4019c0249f0802fa00830ee06e20249f0a0826004394586a011d28186a006a7408aaf005e300000186a00e09c186a008b470c350080e80c35001880061a80474a061a8019678001440186a130d4023a5030d4006be0186a011d28186a0073d5000510061a8400ce004187701c80124f8502800021ca202fd00c3504)
theorem lynx1LLLLHLHLRun : lynx1LLLLHLHLTree.run (check lynx1Rule) lynx1LLLLHLHLBox = true :=
  by
    decide +kernel

def lynx1LLLLHLHHBox : Block 7 := Tree.upper lynx1LLLLHLHBox 6 0x830e

def lynx1LLLLHLHHLBox : Block 7 := Tree.lower lynx1LLLLHLHHBox 3 0xc350
def lynx1LLLLHLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x186a0101d0186a0049cf0c3500704e0c35003613075000000000000000000000000000c350080e80b1bc0128e875000000000000000000000000000c350080e80bb800131c8006200087296d680000000000000000000000000c350080e80c35001f5806d680000000000000000000000000c350080e80c35001f5800062000872900da0030d4261a804074061a800e2d030d40203a030d4007168000a20021ca5869f101d0186a0058b2000510061a84014b00c4957050b0124f8505880021ca2)
theorem lynx1LLLLHLHHLRun : lynx1LLLLHLHHLTree.run (check lynx1Rule) lynx1LLLLHLHHLBox = true :=
  by
    decide +kernel

def lynx1LLLLHLHHHBox : Block 7 := Tree.upper lynx1LLLLHLHHBox 3 0xc350

def lynx1LLLLHLHHHLBox : Block 7 := Tree.lower lynx1LLLLHLHHHBox 1 0x21ca

def lynx1LLLLHLHHHLLBox : Block 7 := Tree.lower lynx1LLLLHLHHHLBox 4 0x124f8

def lynx1LLLLHLHHHLLLBox : Block 7 := Tree.lower lynx1LLLLHLHHHLLBox 6 0xc495
def lynx1LLLLHLHHHLLLTree : Tree 7 :=
  (Bits.readTree 2 0xc350080e80c35000000061a804074061a800ad0800144004394b0d40203a030d4000000186a0101d0186a002437000510010e5200ce0124f84)
theorem lynx1LLLLHLHHHLLLRun : lynx1LLLLHLHHHLLLTree.run (check lynx1Rule) lynx1LLLLHLHHHLLLBox = true :=
  by
    decide +kernel

def lynx1LLLLHLHHHLLHBox : Block 7 := Tree.upper lynx1LLLLHLHHHLLBox 6 0xc495

def lynx1LLLLHLHHHLLHLBox : Block 7 := Tree.lower lynx1LLLLHLHHHLLHBox 3 0x124f8
def lynx1LLLLHLHHHLLHLTree : Tree 7 :=
  (Bits.readTree 11 0x6a20000000000000000000000000030d40203a030d4000000134b80000000000000000000000000c3500704e0c350019d504e3f0000000000000000000000000186a0101d0186a002207095a2000000000000000000000000030d40203a030d4004a54170d400000000001a410000000000061a804074061a8009ad82aae00000000006188c00000000000c350080e80c3500135b0006380021c957750000000000000000000000000186a0101d0186a0027e2080000e000872401f402191c91e9c000000000000000000000000061a804074061a8008cb40031c03d6e9c0f4c036ee9617b00000000000000000000000000c350080e80c3500119500063800abdb02dc8004391441d0000000000000000000000000186a0101d0186a0025cf0883a000000000000000000000000030d40203a030d4004b9e0018e0010e44037401e848986a0101d0186a0025060c350080e80c3500128300028800439161a804074061a8008e580014403d0910052c039561c282403d0916bbf0000000000000000000000000186a0101d0186a0028e4000c60013fb60bed0010e52)
theorem lynx1LLLLHLHHHLLHLRun : lynx1LLLLHLHHHLLHLTree.run (check lynx1Rule) lynx1LLLLHLHHHLLHLBox = true :=
  by
    decide +kernel

def lynx1LLLLHLHHHLLHHBox : Block 7 := Tree.upper lynx1LLLLHLHHHLLHBox 3 0x124f8
def lynx1LLLLHLHHHLLHHTree : Tree 7 :=
  (Bits.readTree 11 0xb0e0000000000000000000000000030d40203a030d400000019c20000000000000000000000da58c3500704e0c35001a3784177b8000000000000000000000000061a804074061a800000025688000000000000000000000da58c350080e80c3500129504170d400000000001a41000000095c861a804074061a8009ad82aae00000000006188c00000023060c350080e80c3500135b0006380021c900dd009eb1261a7c4074061a80081240014403d6e9c09a4036ee96ac780000000000000000000002a08c350080e80c3500119d80063800abdb0227800439102a100aae624186a0101d0186a0000000c350080e80c35000fee000288004391006700aae6200800072ac38350007a122c7d80000000000000000000000c3830d401c13830d4006856104c580000000000000000000000000186a0101d0186a00000009984000000000000000000000000030d40203a030d40046200018e0010e44037402ab98986a0101d0186a002ab40005100e5587026900f4245035b0013fb60b190010e52)
theorem lynx1LLLLHLHHHLLHHRun : lynx1LLLLHLHHHLLHHTree.run (check lynx1Rule) lynx1LLLLHLHHHLLHHBox = true :=
  by
    decide +kernel
def lynx1LLLLHLHHHLLHTree : Tree 7 :=
  .fork 3 0x124f8 lynx1LLLLHLHHHLLHLTree lynx1LLLLHLHHHLLHHTree
theorem lynx1LLLLHLHHHLLHRun : lynx1LLLLHLHHHLLHTree.run (check lynx1Rule) lynx1LLLLHLHHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLHHHLLHLRun,lynx1LLLLHLHHHLLHHRun⟩
def lynx1LLLLHLHHHLLTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLLLHLHHHLLLTree lynx1LLLLHLHHHLLHTree
theorem lynx1LLLLHLHHHLLRun : lynx1LLLLHLHHHLLTree.run (check lynx1Rule) lynx1LLLLHLHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLHHHLLLRun,lynx1LLLLHLHHHLLHRun⟩

def lynx1LLLLHLHHHLHBox : Block 7 := Tree.upper lynx1LLLLHLHHHLBox 4 0x124f8
def lynx1LLLLHLHHHLHTree : Tree 7 :=
  (Bits.readTree 3 0x29310000000000000000000000000186a00e09c186a000000085780000000000000000000006d2c61a803827061a800fc4400318004394a482000000000000000000000000030d401c13830d400c3ce0018a0249f0986a00e09c186a0063de0005100c4957)
theorem lynx1LLLLHLHHHLHRun : lynx1LLLLHLHHHLHTree.run (check lynx1Rule) lynx1LLLLHLHHHLHBox = true :=
  by
    decide +kernel
def lynx1LLLLHLHHHLTree : Tree 7 :=
  .fork 4 0x124f8 lynx1LLLLHLHHHLLTree lynx1LLLLHLHHHLHTree
theorem lynx1LLLLHLHHHLRun : lynx1LLLLHLHHHLTree.run (check lynx1Rule) lynx1LLLLHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLHHHLLRun,lynx1LLLLHLHHHLHRun⟩

def lynx1LLLLHLHHHHBox : Block 7 := Tree.upper lynx1LLLLHLHHHBox 1 0x21ca
def lynx1LLLLHLHHHHTree : Tree 7 :=
  (.leaf 0x2f350000000000000000000000000186a0101d0186a000000)
theorem lynx1LLLLHLHHHHRun : lynx1LLLLHLHHHHTree.run (check lynx1Rule) lynx1LLLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLLHLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLLLHLHHHLTree lynx1LLLLHLHHHHTree
theorem lynx1LLLLHLHHHRun : lynx1LLLLHLHHHTree.run (check lynx1Rule) lynx1LLLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLHHHLRun,lynx1LLLLHLHHHHRun⟩
def lynx1LLLLHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLLHLHHLTree lynx1LLLLHLHHHTree
theorem lynx1LLLLHLHHRun : lynx1LLLLHLHHTree.run (check lynx1Rule) lynx1LLLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLHHLRun,lynx1LLLLHLHHHRun⟩
def lynx1LLLLHLHTree : Tree 7 :=
  .fork 6 0x830e lynx1LLLLHLHLTree lynx1LLLLHLHHTree
theorem lynx1LLLLHLHRun : lynx1LLLLHLHTree.run (check lynx1Rule) lynx1LLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLHLRun,lynx1LLLLHLHHRun⟩
def lynx1LLLLHLTree : Tree 7 :=
  .fork 2 0x61a lynx1LLLLHLLTree lynx1LLLLHLHTree
theorem lynx1LLLLHLRun : lynx1LLLLHLTree.run (check lynx1Rule) lynx1LLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLLRun,lynx1LLLLHLHRun⟩

def lynx1LLLLHHBox : Block 7 := Tree.upper lynx1LLLLHBox 2 0xc35

def lynx1LLLLHHLBox : Block 7 := Tree.lower lynx1LLLLHHBox 6 0x830e
def lynx1LLLLHHLTree : Tree 7 :=
  (Bits.readTree 2 0xc350080e80c35000000061a804074061a8012ee000144008728b0d40203a02e2dc0f150186a0101d0186a008490000510021ca200ce00c3504)
theorem lynx1LLLLHHLRun : lynx1LLLLHHLTree.run (check lynx1Rule) lynx1LLLLHHLBox = true :=
  by
    decide +kernel

def lynx1LLLLHHHBox : Block 7 := Tree.upper lynx1LLLLHHBox 6 0x830e

def lynx1LLLLHHHLBox : Block 7 := Tree.lower lynx1LLLLHHHBox 3 0xc350
def lynx1LLLLHHHLTree : Tree 7 :=
  (Bits.readTree 5 0x55a000000000000000000000000030d40203a030d400bd42186a00e09c186a0085350e5cc000000000000000000000000061a7c4074061a8015ff4397300000000000000000000000001869f101d0186a0057fd000c60010e528f26000000000000000000000000030d40203a030d400f8401f40000000000000000000000000000004074061a8061a80002fc004394806c80186a130d40203a02a50409f161869f101d0186a0057fd000510010e52e020000000000000000000000000186a0101d0186a007c20000c40061a8401be00c495705800124f8505fd0021ca2)
theorem lynx1LLLLHHHLRun : lynx1LLLLHHHLTree.run (check lynx1Rule) lynx1LLLLHHHLBox = true :=
  by
    decide +kernel

def lynx1LLLLHHHHBox : Block 7 := Tree.upper lynx1LLLLHHHBox 3 0xc350

def lynx1LLLLHHHHLBox : Block 7 := Tree.lower lynx1LLLLHHHHBox 1 0x21ca

def lynx1LLLLHHHHLLBox : Block 7 := Tree.lower lynx1LLLLHHHHLBox 4 0x124f8

def lynx1LLLLHHHHLLLBox : Block 7 := Tree.lower lynx1LLLLHHHHLLBox 6 0xc495
def lynx1LLLLHHHHLLLTree : Tree 7 :=
  (Bits.readTree 2 0xc350080e80c35000000061a804074061a800fde000144004394b0d40203a030d400a782186a0101d0186a0053c1000510010e5200ce0124f84)
theorem lynx1LLLLHHHHLLLRun : lynx1LLLLHHHHLLLTree.run (check lynx1Rule) lynx1LLLLHHHHLLLBox = true :=
  by
    decide +kernel

def lynx1LLLLHHHHLLHBox : Block 7 := Tree.upper lynx1LLLLHHHHLLBox 6 0xc495
def lynx1LLLLHHHHLLHTree : Tree 7 :=
  (Bits.readTree 7 0xc2da000000000000000000000000030d40203a030d40000001afd8000000000000000000000da58c3500704e0c3500260f84179cc000000000000000000000b05061a804074061a80133642f39800000000000000000000160a0c350080e80c3500266c80063800439100dd00aae6278f186a0101d0186a003d690005f00e5587027700f424583c4000000000000000000000000030d40203a030d40088040018e0027f6c08b80021ca5d0080000000000000000000000000c350080e80c3500238d05568000000000000000000000000030d401c13830d4009688179d0000000000000000000000000061a804074061a80134902f3a00000000000000000000000000c350080e80c35002692000638004391538c0000000000000000000000000186a0101d0186a004f450fdd4000000000000000000000000061a804074045d94453f0003180021c8806e403d09123c8000000000000000000000000030d3e203a030d400953e186a0101d0186a004d24000510008722d628000000000000000000000000061a7c4074061a8013aa00031803d091008d0039561c17fc03d0916e3c0000000000000000000000000186a0101d0186a004d74000c60013fb607e30010e5208d50124f84)
theorem lynx1LLLLHHHHLLHRun : lynx1LLLLHHHHLLHTree.run (check lynx1Rule) lynx1LLLLHHHHLLHBox = true :=
  by
    decide +kernel
def lynx1LLLLHHHHLLTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLLLHHHHLLLTree lynx1LLLLHHHHLLHTree
theorem lynx1LLLLHHHHLLRun : lynx1LLLLHHHHLLTree.run (check lynx1Rule) lynx1LLLLHHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHHHHLLLRun,lynx1LLLLHHHHLLHRun⟩

def lynx1LLLLHHHHLHBox : Block 7 := Tree.upper lynx1LLLLHHHHLBox 4 0x124f8
def lynx1LLLLHHHHLHTree : Tree 7 :=
  (.leaf 0xeac0000000000000000000000000186a00e09c186a007ed9)
theorem lynx1LLLLHHHHLHRun : lynx1LLLLHHHHLHTree.run (check lynx1Rule) lynx1LLLLHHHHLHBox = true :=
  by
    decide +kernel
def lynx1LLLLHHHHLTree : Tree 7 :=
  .fork 4 0x124f8 lynx1LLLLHHHHLLTree lynx1LLLLHHHHLHTree
theorem lynx1LLLLHHHHLRun : lynx1LLLLHHHHLTree.run (check lynx1Rule) lynx1LLLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHHHHLLRun,lynx1LLLLHHHHLHRun⟩

def lynx1LLLLHHHHHBox : Block 7 := Tree.upper lynx1LLLLHHHHBox 1 0x21ca
def lynx1LLLLHHHHHTree : Tree 7 :=
  (.leaf 0x38330000000000000000000000000186a0101d0186a000000)
theorem lynx1LLLLHHHHHRun : lynx1LLLLHHHHHTree.run (check lynx1Rule) lynx1LLLLHHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLLHHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLLLHHHHLTree lynx1LLLLHHHHHTree
theorem lynx1LLLLHHHHRun : lynx1LLLLHHHHTree.run (check lynx1Rule) lynx1LLLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHHHHLRun,lynx1LLLLHHHHHRun⟩
def lynx1LLLLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLLHHHLTree lynx1LLLLHHHHTree
theorem lynx1LLLLHHHRun : lynx1LLLLHHHTree.run (check lynx1Rule) lynx1LLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHHHLRun,lynx1LLLLHHHHRun⟩
def lynx1LLLLHHTree : Tree 7 :=
  .fork 6 0x830e lynx1LLLLHHLTree lynx1LLLLHHHTree
theorem lynx1LLLLHHRun : lynx1LLLLHHTree.run (check lynx1Rule) lynx1LLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHHLRun,lynx1LLLLHHHRun⟩
def lynx1LLLLHTree : Tree 7 :=
  .fork 2 0xc35 lynx1LLLLHLTree lynx1LLLLHHTree
theorem lynx1LLLLHRun : lynx1LLLLHTree.run (check lynx1Rule) lynx1LLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLHLRun,lynx1LLLLHHRun⟩
def lynx1LLLLTree : Tree 7 :=
  .fork 4 0xc350 lynx1LLLLLTree lynx1LLLLHTree
theorem lynx1LLLLRun : lynx1LLLLTree.run (check lynx1Rule) lynx1LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLLRun,lynx1LLLLHRun⟩

def lynx1LLLHBox : Block 7 := Tree.upper lynx1LLLBox 2 0x186a

def lynx1LLLHLBox : Block 7 := Tree.lower lynx1LLLHBox 4 0xc350

def lynx1LLLHLLBox : Block 7 := Tree.lower lynx1LLLHLBox 6 0x830e

def lynx1LLLHLLLBox : Block 7 := Tree.lower lynx1LLLHLLBox 2 0x249f
def lynx1LLLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x203a01bab00b82e1045504c5d04bd808a8183130831308001e8030d42799400000000000000000000cdcde000000000021984189b6189b6001b400830ee03580186a091d28035b7034160f6d00000000000000000000000000000008e94022a9821f604c8c058fe00000000000000000000000000000023a500c0c40c0c4001b400c3509ddc4000000000000000000012fa2400000000004da3025ff425ff40036c01061dc0b48030d4100cec0186a1603a0122da0bcbc101d00ad3307cb70003d00c350400a60021ca2)
theorem lynx1LLLHLLLRun : lynx1LLLHLLLTree.run (check lynx1Rule) lynx1LLLHLLLBox = true :=
  by
    decide +kernel

def lynx1LLLHLLHBox : Block 7 := Tree.upper lynx1LLLHLLBox 2 0x249f
def lynx1LLLHLLHTree : Tree 7 :=
  (Bits.readTree 5 0xb281e0000000000203a013ad413a96179a000000000000000000000000000000213e20ed000ed001b5e0401a000000000000000000000000000000216681388013880001b000c350903ac00000000000000000000d71be000000000022a08249b6249b6001b800830ee05a00186a09fe3a80000000000474a025a2825a28267702f8600000000000000000000000000000011d2806f1206f120f21c084f800000000000000000000000000000023a50151d0151d0001b600c3509f94600000000000000000000ec0e0000000000023b402134021340001b800830ee05d20186a08072000c350b5bf60000000000101d00c9490b7e6000790021ca2)
theorem lynx1LLLHLLHRun : lynx1LLLHLLHTree.run (check lynx1Rule) lynx1LLLHLLHBox = true :=
  by
    decide +kernel
def lynx1LLLHLLTree : Tree 7 :=
  .fork 2 0x249f lynx1LLLHLLLTree lynx1LLLHLLHTree
theorem lynx1LLLHLLRun : lynx1LLLHLLTree.run (check lynx1Rule) lynx1LLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLLLRun,lynx1LLLHLLHRun⟩

def lynx1LLLHLHBox : Block 7 := Tree.upper lynx1LLLHLBox 6 0x830e

def lynx1LLLHLHLBox : Block 7 := Tree.lower lynx1LLLHLHBox 4 0x61a8
def lynx1LLLHLHLTree : Tree 7 :=
  (Bits.readTree 5 0x227500000000000000000000000000000008e9402c9f82c9f8006380624abc7a60000000000000000000000000000001097206b0106a1f000c70021ca2d28c00000000000000000000000000000023a500de240de241ad9800000000000000000000000000000023a50151d0151d00019000c3508037601892af1918000000000000000000000000000000474a03a9803a9800031c00872880b68030d41259d00000000000000000000000000000008e9401be201b5184ae000000000000000000000000000000011d280818004e87000c70021ca2c5740000000000000000000000000000004c92011b50115e4345c80000000000000000000000000000008e940303103031000638030d4200dc80624abca5900000000000000000000000000000011d2805f3505f35000c70021ca202d800c350404be00249f3)
theorem lynx1LLLHLHLRun : lynx1LLLHLHLTree.run (check lynx1Rule) lynx1LLLHLHLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHBox : Block 7 := Tree.upper lynx1LLLHLHBox 4 0x61a8

def lynx1LLLHLHHLBox : Block 7 := Tree.lower lynx1LLLHLHHBox 6 0xc495

def lynx1LLLHLHHLLBox : Block 7 := Tree.lower lynx1LLLHLHHLBox 5 0x13fb

def lynx1LLLHLHHLLLBox : Block 7 := Tree.lower lynx1LLLHLHHLLBox 1 0x21ca
def lynx1LLLHLHHLLLTree : Tree 7 :=
  (Bits.readTree 2 0x3b234000004074061a801cbb43048000000000000000000000000000000203a0186a00df860018a0249f0901d0099ef07dee0003d00c3504)
theorem lynx1LLLHLHHLLLRun : lynx1LLLHLHHLLLTree.run (check lynx1Rule) lynx1LLLHLHHLLLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHLLHBox : Block 7 := Tree.upper lynx1LLLHLHHLLBox 1 0x21ca

def lynx1LLLHLHHLLHLBox : Block 7 := Tree.lower lynx1LLLHLHHLLHBox 4 0x927c

def lynx1LLLHLHHLLHLLBox : Block 7 := Tree.lower lynx1LLLHLHHLLHLBox 1 0x32af
def lynx1LLLHLHHLLHLLTree : Tree 7 :=
  (Bits.readTree 4 0x374e000000000000000000000000000000101d007530057de0983000000000000000000000000000000040740210f817b2c241000000000000000000000000000000008982839c58399f8006380493e24b7900000000000000000000000000000008dd004e2004e20000640030d4201568061a82407401d4c0150742ef0000000000000000000000000000000203a00be240bd0e1650000000000000000000000000000000110570947109471000c50061a8401b600c3504021f00a3d17)
theorem lynx1LLLHLHHLLHLLRun : lynx1LLLHLHHLLHLLTree.run (check lynx1Rule) lynx1LLLHLHHLLHLLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHLLHLHBox : Block 7 := Tree.upper lynx1LLLHLHHLLHLBox 1 0x32af
def lynx1LLLHLHHLLHLHTree : Tree 7 :=
  (Bits.readTree 5 0xc283f01894800000000000000000000000000000080e803a9803a9805f308234f00000000000000000000000000000008a05061a8061a80006e0030d4200f18061a826166604fa300000000000000000000000000000011d280548d053a1000d900c3504010b00249f3c3332000000000000000000000000000000203a00e8e60e8e61a220000000000000000000000000000001140a0c3500c350000c50061a8401b600c3504c2d2000000000000000000000000000000021284097d6096921c1a000000000000000000000000000000116cc06f3506f35000c50061a8401b600c350401e800249f303fc003b212077400a3d17)
theorem lynx1LLLHLHHLLHLHRun : lynx1LLLHLHHLLHLHTree.run (check lynx1Rule) lynx1LLLHLHHLLHLHBox = true :=
  by
    decide +kernel
def lynx1LLLHLHHLLHLTree : Tree 7 :=
  .fork 1 0x32af lynx1LLLHLHHLLHLLTree lynx1LLLHLHHLLHLHTree
theorem lynx1LLLHLHHLLHLRun : lynx1LLLHLHHLLHLTree.run (check lynx1Rule) lynx1LLLHLHHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLLHLLRun,lynx1LLLHLHHLLHLHRun⟩

def lynx1LLLHLHHLLHHBox : Block 7 := Tree.upper lynx1LLLHLHHLLHBox 4 0x927c
def lynx1LLLHLHHLLHHTree : Tree 7 :=
  (Bits.readTree 4 0x2695800000000000000000000711700000080e8022f50224305f78000000000000000000000000000000203a02685c111300018c0249f094a4080b400000000000000000000000000000040740294dc1dda40035c028f45f2b6000000000000000000000000000000203a01ae140fc860018a00655e56001f90000000000000000000000000000000101d008ec108256000d50061a8402f500c3504)
theorem lynx1LLLHLHHLLHHRun : lynx1LLLHLHHLLHHTree.run (check lynx1Rule) lynx1LLLHLHHLLHHBox = true :=
  by
    decide +kernel
def lynx1LLLHLHHLLHTree : Tree 7 :=
  .fork 4 0x927c lynx1LLLHLHHLLHLTree lynx1LLLHLHHLLHHTree
theorem lynx1LLLHLHHLLHRun : lynx1LLLHLHHLLHTree.run (check lynx1Rule) lynx1LLLHLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLLHLRun,lynx1LLLHLHHLLHHRun⟩
def lynx1LLLHLHHLLTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLLHLHHLLLTree lynx1LLLHLHHLLHTree
theorem lynx1LLLHLHHLLRun : lynx1LLLHLHHLLTree.run (check lynx1Rule) lynx1LLLHLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLLLRun,lynx1LLLHLHHLLHRun⟩

def lynx1LLLHLHHLHBox : Block 7 := Tree.upper lynx1LLLHLHHLBox 5 0x13fb

def lynx1LLLHLHHLHLBox : Block 7 := Tree.lower lynx1LLLHLHHLHBox 4 0x927c

def lynx1LLLHLHHLHLLBox : Block 7 := Tree.lower lynx1LLLHLHHLHLBox 6 0xa3d1
def lynx1LLLHLHHLHLLTree : Tree 7 :=
  (Bits.readTree 4 0x474000000000000000000000000000000203a00b05a0ae2e108bc000000000000000000000000000000407401cab81c904281080000000000000000000000000000004572c2bf202bf20003200186a1006ec030d41203a009c4007ae617150000000000000000000000000000001167805b0504db10be3000000000000000000000000000000044adc175c0175c0003180186a1006dc030d410088000927ce03a0111700d324101d006ec606df70003d00c350400a60021ca2)
theorem lynx1LLLHLHHLHLLRun : lynx1LLLHLHHLHLLTree.run (check lynx1Rule) lynx1LLLHLHHLHLLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHLHLHBox : Block 7 := Tree.upper lynx1LLLHLHHLHLBox 6 0xa3d1
def lynx1LLLHLHHLHLHTree : Tree 7 :=
  (Bits.readTree 6 0x65c1000000000000000000001078900000101d00448a043240aaf2000000000000000000000000000000203a0111700adf41229c0000000000000000000000000000004074013880132682113800000000000000000000000000000080e803a9802d090006380151e100dd007a12201568019579016c80927c2593e40000042cec4d0c419af4273000000000000000000000000000000101d005b4605a48000c20124f8401530021ca2a8b2000000000000000000000000000000101d0082a6081fc0da0e80000000000000000000000000000008e940985809858000648030d427ff00000000000000000000000000000004630013880133280031400cabcb3e58000000000000000000000000000000474a02493c2493c003200186a10079400927cece8000000000000000000000000000000203a00d6a60d4e0113900000000000000000000000000000011d281482014820000c50061a8401b60021ca205b000c3504)
theorem lynx1LLLHLHHLHLHRun : lynx1LLLHLHHLHLHTree.run (check lynx1Rule) lynx1LLLHLHHLHLHBox = true :=
  by
    decide +kernel
def lynx1LLLHLHHLHLTree : Tree 7 :=
  .fork 6 0xa3d1 lynx1LLLHLHHLHLLTree lynx1LLLHLHHLHLHTree
theorem lynx1LLLHLHHLHLRun : lynx1LLLHLHHLHLTree.run (check lynx1Rule) lynx1LLLHLHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLHLLRun,lynx1LLLHLHHLHLHRun⟩

def lynx1LLLHLHHLHHBox : Block 7 := Tree.upper lynx1LLLHLHHLHBox 4 0x927c

def lynx1LLLHLHHLHHLBox : Block 7 := Tree.lower lynx1LLLHLHHLHHBox 3 0xc350
def lynx1LLLHLHHLHHLTree : Tree 7 :=
  (Bits.readTree 6 0x9f4e000000000000000000000000000000203a0112601124213e6800000000000000000000000000000080e805f02032a40006300124f980dc8019579712e000000000000000000000000000000203a01d246113960018c00655e401e40124f89cd5c000000000000000000000000000000203a01791e1782c0019000c35093f5000000000000000000000000000000101d009d6907b2e0f94000000000000000000000000000000115a41482014820000c40061a8401b50021ca28c9c00000000000000000000000000000040740230ec1ff7c2e03000000000000000000000000000000080e8054db054db000638030d427efc00000000000000000000000000000040740271001a0b02d62000000000000000000000000000000203a00bf1c0be320018a00c3508036c00493e701d00a854080250003d0021ca2040400a3d17)
theorem lynx1LLLHLHHLHHLRun : lynx1LLLHLHHLHHLTree.run (check lynx1Rule) lynx1LLLHLHHLHHLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHLHHHBox : Block 7 := Tree.upper lynx1LLLHLHHLHHBox 3 0xc350
def lynx1LLLHLHHLHHHTree : Tree 7 :=
  (Bits.readTree 4 0x2e488000000000000000000007909000000808b8232b0227a84a0e000000000000000000000000000000101d004d2b04cdf0f8040000000000000000000000000000003fbb85208021ab8203a01ffa60f39c0007a0147a2e025e00655e404440249f0920bd00000101d0186a00785c0d4dc0000000000000000000000000000004039c58de0230c430d0101d0186a00a0440004e0010e5201400124f8401d10021ca2)
theorem lynx1LLLHLHHLHHHRun : lynx1LLLHLHHLHHHTree.run (check lynx1Rule) lynx1LLLHLHHLHHHBox = true :=
  by
    decide +kernel
def lynx1LLLHLHHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLHLHHLHHLTree lynx1LLLHLHHLHHHTree
theorem lynx1LLLHLHHLHHRun : lynx1LLLHLHHLHHTree.run (check lynx1Rule) lynx1LLLHLHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLHHLRun,lynx1LLLHLHHLHHHRun⟩
def lynx1LLLHLHHLHTree : Tree 7 :=
  .fork 4 0x927c lynx1LLLHLHHLHLTree lynx1LLLHLHHLHHTree
theorem lynx1LLLHLHHLHRun : lynx1LLLHLHHLHTree.run (check lynx1Rule) lynx1LLLHLHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLHLRun,lynx1LLLHLHHLHHRun⟩
def lynx1LLLHLHHLTree : Tree 7 :=
  .fork 5 0x13fb lynx1LLLHLHHLLTree lynx1LLLHLHHLHTree
theorem lynx1LLLHLHHLRun : lynx1LLLHLHHLTree.run (check lynx1Rule) lynx1LLLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLLRun,lynx1LLLHLHHLHRun⟩

def lynx1LLLHLHHHBox : Block 7 := Tree.upper lynx1LLLHLHHBox 6 0xc495

def lynx1LLLHLHHHLBox : Block 7 := Tree.lower lynx1LLLHLHHHBox 3 0xc350
def lynx1LLLHLHHHLTree : Tree 7 :=
  (Bits.readTree 3 0x5176000000000000000000000000000000101d00a06007ec109f500000000000000000000000000000004074061a8061a8000318004394b32e500000000000000000000000000000011d2815c3115c31000ca0061a8402af0021ca2)
theorem lynx1LLLHLHHHLRun : lynx1LLLHLHHHLTree.run (check lynx1Rule) lynx1LLLHLHHHLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHHHBox : Block 7 := Tree.upper lynx1LLLHLHHHBox 3 0xc350

def lynx1LLLHLHHHHLBox : Block 7 := Tree.lower lynx1LLLHLHHHHBox 3 0x124f8
def lynx1LLLHLHHHHLTree : Tree 7 :=
  (Bits.readTree 7 0x2a20800000000000000000000000000000080e80b5198437384bb8000000000000000000000000000000101d0186a0089ee000c70019572c376000000000000000000000000000000203a030d40127e814ef00000000000000000000000000000004074040d7c22c940031c00655c806e803d09100e80039561f143000000000000000000000000001378880e80c35005022000638008729025f8010e5164ca000000000000000000000000000000101d014a2b076830ced200000000000000000000000000000021f58193920ea100018e01e8488037401cab0f8d3c0000000000000000000000000000004074030d4030d400031c00439480b6400872880c140249f178ce000000000000000000000000000000080e80acd3044be050e5000000000000000000000000002540101d0186a00a5b1000c70010e5201ba0021ca201e60013fb6)
theorem lynx1LLLHLHHHHLRun : lynx1LLLHLHHHHLTree.run (check lynx1Rule) lynx1LLLHLHHHHLBox = true :=
  by
    decide +kernel

def lynx1LLLHLHHHHHBox : Block 7 := Tree.upper lynx1LLLHLHHHHBox 3 0x124f8
def lynx1LLLHLHHHHHTree : Tree 7 :=
  (Bits.readTree 5 0x2ec0800000000000000000000678400000080e80c35004663000638072ac3e276000000000000000000000379001272101d0186a009754000c70010e52c22400000000000000000000237ce00000203a02ee000f2520018e01cab0f8d400000000000000000000023d5800000407402bf202bf200031c004394807980249f1783c8000000000000000000008dcc80000080e80c350043a6050c90000000000000000000001ef800bad101d0186a00961a000c70010e5201ba0013fb605de0021ca2)
theorem lynx1LLLHLHHHHHRun : lynx1LLLHLHHHHHTree.run (check lynx1Rule) lynx1LLLHLHHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLHLHHHHTree : Tree 7 :=
  .fork 3 0x124f8 lynx1LLLHLHHHHLTree lynx1LLLHLHHHHHTree
theorem lynx1LLLHLHHHHRun : lynx1LLLHLHHHHTree.run (check lynx1Rule) lynx1LLLHLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHHHLRun,lynx1LLLHLHHHHHRun⟩
def lynx1LLLHLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLHLHHHLTree lynx1LLLHLHHHHTree
theorem lynx1LLLHLHHHRun : lynx1LLLHLHHHTree.run (check lynx1Rule) lynx1LLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHHLRun,lynx1LLLHLHHHHRun⟩
def lynx1LLLHLHHTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLLHLHHLTree lynx1LLLHLHHHTree
theorem lynx1LLLHLHHRun : lynx1LLLHLHHTree.run (check lynx1Rule) lynx1LLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHHLRun,lynx1LLLHLHHHRun⟩
def lynx1LLLHLHTree : Tree 7 :=
  .fork 4 0x61a8 lynx1LLLHLHLTree lynx1LLLHLHHTree
theorem lynx1LLLHLHRun : lynx1LLLHLHTree.run (check lynx1Rule) lynx1LLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLHLRun,lynx1LLLHLHHRun⟩
def lynx1LLLHLTree : Tree 7 :=
  .fork 6 0x830e lynx1LLLHLLTree lynx1LLLHLHTree
theorem lynx1LLLHLRun : lynx1LLLHLTree.run (check lynx1Rule) lynx1LLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLLRun,lynx1LLLHLHRun⟩

def lynx1LLLHHBox : Block 7 := Tree.upper lynx1LLLHBox 4 0xc350

def lynx1LLLHHLBox : Block 7 := Tree.lower lynx1LLLHHBox 6 0x830e
def lynx1LLLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x61a803827061a8024b1830d401c13830d401258c000a20043945869f0b5a4186a00ed140c3500704e0c3500630e05cc20488a000000000000000000000000030d40203a030d401edfc001b400c350933abc0000030d40203a0293d4293d4000f800830ee03fe0249f0b86a0101d0186a00bef9000510021ca202f900c3504)
theorem lynx1LLLHHLRun : lynx1LLLHHLTree.run (check lynx1Rule) lynx1LLLHHLBox = true :=
  by
    decide +kernel

def lynx1LLLHHHBox : Block 7 := Tree.upper lynx1LLLHHBox 6 0x830e

def lynx1LLLHHHLBox : Block 7 := Tree.lower lynx1LLLHHHBox 3 0xc350
def lynx1LLLHHHLTree : Tree 7 :=
  (Bits.readTree 5 0x61a7c2d69061a802dd54274c0000000000000000000000000186a00e09c186a00a5f80d19e000000000000000000000000030d40203a030d401edfc0018e00c3508037201892ae03ca0249f0b86a00b5a4186a00b7a2095270000000000000000000000000186a010104186a00a7f30dc000000000000000000000000000c34d8704e0b86c0b5c580062800872942766000000000000000000000000000000203a030d4030d400019400c350986a00f4d5186a009ffd0005100c4957032c0124f8503a90021ca2)
theorem lynx1LLLHHHLRun : lynx1LLLHHHLTree.run (check lynx1Rule) lynx1LLLHHHLBox = true :=
  by
    decide +kernel

def lynx1LLLHHHHBox : Block 7 := Tree.upper lynx1LLLHHHBox 3 0xc350
def lynx1LLLHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x36dc000000000000000000000000061a802d69061a800000032b30000000000000000000000000186a00e09c186a0092c6000c600c495700f20124f85d44000000000000000000000124c30d4016b4830d4015210185dc000000000000000000000cbf061a803ee5061a8024eac313b0000000000000000000001bc80c350080e80c35004baa0006380087294f2c0000000000000000000000000186a00e09c186a00a1210b0ce000000000000000000000000030d401d02630d4012c380018e01cab0e01e601e848b0c50000000000000000000000000061a803827061a80246440031c004fedb14280000000000000000000000000c350080e80c3500502200063800872901e600927c26db0c3500704e0c35003cfb063aa000000000000000000000000030d401c13830d401258c186a0101d0186a00a044000510010e5201430124f8401cf00c495707ad0124f85089c0021ca2)
theorem lynx1LLLHHHHRun : lynx1LLLHHHHTree.run (check lynx1Rule) lynx1LLLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1LLLHHHLTree lynx1LLLHHHHTree
theorem lynx1LLLHHHRun : lynx1LLLHHHTree.run (check lynx1Rule) lynx1LLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHHHLRun,lynx1LLLHHHHRun⟩
def lynx1LLLHHTree : Tree 7 :=
  .fork 6 0x830e lynx1LLLHHLTree lynx1LLLHHHTree
theorem lynx1LLLHHRun : lynx1LLLHHTree.run (check lynx1Rule) lynx1LLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHHLRun,lynx1LLLHHHRun⟩
def lynx1LLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx1LLLHLTree lynx1LLLHHTree
theorem lynx1LLLHRun : lynx1LLLHTree.run (check lynx1Rule) lynx1LLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLHLRun,lynx1LLLHHRun⟩
def lynx1LLLTree : Tree 7 :=
  .fork 2 0x186a lynx1LLLLTree lynx1LLLHTree
theorem lynx1LLLRun : lynx1LLLTree.run (check lynx1Rule) lynx1LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLLRun,lynx1LLLHRun⟩

def lynx1LLHBox : Block 7 := Tree.upper lynx1LLBox 2 0x30d4

def lynx1LLHLBox : Block 7 := Tree.lower lynx1LLHBox 4 0xc350

def lynx1LLHLLBox : Block 7 := Tree.lower lynx1LLHLBox 6 0x830e

def lynx1LLHLLLBox : Block 7 := Tree.lower lynx1LLHLLBox 2 0x493e

def lynx1LLHLLLLBox : Block 7 := Tree.lower lynx1LLHLLLBox 1 0x21ca
def lynx1LLHLLLLTree : Tree 7 :=
  (.leaf 0x718c900000000000f735186a0186a0)
theorem lynx1LLHLLLLRun : lynx1LLHLLLLTree.run (check lynx1Rule) lynx1LLHLLLLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHBox : Block 7 := Tree.upper lynx1LLHLLLBox 1 0x21ca

def lynx1LLHLLLHLBox : Block 7 := Tree.lower lynx1LLHLLLHBox 4 0x61a8

def lynx1LLHLLLHLLBox : Block 7 := Tree.lower lynx1LLHLLLHLBox 6 0x4187
def lynx1LLHLLLHLLTree : Tree 7 :=
  (Bits.readTree 1 0x617b99000000000000000000008517b000000000012ba8181ba181ba000dd00c3504)
theorem lynx1LLHLLLHLLRun : lynx1LLHLLLHLLTree.run (check lynx1Rule) lynx1LLHLLLHLLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHLHBox : Block 7 := Tree.upper lynx1LLHLLLHLBox 6 0x4187

def lynx1LLHLLLHLHLBox : Block 7 := Tree.lower lynx1LLHLLLHLHBox 1 0x32af
def lynx1LLHLLLHLHLTree : Tree 7 :=
  (Bits.readTree 1 0x6188c0000000000082ba878c0878c084fd2a0000000000108a4109a0109a00007b00c3504)
theorem lynx1LLHLLLHLHLRun : lynx1LLHLLLHLHLTree.run (check lynx1Rule) lynx1LLHLLLHLHLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHLHHBox : Block 7 := Tree.upper lynx1LLHLLLHLHBox 1 0x32af

def lynx1LLHLLLHLHHLBox : Block 7 := Tree.lower lynx1LLHLLLHLHHBox 5 0x13fb
def lynx1LLHLLLHLHHLTree : Tree 7 :=
  (Bits.readTree 1 0x6166d90000000000000000000055d77000000000011d2811d2811d28000dd00c3504)
theorem lynx1LLHLLLHLHHLRun : lynx1LLHLLLHLHHLTree.run (check lynx1Rule) lynx1LLHLLLHLHHLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHLHHHBox : Block 7 := Tree.upper lynx1LLHLLLHLHHBox 5 0x13fb

def lynx1LLHLLLHLHHHLBox : Block 7 := Tree.lower lynx1LLHLLLHLHHHBox 4 0x30d4
def lynx1LLHLLLHLHHHLTree : Tree 7 :=
  (Bits.readTree 6 0x30c3118000000000011d320d09c0d09c0d90418c1600000000000000091970000000000023a50219122191218ad01c9280000000000000006ce200000000000474a02c0d02c0d00036c00f424e3a501a7d41a7d40007a007642534680000000000000000000059365000000000011d281010110101000dd00624a7035400927c4f86e0538300000000000000000000000000000011d280eda50eda5000dc0061a84050400c3504)
theorem lynx1LLHLLLHLHHHLRun : lynx1LLHLLLHLHHHLTree.run (check lynx1Rule) lynx1LLHLLLHLHHHLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHLHHHHBox : Block 7 := Tree.upper lynx1LLHLLLHLHHHBox 4 0x30d4
def lynx1LLHLLLHLHHHHTree : Tree 7 :=
  (Bits.readTree 6 0xc25fc0581700000000000000021e1c80000000000867408e5888e588509741b330000000000000000000000000000000474a058cd058cd0003740186a100790030d4130a0d54000000000011c630cbce0cbce089780d2f0000000000000000342ce0000000000235601828a1828a001b60124f89b1d40aadc00000000000000000000000000000023a501ea6a1ea6a001b800c350805160186a08057a007a127857df8000000000011d281144c1144c08e9409858098580001e8030d4200720061a82008b001d909613d71000000000000000000007c63c000000000011a8c1637816378000dd00c3504010f00624a7)
theorem lynx1LLHLLLHLHHHHRun : lynx1LLHLLLHLHHHHTree.run (check lynx1Rule) lynx1LLHLLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLHLLLHLHHHTree : Tree 7 :=
  .fork 4 0x30d4 lynx1LLHLLLHLHHHLTree lynx1LLHLLLHLHHHHTree
theorem lynx1LLHLLLHLHHHRun : lynx1LLHLLLHLHHHTree.run (check lynx1Rule) lynx1LLHLLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHLHHHLRun,lynx1LLHLLLHLHHHHRun⟩
def lynx1LLHLLLHLHHTree : Tree 7 :=
  .fork 5 0x13fb lynx1LLHLLLHLHHLTree lynx1LLHLLLHLHHHTree
theorem lynx1LLHLLLHLHHRun : lynx1LLHLLLHLHHTree.run (check lynx1Rule) lynx1LLHLLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHLHHLRun,lynx1LLHLLLHLHHHRun⟩
def lynx1LLHLLLHLHTree : Tree 7 :=
  .fork 1 0x32af lynx1LLHLLLHLHLTree lynx1LLHLLLHLHHTree
theorem lynx1LLHLLLHLHRun : lynx1LLHLLLHLHTree.run (check lynx1Rule) lynx1LLHLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHLHLRun,lynx1LLHLLLHLHHRun⟩
def lynx1LLHLLLHLTree : Tree 7 :=
  .fork 6 0x4187 lynx1LLHLLLHLLTree lynx1LLHLLLHLHTree
theorem lynx1LLHLLLHLRun : lynx1LLHLLLHLTree.run (check lynx1Rule) lynx1LLHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHLLRun,lynx1LLHLLLHLHRun⟩

def lynx1LLHLLLHHBox : Block 7 := Tree.upper lynx1LLHLLLHBox 4 0x61a8

def lynx1LLHLLLHHLBox : Block 7 := Tree.lower lynx1LLHLLLHHBox 6 0x4187
def lynx1LLHLLLHHLTree : Tree 7 :=
  (Bits.readTree 1 0x30d008000000000000000000006e38c0000000000101d0186a0186a0000dc00c3504)
theorem lynx1LLHLLLHHLRun : lynx1LLHLLLHHLTree.run (check lynx1Rule) lynx1LLHLLLHHLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHHHBox : Block 7 := Tree.upper lynx1LLHLLLHHBox 6 0x4187

def lynx1LLHLLLHHHLBox : Block 7 := Tree.lower lynx1LLHLLLHHHBox 1 0x32af
def lynx1LLHLLLHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x2c944c0000000000407404c2c04c2c02e5f20000000000101d0109a0109a00007a00c3504)
theorem lynx1LLHLLLHHHLRun : lynx1LLHLLLHHHLTree.run (check lynx1Rule) lynx1LLHLLLHHHLBox = true :=
  by
    decide +kernel

def lynx1LLHLLLHHHHBox : Block 7 := Tree.upper lynx1LLHLLLHHHBox 1 0x32af
def lynx1LLHLLLHHHHTree : Tree 7 :=
  (Bits.readTree 8 0x30b85400000000000000088a7800000000002031a23a5023a501109c04dc3000000000000000000000000000000101d01637816378000dd0061a8401d000c3504c25cb08c9600000000000000038ada0000000000101d011dec11dec0ab97835d5000000000000000000000000000000080e80bb800bb800006e8030d4200f18061a82611cf320000000000203a01795217952126a8202d8000000000000000756b8000000000080e8057e4057e40006d00493e25069022ce80000000000000000000000000000008d01884d0084d00006e0030d4201450061a82015e001e849e1422bc0000000000407404400844008234ee29040290400007a00c350801c80186a08022c007642586dc00000000000000000000037acd0000000000080e80b16c8b16c8006e0061a820087003125383bc80493e2e1f2fc00000000000000000000a55ee0000000000203a0268a2268a21cd6d00000000000000000000000000000000000109851637816378000dd0061a8401e500c350402170013fb6)
theorem lynx1LLHLLLHHHHRun : lynx1LLHLLLHHHHTree.run (check lynx1Rule) lynx1LLHLLLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLHLLLHHHTree : Tree 7 :=
  .fork 1 0x32af lynx1LLHLLLHHHLTree lynx1LLHLLLHHHHTree
theorem lynx1LLHLLLHHHRun : lynx1LLHLLLHHHTree.run (check lynx1Rule) lynx1LLHLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHHHLRun,lynx1LLHLLLHHHHRun⟩
def lynx1LLHLLLHHTree : Tree 7 :=
  .fork 6 0x4187 lynx1LLHLLLHHLTree lynx1LLHLLLHHHTree
theorem lynx1LLHLLLHHRun : lynx1LLHLLLHHTree.run (check lynx1Rule) lynx1LLHLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHHLRun,lynx1LLHLLLHHHRun⟩
def lynx1LLHLLLHTree : Tree 7 :=
  .fork 4 0x61a8 lynx1LLHLLLHLTree lynx1LLHLLLHHTree
theorem lynx1LLHLLLHRun : lynx1LLHLLLHTree.run (check lynx1Rule) lynx1LLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLHLRun,lynx1LLHLLLHHRun⟩
def lynx1LLHLLLTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLHLLLLTree lynx1LLHLLLHTree
theorem lynx1LLHLLLRun : lynx1LLHLLLTree.run (check lynx1Rule) lynx1LLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLLRun,lynx1LLHLLLHRun⟩

def lynx1LLHLLHBox : Block 7 := Tree.upper lynx1LLHLLBox 2 0x493e
def lynx1LLHLLHTree : Tree 7 :=
  (Bits.readTree 1 0x1729d80000000000203a030d4030d4013910748e0000000000000004ed9a0000000000101d0186a0186a0000d900c3504)
theorem lynx1LLHLLHRun : lynx1LLHLLHTree.run (check lynx1Rule) lynx1LLHLLHBox = true :=
  by
    decide +kernel
def lynx1LLHLLTree : Tree 7 :=
  .fork 2 0x493e lynx1LLHLLLTree lynx1LLHLLHTree
theorem lynx1LLHLLRun : lynx1LLHLLTree.run (check lynx1Rule) lynx1LLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLLRun,lynx1LLHLLHRun⟩

def lynx1LLHLHBox : Block 7 := Tree.upper lynx1LLHLBox 6 0x830e

def lynx1LLHLHLBox : Block 7 := Tree.lower lynx1LLHLHBox 2 0x493e

def lynx1LLHLHLLBox : Block 7 := Tree.lower lynx1LLHLHLBox 4 0x61a8

def lynx1LLHLHLLLBox : Block 7 := Tree.lower lynx1LLHLHLLBox 6 0xc495

def lynx1LLHLHLLLLBox : Block 7 := Tree.lower lynx1LLHLHLLLBox 1 0x21ca
def lynx1LLHLHLLLLTree : Tree 7 :=
  (.leaf 0x9c3400000101d0130b0130b0)
theorem lynx1LLHLHLLLLRun : lynx1LLHLHLLLLTree.run (check lynx1Rule) lynx1LLHLHLLLLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLLLHBox : Block 7 := Tree.upper lynx1LLHLHLLLBox 1 0x21ca

def lynx1LLHLHLLLHLBox : Block 7 := Tree.lower lynx1LLHLHLLLHBox 1 0x32af
def lynx1LLHLHLLLHLTree : Tree 7 :=
  (Bits.readTree 2 0x5a3a0000000000000001494c1c61f0000008a138621f8621504dbd00000000000000011f6b000000000008a4806562865628006400927c24d54000000000000000000000000000000103760be910be91000c700c3504)
theorem lynx1LLHLHLLLHLRun : lynx1LLHLHLLLHLTree.run (check lynx1Rule) lynx1LLHLHLLLHLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLLLHHBox : Block 7 := Tree.upper lynx1LLHLHLLLHBox 1 0x32af

def lynx1LLHLHLLLHHLBox : Block 7 := Tree.lower lynx1LLHLHLLLHHBox 5 0x13fb
def lynx1LLHLHLLLHHLTree : Tree 7 :=
  (Bits.readTree 3 0xd03d8000000000000006188c00000000000825105ee405ee40736881f50000000000000002a24c000000000008e9408b1308b1306c3a21766000000000000000a6632000000000023a501f9ba1f9ba001b40061a8b267806d5d00000000000000000000000000000011dac11d2811d28000dd0061a8402e700c3504)
theorem lynx1LLHLHLLLHHLRun : lynx1LLHLHLLLHHLTree.run (check lynx1Rule) lynx1LLHLHLLLHHLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLLLHHHBox : Block 7 := Tree.upper lynx1LLHLHLLLHHBox 5 0x13fb

def lynx1LLHLHLLLHHHLBox : Block 7 := Tree.lower lynx1LLHLHLLLHHHBox 4 0x30d4
def lynx1LLHLHLLLHHHLTree : Tree 7 :=
  (Bits.readTree 6 0xf8eb000000000000000506b2000000000011d280c33b0c33b0deee00000000000000046d7b000000000011df30d52f0d52f099470000000000000002465c000000000008e94086448864486a7f8000000000000000d9c4000000000008e940581a0581a00064001e849fc8c00000000000000000000000000000023a501a7d41a7d40018c0076424055e0124f8807460147a2f4bf100000000000000000000000000000011d280eda50eda5000c90061a8404c400c3504)
theorem lynx1LLHLHLLLHHHLRun : lynx1LLHLHLLLHHHLTree.run (check lynx1Rule) lynx1LLHLHLLLHHHLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLLLHHHHBox : Block 7 := Tree.upper lynx1LLHLHLLLHHHBox 4 0x30d4
def lynx1LLHLHLLLHHHHTree : Tree 7 :=
  (Bits.readTree 6 0xf3d80000000000000006188c0000000000083bd86a6086a6087e1280000000000000021e1c80000000000867408e5888e5886bca8000000000000000000000000000000474a058cd058cd0003240186a1006f4030d413d10c0000000000000018623000000000002123811f3411f3416ddc00000000000000069dfc000000000023236191e8191e815c68000000000000000342ce0000000000235601828a1828a001900124f8945ce00000000000000000000000000000011d28106c4106c4000c90061a8402b100c350403a6003d093d62100000000000000045e4a0000000000102620bdaa0bdaa0ace5000000000000000288b800000000001108c0d6d80d6d80ec44000000000000000000000000000000438c83722837228003180249f1201000000000000000000000000000000011d28130b0130b0000c60061a8402ac00c350403a0003b2120a5000a3d17)
theorem lynx1LLHLHLLLHHHHRun : lynx1LLHLHLLLHHHHTree.run (check lynx1Rule) lynx1LLHLHLLLHHHHBox = true :=
  by
    decide +kernel
def lynx1LLHLHLLLHHHTree : Tree 7 :=
  .fork 4 0x30d4 lynx1LLHLHLLLHHHLTree lynx1LLHLHLLLHHHHTree
theorem lynx1LLHLHLLLHHHRun : lynx1LLHLHLLLHHHTree.run (check lynx1Rule) lynx1LLHLHLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLLLHHHLRun,lynx1LLHLHLLLHHHHRun⟩
def lynx1LLHLHLLLHHTree : Tree 7 :=
  .fork 5 0x13fb lynx1LLHLHLLLHHLTree lynx1LLHLHLLLHHHTree
theorem lynx1LLHLHLLLHHRun : lynx1LLHLHLLLHHTree.run (check lynx1Rule) lynx1LLHLHLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLLLHHLRun,lynx1LLHLHLLLHHHRun⟩
def lynx1LLHLHLLLHTree : Tree 7 :=
  .fork 1 0x32af lynx1LLHLHLLLHLTree lynx1LLHLHLLLHHTree
theorem lynx1LLHLHLLLHRun : lynx1LLHLHLLLHTree.run (check lynx1Rule) lynx1LLHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLLLHLRun,lynx1LLHLHLLLHHRun⟩
def lynx1LLHLHLLLTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLHLHLLLLTree lynx1LLHLHLLLHTree
theorem lynx1LLHLHLLLRun : lynx1LLHLHLLLTree.run (check lynx1Rule) lynx1LLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLLLLRun,lynx1LLHLHLLLHRun⟩

def lynx1LLHLHLLHBox : Block 7 := Tree.upper lynx1LLHLHLLBox 6 0xc495
def lynx1LLHLHLLHTree : Tree 7 :=
  (Bits.readTree 2 0x111f9000000000000000000000376780000080e8084d0084d0000650010e514036200000000000000000000000000000011d28186a0186a0000cb00c3504)
theorem lynx1LLHLHLLHRun : lynx1LLHLHLLHTree.run (check lynx1Rule) lynx1LLHLHLLHBox = true :=
  by
    decide +kernel
def lynx1LLHLHLLTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLHLHLLLTree lynx1LLHLHLLHTree
theorem lynx1LLHLHLLRun : lynx1LLHLHLLTree.run (check lynx1Rule) lynx1LLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLLLRun,lynx1LLHLHLLHRun⟩

def lynx1LLHLHLHBox : Block 7 := Tree.upper lynx1LLHLHLBox 4 0x61a8

def lynx1LLHLHLHLBox : Block 7 := Tree.lower lynx1LLHLHLHBox 1 0x21ca
def lynx1LLHLHLHLTree : Tree 7 :=
  (Bits.readTree 1 0x20a18000000000000000000000e74c000003cbc44289c428782db00000000000000000000000000000000e73f186a0186a0000c600c3504)
theorem lynx1LLHLHLHLRun : lynx1LLHLHLHLTree.run (check lynx1Rule) lynx1LLHLHLHLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLHHBox : Block 7 := Tree.upper lynx1LLHLHLHBox 1 0x21ca

def lynx1LLHLHLHHLBox : Block 7 := Tree.lower lynx1LLHLHLHHBox 6 0xc495

def lynx1LLHLHLHHLLBox : Block 7 := Tree.lower lynx1LLHLHLHHLBox 1 0x32af
def lynx1LLHLHLHHLLTree : Tree 7 :=
  (Bits.readTree 4 0xceee0000000000000000f6e45b26e000001c13812cae12b8e1fd70000000000000000000000000000000704e062240599b85e0600000000000000008b7b0000000000101d00b8f10b8f1000c700927c584ac000000000000000353070000000000101d00f61a0f61a000c80013fb602ad0124f849b4e000000000000000000000000000000203a01ce5c1ce5c155000000000000000000000000000000011334186a0186a0000c50061a8401b800c3504)
theorem lynx1LLHLHLHHLLRun : lynx1LLHLHLHHLLTree.run (check lynx1Rule) lynx1LLHLHLHHLLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLHHLHBox : Block 7 := Tree.upper lynx1LLHLHLHHLBox 1 0x32af

def lynx1LLHLHLHHLHLBox : Block 7 := Tree.lower lynx1LLHLHLHHLHBox 5 0x13fb
def lynx1LLHLHLHHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x682300000000000000030c460000000000040740384e0384e030e1efee000000000000000a55ee0000000000203a0268a2268a21459606d3d000000000000000000000000000000101d014eb514eb5000dd0061a8401de00c3504)
theorem lynx1LLHLHLHHLHLRun : lynx1LLHLHLHHLHLTree.run (check lynx1Rule) lynx1LLHLHLHHLHLBox = true :=
  by
    decide +kernel

def lynx1LLHLHLHHLHHBox : Block 7 := Tree.upper lynx1LLHLHLHHLHBox 5 0x13fb
def lynx1LLHLHLHHLHHTree : Tree 7 :=
  (Bits.readTree 7 0x39ad0000000000000000b32000000000000704e057eb857ea84a7c800000000000000158d50000000000075ce0742f0741a85cf90000000000000000ee640000000000101d00eb620eb62000c700927c401bb00a3d17af2f800000000000000000000000000000080e80b1bc0b1bc000648030d42016e0061a82790840000000000000030c460000000000040740367d4367d43d258000000000000000fff640000000000407404c1f44c1f43ab3e000000000000000000000000000000203a030d4030d400019200c3508037a0186a09e487000000000000000c31180000000000101d0095a5095a509eb50000000000000002c9200000000000101d00bca90bca90ca600000000000000001d5ae0000000000203a015f9015f900018e0124f8947bf00000000000000000000000000000010b42109a0109a0000c90061a8402b000c350403a5003d093bbd00000000000000003a22d0000000000101d00ceaa0ceaa0e4af000000000000000470a40000000000101d0130b0130b00a3b6000000000000000000000000000000203a014fe414fe41f8c00000000000000000000000000000011a771482014820000c50061a8401b8003d09302ac00c350403a0003b2120a4f00a3d170a7b00927c5)
theorem lynx1LLHLHLHHLHHRun : lynx1LLHLHLHHLHHTree.run (check lynx1Rule) lynx1LLHLHLHHLHHBox = true :=
  by
    decide +kernel
def lynx1LLHLHLHHLHTree : Tree 7 :=
  .fork 5 0x13fb lynx1LLHLHLHHLHLTree lynx1LLHLHLHHLHHTree
theorem lynx1LLHLHLHHLHRun : lynx1LLHLHLHHLHTree.run (check lynx1Rule) lynx1LLHLHLHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLHHLHLRun,lynx1LLHLHLHHLHHRun⟩
def lynx1LLHLHLHHLTree : Tree 7 :=
  .fork 1 0x32af lynx1LLHLHLHHLLTree lynx1LLHLHLHHLHTree
theorem lynx1LLHLHLHHLRun : lynx1LLHLHLHHLTree.run (check lynx1Rule) lynx1LLHLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLHHLLRun,lynx1LLHLHLHHLHRun⟩

def lynx1LLHLHLHHHBox : Block 7 := Tree.upper lynx1LLHLHLHHBox 6 0xc495
def lynx1LLHLHLHHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx1LLHLHLHHHRun : lynx1LLHLHLHHHTree.run (check lynx1Rule) lynx1LLHLHLHHHBox = true :=
  by
    decide +kernel
def lynx1LLHLHLHHTree : Tree 7 :=
  .fork 6 0xc495 lynx1LLHLHLHHLTree lynx1LLHLHLHHHTree
theorem lynx1LLHLHLHHRun : lynx1LLHLHLHHTree.run (check lynx1Rule) lynx1LLHLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLHHLRun,lynx1LLHLHLHHHRun⟩
def lynx1LLHLHLHTree : Tree 7 :=
  .fork 1 0x21ca lynx1LLHLHLHLTree lynx1LLHLHLHHTree
theorem lynx1LLHLHLHRun : lynx1LLHLHLHTree.run (check lynx1Rule) lynx1LLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLHLRun,lynx1LLHLHLHHRun⟩
def lynx1LLHLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx1LLHLHLLTree lynx1LLHLHLHTree
theorem lynx1LLHLHLRun : lynx1LLHLHLTree.run (check lynx1Rule) lynx1LLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLLRun,lynx1LLHLHLHRun⟩

def lynx1LLHLHHBox : Block 7 := Tree.upper lynx1LLHLHBox 2 0x493e
def lynx1LLHLHHTree : Tree 7 :=
  (Bits.readTree 3 0x4656800000000000000140b1000000000003827061a8061a802f252000000000000000e72aa00000000002247630d4030d400019200c350bf7820000000000000008645400000000001c13830d4030d40168ef000000000000000666070000000000101d0186a0186a0000c90061a8501bd00c350483cf0000000000000000000002dff000000cd9c186a0186a0000c80021ca2)
theorem lynx1LLHLHHRun : lynx1LLHLHHTree.run (check lynx1Rule) lynx1LLHLHHBox = true :=
  by
    decide +kernel
def lynx1LLHLHTree : Tree 7 :=
  .fork 2 0x493e lynx1LLHLHLTree lynx1LLHLHHTree
theorem lynx1LLHLHRun : lynx1LLHLHTree.run (check lynx1Rule) lynx1LLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLHLRun,lynx1LLHLHHRun⟩
def lynx1LLHLTree : Tree 7 :=
  .fork 6 0x830e lynx1LLHLLTree lynx1LLHLHTree
theorem lynx1LLHLRun : lynx1LLHLTree.run (check lynx1Rule) lynx1LLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLLRun,lynx1LLHLHRun⟩

def lynx1LLHHBox : Block 7 := Tree.upper lynx1LLHBox 4 0xc350
def lynx1LLHHTree : Tree 7 :=
  (Bits.readTree 6 0x4f28000000000000000000000000061a802026461a80478d030d40104a030d402463a000a20186a095a2c00000000000000000000318b861a803827061a80403ec3c8500000000000000009563800000c34f0704e0c350095ae0006380927c200dd00624abdf20000000000000000000001299630d3e1b10630d4027d720018c004394512ac000000000000000357580000030d401963430d4026bee153980000000000000000000000000000003827061a8061a800031c0186a1006ec031255eb1e0000000000000000000000000000000d2f1186a0186a0000c60021ca202d900c350405dd0124f859d4fc0000061a7c2d69061a803bf2c21eed000001869d0d56f186a01461708a8e186a0186a00003c0021ca200e200c3504018800830e7)
theorem lynx1LLHHRun : lynx1LLHHTree.run (check lynx1Rule) lynx1LLHHBox = true :=
  by
    decide +kernel
def lynx1LLHTree : Tree 7 :=
  .fork 4 0xc350 lynx1LLHLTree lynx1LLHHTree
theorem lynx1LLHRun : lynx1LLHTree.run (check lynx1Rule) lynx1LLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLHLRun,lynx1LLHHRun⟩
def lynx1LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx1LLLTree lynx1LLHTree
theorem lynx1LLRun : lynx1LLTree.run (check lynx1Rule) lynx1LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLLRun,lynx1LLHRun⟩

def lynx1LHBox : Block 7 := Tree.upper lynx1LBox 2 0x61a8

def lynx1LHLBox : Block 7 := Tree.lower lynx1LHBox 4 0xc350
def lynx1LHLTree : Tree 7 :=
  (Bits.readTree 5 0x5b8b00000000000000000000000000000009a36186a0186a00e9b000000000000000000000030500000030328c3500c350000628010e51411f000000000000000000000000000000092ee186a0186a0000c700c3504b41d00000000000a426186a0186a00dea40000000000000006fd203c9a400000000001fbd061a8061a80210ac000000000000000000000037c000000000027be061a8061a80003700186a1702a000000000000000002c7a0c3500c350000478010e51014e8061a8201a08041873c4f20000000000000000ae858000000000060db8c3500c35006b7f00000000000000007ffc00000000000ce4e186a0186a0000c700c3504b819e000000000016b4830d4030d401c5100a3b8000000000000000dc0c800000000005ad20c3500c3500006d0061a8200c08041873ebb1000000000000000192d38000000000078fe8c3500c350074fe000000000000000139f600000000000704e0c3500c350000640061a824f1ee00000000000704e0c3500c350071a1043cc000000000000000273ec00000000000e09c186a0186a0000db00c3504018300830e7036b0061a8506ff00927c3)
theorem lynx1LHLRun : lynx1LHLTree.run (check lynx1Rule) lynx1LHLBox = true :=
  by
    decide +kernel

def lynx1LHHBox : Block 7 := Tree.upper lynx1LHBox 4 0xc350
def lynx1LHHTree : Tree 7 :=
  (Bits.readTree 7 0x24bc000000000000000000000326a30d3e0697830d402c2de1869f033d7186a0171fa0005100c3504c3500276d0c3500c06507f590000000000000000068ac30d4030d40161fa00000000000697830d4030d401af60000000000000004c03718dff000000000002876186a0186a0000d90061a84017d0041877d2ed89fb9400000000001482061a8061a80002380249f0c0bc4030d412615186a0186a00d91380000000000000000c360c3500c350000468061a8200798010e5102468041873f6ec0000000000000000000000000000000fde830d4030d4017280000000000000000000003696000000b05630d4030d40001880043945fb1861a8061a80000ec030d413b210000000000037b20c3500c35005c18000000000000000fac6800000000000000029040c3500c35007bb5c00000000001482061a8061a803aec000000000000000f71688832800000000001482061a8061a80003600186a1005f401061df7c04818e000000000001fbd061a8061a80002300249f0fc4a700000000000000004741186a0186a00008e0021ca203f300c3504049600830e706df0124f85)
theorem lynx1LHHRun : lynx1LHHTree.run (check lynx1Rule) lynx1LHHBox = true :=
  by
    decide +kernel
def lynx1LHTree : Tree 7 :=
  .fork 4 0xc350 lynx1LHLTree lynx1LHHTree
theorem lynx1LHRun : lynx1LHTree.run (check lynx1Rule) lynx1LHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LHLRun,lynx1LHHRun⟩
def lynx1LTree : Tree 7 :=
  .fork 2 0x61a8 lynx1LLTree lynx1LHTree
theorem lynx1LRun : lynx1LTree.run (check lynx1Rule) lynx1LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LLRun,lynx1LHRun⟩

def lynx1HBox : Block 7 := Tree.upper lynx1Box 2 0xc350

def lynx1HLBox : Block 7 := Tree.lower lynx1HBox 2 0x124f8

def lynx1HLLBox : Block 7 := Tree.lower lynx1HLBox 4 0xc350

def lynx1HLLLBox : Block 7 := Tree.lower lynx1HLLBox 2 0xf424

def lynx1HLLLLBox : Block 7 := Tree.lower lynx1HLLLBox 6 0x830e

def lynx1HLLLLLBox : Block 7 := Tree.lower lynx1HLLLLBox 4 0x61a8
def lynx1HLLLLLTree : Tree 7 :=
  (Bits.readTree 4 0x4b28000000000001fa8861a8061a8039f001d32000000000000000000000000000000067fa186a0186a00bbfa00000000000000023ad40000000000000000cff430d4030d40001b600c35093006c0000000000199c861a8061a802bf8800000000000000124e3028230000000000033390c3500c3500006d8030d4200c10020c3bdc07d00000000000000005208186a0186a00008f0021ca2044a00c3504)
theorem lynx1HLLLLLRun : lynx1HLLLLLTree.run (check lynx1Rule) lynx1HLLLLLBox = true :=
  by
    decide +kernel

def lynx1HLLLLHBox : Block 7 := Tree.upper lynx1HLLLLBox 4 0x61a8
def lynx1HLLLLHTree : Tree 7 :=
  (Bits.readTree 8 0x1d5dd000000000005208186a0186a00e6c0000000000000000000000000000000b25e30d4030d40168f0000000000000001177a800000000000000029040c3500c3500006d0030d4200e48061a8261846868000000000000001b32c80000000000000001a5e0c3500c350044570000000000000001b6c70072f8000000000029040c3500c3500006e00493e2f18c0000000000000001be6e80000000000000001a5e0c3500c3500006e0009fdb01760030d42613ee0000000000000000585b60000000000000000a41030d4030d40001b800c3508021c01b7747924c0000000000105dc61a8061a8030160000000000000003a0450eef80000000000037f7186a0186a0000da0061a84017d0032af2060100c350406330041877aa9380000000000000001a5e0c3500c35006aaf1007380000000000034bc186a0186a00008f00c350401480021ca2)
theorem lynx1HLLLLHRun : lynx1HLLLLHTree.run (check lynx1Rule) lynx1HLLLLHBox = true :=
  by
    decide +kernel
def lynx1HLLLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx1HLLLLLTree lynx1HLLLLHTree
theorem lynx1HLLLLRun : lynx1HLLLLTree.run (check lynx1Rule) lynx1HLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLLLLRun,lynx1HLLLLHRun⟩

def lynx1HLLLHBox : Block 7 := Tree.upper lynx1HLLLBox 6 0x830e
def lynx1HLLLHTree : Tree 7 :=
  (Bits.readTree 5 0x976a0000000000000000000000000000000a41030d4030d4013fb00000000000000000000000000000005919186a0186a0092740319c00000000004f3440000000000000001482061a8061a80003680186a10072c031255c07dc030d41265600000000000000000000000000000003f7a0c3500c3500686c000000000000000000000000000000067fa186a0186a00c920253e800000000007968800000000000000033fd0c3500c3500006c8030d4200e600624ab80fc0061a8201758030d42d21c00000000004e5180000006d2c00000107c061a8061a80356ba000000000000000041f0186a0186a00008e00c3504017f0021ca2)
theorem lynx1HLLLHRun : lynx1HLLLHTree.run (check lynx1Rule) lynx1HLLLHBox = true :=
  by
    decide +kernel
def lynx1HLLLTree : Tree 7 :=
  .fork 6 0x830e lynx1HLLLLTree lynx1HLLLHTree
theorem lynx1HLLLRun : lynx1HLLLTree.run (check lynx1Rule) lynx1HLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLLLRun,lynx1HLLLHRun⟩

def lynx1HLLHBox : Block 7 := Tree.upper lynx1HLLBox 2 0xf424

def lynx1HLLHLBox : Block 7 := Tree.lower lynx1HLLHBox 1 0x21ca
def lynx1HLLHLTree : Tree 7 :=
  (Bits.readTree 5 0x77f80000000000000000000006d2c0000006e4861a8061a803d0b800000000000000006d6061a8061a8000230030d412c41400000000000000006d6061a8061a802c2430d4030d4017487c00000000000000006d6061a8061a800023c0186a12d7680000000000046ac61a8061a80390980a789000000000000dac0c3500c350000478030d4200998020c3beb794000000000000000034bc186a0186a00008f0061a85030e00c350403c600830e7)
theorem lynx1HLLHLRun : lynx1HLLHLTree.run (check lynx1Rule) lynx1HLLHLBox = true :=
  by
    decide +kernel

def lynx1HLLHHBox : Block 7 := Tree.upper lynx1HLLHBox 1 0x21ca

def lynx1HLLHHLBox : Block 7 := Tree.lower lynx1HLLHHBox 4 0x61a8

def lynx1HLLHHLLBox : Block 7 := Tree.lower lynx1HLLHHLBox 6 0x830e

def lynx1HLLHHLLLBox : Block 7 := Tree.lower lynx1HLLHHLLBox 6 0x4187
def lynx1HLLHHLLLTree : Tree 7 :=
  (Bits.readTree 8 0x1861f4a8000000000000000000000000000000000001a5e0c3500c350064fd00000000000000036682000000000000000034bc186a0186a0000db0030d44ecc8000000000000000764a40000000000000000697830d4030d40001b6004186fc264000000000000000bc34c000000000000000122c861a8061a800036c00c3517728c000000000000001045600000000000000000d2f061a8061a8000370004fed813dc0186a130fc8e000000000000000660280000000000000000a38430d4030d40001b600c3508021a02191c60cc40186a0984562c00000000000dba061a8061a8034a20000000000000004199d0a6640000000000034bc186a0186a0000da0061a84017f00c350401b10032af2)
theorem lynx1HLLHHLLLRun : lynx1HLLHHLLLTree.run (check lynx1Rule) lynx1HLLHHLLLBox = true :=
  by
    decide +kernel

def lynx1HLLHHLLHBox : Block 7 := Tree.upper lynx1HLLHHLLBox 6 0x4187

def lynx1HLLHHLLHLBox : Block 7 := Tree.lower lynx1HLLHHLLHBox 1 0x32af
def lynx1HLLHHLLHLTree : Tree 7 :=
  (Bits.readTree 2 0x4328186a0186a00e03061a8061a80336f0000000000000002b235000000000000000034bc186a0186a0000da0061a84014000c3504)
theorem lynx1HLLHHLLHLRun : lynx1HLLHHLLHLTree.run (check lynx1Rule) lynx1HLLHHLLHLBox = true :=
  by
    decide +kernel

def lynx1HLLHHLLHHBox : Block 7 := Tree.upper lynx1HLLHHLLHBox 1 0x32af
def lynx1HLLHHLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x186f4403eb000000000000000000000000000000010b6461a8061a80321a0074100000000000000000000000000000003806186a0186a00f7d40000000000000006754c0000000000000000d2f061a8061a800036800c35139540000000000000000000000000000000000003784186a0186a00f0c40000000000000008aad00000000000000000d2f061a8061a800036800c35100780018929c0fb00186a133ff017ad000000000000000000000000000000048e7186a0186a0086a201b98000000000000000000000000000000079a230d4030d4013a700000000000000004a1080000000000000000f72061a8061a800036c00c35125b600000000000000010f85800000000000000024ab8c3500c3500006d803125381748030d4201f780186a2d5260000000000000000000000000000000000008e3a30d4030d401e21c00000000000000077a700000000000000000d2f061a8061a800036c0186a100784004fedb402014470000000000000000000000000000000538e186a0186a008c2a017fa0000000000000000000000000000000866a30d4030d4014998000000000000000585480000000000000001116861a8061a800036c00c35126dc8000000000000001254c800000000000000027a58c3500c3500006d8031253e38b0000000000000000e50000000000000000005208186a0186a0000db0030d45835d0000000000000002613400000000000000005208186a0186a0000dc0013fb604f80061a8405fe010c8e3114300c3504)
theorem lynx1HLLHHLLHHRun : lynx1HLLHHLLHHTree.run (check lynx1Rule) lynx1HLLHHLLHHBox = true :=
  by
    decide +kernel
def lynx1HLLHHLLHTree : Tree 7 :=
  .fork 1 0x32af lynx1HLLHHLLHLTree lynx1HLLHHLLHHTree
theorem lynx1HLLHHLLHRun : lynx1HLLHHLLHTree.run (check lynx1Rule) lynx1HLLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHLLHLRun,lynx1HLLHHLLHHRun⟩
def lynx1HLLHHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx1HLLHHLLLTree lynx1HLLHHLLHTree
theorem lynx1HLLHHLLRun : lynx1HLLHHLLTree.run (check lynx1Rule) lynx1HLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHLLLRun,lynx1HLLHHLLHRun⟩

def lynx1HLLHHLHBox : Block 7 := Tree.upper lynx1HLLHHLBox 6 0x830e
def lynx1HLLHHLHTree : Tree 7 :=
  (Bits.readTree 9 0xe0c00000000000000000000000000000001482061a8061a802bfa000000000000000000000000000000046cc186a0186a00b5e031f300000000000000000000000000000003806186a0186a00cb3803264000000000053fcc0000000000000000d2f061a8061a800036800c35100778028f45e298134180000000000000000000000000000000f34461a8061a802b55024fc00000000000f98400000000000000003da1186a0186a0000da0030d4401de00a3d17020a0030d4581d40000000000000002dbb40000000000000000697830d4030d40001b60147a2f44cc0000000000000003b5d800000000000000012cc461a8061a800036c00c35140838004fed819e80186a12424000000000000000000000000000000029c70c3500c35004dea055f00000000000308cc0000000000000000a41030d4030d40001b400c3508039a02191c7e96b000000000000000034bc186a0186a00008d0032af20a1e00c35040b1000c4957)
theorem lynx1HLLHHLHRun : lynx1HLLHHLHTree.run (check lynx1Rule) lynx1HLLHHLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHLTree : Tree 7 :=
  .fork 6 0x830e lynx1HLLHHLLTree lynx1HLLHHLHTree
theorem lynx1HLLHHLRun : lynx1HLLHHLTree.run (check lynx1Rule) lynx1HLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHLLRun,lynx1HLLHHLHRun⟩

def lynx1HLLHHHBox : Block 7 := Tree.upper lynx1HLLHHBox 4 0x61a8

def lynx1HLLHHHLBox : Block 7 := Tree.lower lynx1HLLHHHBox 6 0x830e

def lynx1HLLHHHLLBox : Block 7 := Tree.lower lynx1HLLHHHLBox 2 0x10c8e

def lynx1HLLHHHLLLBox : Block 7 := Tree.lower lynx1HLLHHHLLBox 6 0x4187

def lynx1HLLHHHLLLLBox : Block 7 := Tree.lower lynx1HLLHHHLLLBox 1 0x32af
def lynx1HLLHHHLLLLTree : Tree 7 :=
  (Bits.readTree 7 0x61224400000000000c54861a8061a802899000000000000000439db00000000000000002153186a0186a00f98b000000000000371e30d4030d4012118000000000000002cbd7077208000000000014498c3500c3500006d00186a200c0801061beabe0000000000000008b8040000000000000000697830d4030d4019740000000000000002b45006580800000000001a5e0c3500c3500006d001061b80f000493e2ef88000000000000000000002e940000000000014fc0c3500c35004f800000000000000009b5c2000000000000000051ce30d4030d40001b40061a898623000000000000377c30d4030d4012a240000000000000017496826d7000000000000a20461a8061a80265d00000000000000066e860f6170000000000022bb186a0186a0000da002a3c201e10030d4402890020c37dcac000000000000001212740000000000000000d2f061a8061a80374d0000000000000005a56c0ebbf0000000000034bc186a0186a0000da0020c3701e000927c5069f0013fb60b5e0061a840c0100c3504)
theorem lynx1HLLHHHLLLLRun : lynx1HLLHHHLLLLTree.run (check lynx1Rule) lynx1HLLHHHLLLLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHLLLHBox : Block 7 := Tree.upper lynx1HLLHHHLLLBox 1 0x32af
def lynx1HLLHHHLLLHTree : Tree 7 :=
  (Bits.readTree 6 0xc30f1e0000000000000000000000000000000000000b68861a8061a8026030000000000000002399e80000000000000001a5e0c3500c3500006d80186a261e7cc000000000000001230e4051f800000000000a0fc61a8061a800036c00c3510043400830dc0c680186a1309ce0000000000000000000000000000000000000697830d4030d401e5b0000000000000000e00d80000000000000000d2f061a8061a800036c00c351202c8000000000000000f03640000000000000000d2f061a8061a800037000830dc0ba80186a100c700249f1708fca0000000000000003f350000000000000000021bc186a0186a00c1690000000000000004334d000000000000000034bc186a0186a0000dc00927c501e40061a8402160013fb608d600c3504)
theorem lynx1HLLHHHLLLHRun : lynx1HLLHHHLLLHTree.run (check lynx1Rule) lynx1HLLHHHLLLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLLLTree : Tree 7 :=
  .fork 1 0x32af lynx1HLLHHHLLLLTree lynx1HLLHHHLLLHTree
theorem lynx1HLLHHHLLLRun : lynx1HLLHHHLLLTree.run (check lynx1Rule) lynx1HLLHHHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLLLLRun,lynx1HLLHHHLLLHRun⟩

def lynx1HLLHHHLLHBox : Block 7 := Tree.upper lynx1HLLHHHLLBox 6 0x4187

def lynx1HLLHHHLLHLBox : Block 7 := Tree.lower lynx1HLLHHHLLHBox 3 0xc350

def lynx1HLLHHHLLHLLBox : Block 7 := Tree.lower lynx1HLLHHHLLHLBox 1 0x32af
def lynx1HLLHHHLLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x1a5f0c3500c350049e76000000000000000034bc186a0186a00afa0000000000000000ebcf4000000000000000087d861a8061a8038cb0000000000000003b431000000000000000034bc186a0186a0000da00927c501e00013fb6029b0061a84)
theorem lynx1HLLHHHLLHLLRun : lynx1HLLHHHLLHLLTree.run (check lynx1Rule) lynx1HLLHHHLLHLLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHLLHLHBox : Block 7 := Tree.upper lynx1HLLHHHLLHLBox 1 0x32af
def lynx1HLLHHHLLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x58ec0221c0000000000000000000000000000000e9bc61a8061a80265d00172000000000000000000000000000000034bc186a0186a00aac8000000000000000b59900000000000000000cc2061a8061a800036800c35125cc0000000000000000000000000000000000003308186a0186a00fe8c000000000000000e99d80000000000000000cf5861a8061a800036800c35100780018929c0fb00186a1218d00dae000000000000000000000000000000045bd186a0186a00c38001a4c0000000000000000000000000000000ef0861a8061a803d1d0000000000000002346f00000000000000003e0b186a0186a0000da0030d44ddcc000000000000000000000000000000000000ef0861a8061a803d9a0000000000000001eec6000000000000000034bc186a0186a0000da0030d4401e000624a703ec0061a8404f200927c5d444000000000000000000000000000000000000700a30d4030d4016c580000000000000000000000000000000000019b98c3500c350053a90000000000000003a8c700000000000000003373186a0186a0000db0030d4481eb00000000000000035b6100000000000000002220186a0186a0000dc00624a784cf00000000000000028800000000000000000034bc186a0186a0000dc00927c503f10061a8404f80013fb6)
theorem lynx1HLLHHHLLHLHRun : lynx1HLLHHHLLHLHTree.run (check lynx1Rule) lynx1HLLHHHLLHLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLLHLTree : Tree 7 :=
  .fork 1 0x32af lynx1HLLHHHLLHLLTree lynx1HLLHHHLLHLHTree
theorem lynx1HLLHHHLLHLRun : lynx1HLLHHHLLHLTree.run (check lynx1Rule) lynx1HLLHHHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLLHLLRun,lynx1HLLHHHLLHLHRun⟩

def lynx1HLLHHHLLHHBox : Block 7 := Tree.upper lynx1HLLHHHLLHBox 3 0xc350
def lynx1HLLHHHLLHHTree : Tree 7 :=
  (.leaf 0x12ccd000000000003191186a0186a0)
theorem lynx1HLLHHHLLHHRun : lynx1HLLHHHLLHHTree.run (check lynx1Rule) lynx1HLLHHHLLHHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLLHTree : Tree 7 :=
  .fork 3 0xc350 lynx1HLLHHHLLHLTree lynx1HLLHHHLLHHTree
theorem lynx1HLLHHHLLHRun : lynx1HLLHHHLLHTree.run (check lynx1Rule) lynx1HLLHHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLLHLRun,lynx1HLLHHHLLHHRun⟩
def lynx1HLLHHHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx1HLLHHHLLLTree lynx1HLLHHHLLHTree
theorem lynx1HLLHHHLLRun : lynx1HLLHHHLLTree.run (check lynx1Rule) lynx1HLLHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLLLRun,lynx1HLLHHHLLHRun⟩

def lynx1HLLHHHLHBox : Block 7 := Tree.upper lynx1HLLHHHLBox 2 0x10c8e

def lynx1HLLHHHLHLBox : Block 7 := Tree.lower lynx1HLLHHHLHBox 6 0x4187

def lynx1HLLHHHLHLLBox : Block 7 := Tree.lower lynx1HLLHHHLHLBox 1 0x32af

def lynx1HLLHHHLHLLLBox : Block 7 := Tree.lower lynx1HLLHHHLHLLBox 3 0xc350

def lynx1HLLHHHLHLLLLBox : Block 7 := Tree.lower lynx1HLLHHHLHLLLBox 5 0x13fb
def lynx1HLLHHHLHLLLLTree : Tree 7 :=
  (Bits.readTree 5 0x8311000000000000e078c3500c35004584000000000000000000001132800000000000789861a8061a8025df800000000000000273d600000000000000000dac0c3500c3500707800000000000000167f8c00000000000000006d6061a8061a800036400a8f08078000c35130c460000000000005cbc61a8061a8027050000000000000002c67703c93000000000000dac0c3500c35006b88000000000000001a7f2c3ffa0000000000006d6061a8061a800036400a8f08078000c35100a2000830dc16640186a12bddd000000000001ed0186a0186a00a5500000000000000000000019168000000000013018c3500c350058c40000000000000007d9e400000000000000003dac30d4030d40001b40061a89862300000000000036b030d4030d4010ac4000000000000001152b020f280000000000070b061a8061a8029b600000000000000057ea90c77e000000000001b58186a0186a0000da002a3c201e10030d4402890020c3704940061a84053a00927c5)
theorem lynx1HLLHHHLHLLLLRun : lynx1HLLHHHLHLLLLTree.run (check lynx1Rule) lynx1HLLHHHLHLLLLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHLHLLLHBox : Block 7 := Tree.upper lynx1HLLHHHLHLLLBox 5 0x13fb
def lynx1HLLHHHLHLLLHTree : Tree 7 :=
  (Bits.readTree 4 0x16729800000000000f0f8c3500c350072f6000000000002223186a0186a00e000000000000000002263b00000000000000000dac0c3500c3500006c80186a252462000000000001708186a0186a00d5e00000000000000029d9c07761000000000000dac0c3500c3500006c80186a200c0001061bd6d80000000000000000000024908000000000013018c3500c350050a80000000000000009279200000000000000004c0630d4030d40001b40061a89b9208000000000006d6061a8061a80291800000000000000047ac60bc5f000000000001ea1186a0186a0000da0030d4401810020c37038b00927c506df0061a84)
theorem lynx1HLLHHHLHLLLHRun : lynx1HLLHHHLHLLLHTree.run (check lynx1Rule) lynx1HLLHHHLHLLLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLHLLLTree : Tree 7 :=
  .fork 5 0x13fb lynx1HLLHHHLHLLLLTree lynx1HLLHHHLHLLLHTree
theorem lynx1HLLHHHLHLLLRun : lynx1HLLHHHLHLLLTree.run (check lynx1Rule) lynx1HLLHHHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHLLLLRun,lynx1HLLHHHLHLLLHRun⟩

def lynx1HLLHHHLHLLHBox : Block 7 := Tree.upper lynx1HLLHHHLHLLBox 3 0xc350
def lynx1HLLHHHLHLLHTree : Tree 7 :=
  (.leaf 3)
theorem lynx1HLLHHHLHLLHRun : lynx1HLLHHHLHLLHTree.run (check lynx1Rule) lynx1HLLHHHLHLLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLHLLTree : Tree 7 :=
  .fork 3 0xc350 lynx1HLLHHHLHLLLTree lynx1HLLHHHLHLLHTree
theorem lynx1HLLHHHLHLLRun : lynx1HLLHHHLHLLTree.run (check lynx1Rule) lynx1HLLHHHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHLLLRun,lynx1HLLHHHLHLLHRun⟩

def lynx1HLLHHHLHLHBox : Block 7 := Tree.upper lynx1HLLHHHLHLBox 1 0x32af
def lynx1HLLHHHLHLHTree : Tree 7 :=
  (Bits.readTree 7 0x6186dd0000000000000000000000000000000000000454030d4030d401707c000000000000000f57f000000000000000006d6061a8061a800036c00c35130b6600000000000000008e06c09c320000000000036b030d4030d40001b60061a88021a004186ff2200000000000000011a96800000000000000006e9c61a8061a800036c004fedb1da0000000000000000000000000000000000002df5186a0186a00845870000000000000004457c00000000000000002c64186a0186a0000db003b212010c0030d44c3d6d000000000000000231e4000000000000000012e10c3500c3500006d80186a20086801061bd2a40000000000000000000000000000000000002678186a0186a00f79600000000000000084da200000000000000004cf030d4030d40001b60061a89000050020c3702130013fb6058a00927c509d70061a840a0900c3504)
theorem lynx1HLLHHHLHLHRun : lynx1HLLHHHLHLHTree.run (check lynx1Rule) lynx1HLLHHHLHLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLHLTree : Tree 7 :=
  .fork 1 0x32af lynx1HLLHHHLHLLTree lynx1HLLHHHLHLHTree
theorem lynx1HLLHHHLHLRun : lynx1HLLHHHLHLTree.run (check lynx1Rule) lynx1HLLHHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHLLRun,lynx1HLLHHHLHLHRun⟩

def lynx1HLLHHHLHHBox : Block 7 := Tree.upper lynx1HLLHHHLHBox 6 0x4187

def lynx1HLLHHHLHHLBox : Block 7 := Tree.lower lynx1HLLHHHLHHBox 1 0x32af
def lynx1HLLHHHLHHLTree : Tree 7 :=
  (Bits.readTree 6 0x9dd461a8061a802a4a186a0186a00e8b08000000000000000074dc61a8061a803e1800000000000000083bb80000000000000000385a30d4030d40145c0000000000000000000000000000000000001f24186a0186a0082a8000000000000001076cc00000000000000006d6061a8061a800036800c3510077c018929ed8f00000000000000037b6100000000000000001f38186a0186a0000da00927c503ea0013fb604a40061a84050a00c3504)
theorem lynx1HLLHHHLHHLRun : lynx1HLLHHHLHHLTree.run (check lynx1Rule) lynx1HLLHHHLHHLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHLHHHBox : Block 7 := Tree.upper lynx1HLLHHHLHHBox 1 0x32af

def lynx1HLLHHHLHHHLBox : Block 7 := Tree.lower lynx1HLLHHHLHHHBox 3 0xc350

def lynx1HLLHHHLHHHLLBox : Block 7 := Tree.lower lynx1HLLHHHLHHHLBox 5 0x13fb
def lynx1HLLHHHLHHHLLTree : Tree 7 :=
  (Bits.readTree 4 0x8746000000000000000000000000000000000000601230d4030d401f9700000000000000000000000000000000000011748c3500c35005dc30000000000000003064100000000000000001bfc186a0186a0000db0030d44ecf80000000000000000000000000000000000008ba461a8061a802f740000000000000001c5af80000000000000000dd38c3500c3500006d80186a200f08031253dbf000000000000000000000000000000000000063c230d4030d401e774000000000000000ca80400000000000000009d4c61a8061a800036c00c3512b8980000000000000000000000000000000000013740c3500c35007a530000000000000003af0a000000000000000026e8186a0186a0000db0030d4401e200624a703ef00927c508090061a84)
theorem lynx1HLLHHHLHHHLLRun : lynx1HLLHHHLHHHLLTree.run (check lynx1Rule) lynx1HLLHHHLHHHLLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHLHHHLHBox : Block 7 := Tree.upper lynx1HLLHHHLHHHLBox 5 0x13fb
def lynx1HLLHHHLHHHLHTree : Tree 7 :=
  (Bits.readTree 5 0xc000432000000000000000000000000000000032c5186a0186a00e2e80000000000000000000000000000000000015390c3500c350046490000000000000002543f00000000000000001bcb186a0186a0000db0030d44eb380000000000000000000000000000000000008a8061a8061a8022e20000000000000001716700000000000000000dbc0c3500c3500006d80186a200f0803125381f68030d4241a801cbe0000000000000000000000000000000697830d4030d40108000056800000000000000000000000000000019cc8c3500c350078700000000000000005a0bc0000000000000000673230d4030d4016b08000000000000001a8e2000000000000000016d20c3500c3500006d001d90900f000186a27a00000000000000000000000000000000000000cb8861a8061a803b430000000000000002f64500000000000000002d3a186a0186a0000da0030d4401df00624a704f10061a8405f700927c5)
theorem lynx1HLLHHHLHHHLHRun : lynx1HLLHHHLHHHLHTree.run (check lynx1Rule) lynx1HLLHHHLHHHLHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLHHHLTree : Tree 7 :=
  .fork 5 0x13fb lynx1HLLHHHLHHHLLTree lynx1HLLHHHLHHHLHTree
theorem lynx1HLLHHHLHHHLRun : lynx1HLLHHHLHHHLTree.run (check lynx1Rule) lynx1HLLHHHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHHHLLRun,lynx1HLLHHHLHHHLHRun⟩

def lynx1HLLHHHLHHHHBox : Block 7 := Tree.upper lynx1HLLHHHLHHHBox 3 0xc350
def lynx1HLLHHHLHHHHTree : Tree 7 :=
  (.leaf 3)
theorem lynx1HLLHHHLHHHHRun : lynx1HLLHHHLHHHHTree.run (check lynx1Rule) lynx1HLLHHHLHHHHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx1HLLHHHLHHHLTree lynx1HLLHHHLHHHHTree
theorem lynx1HLLHHHLHHHRun : lynx1HLLHHHLHHHTree.run (check lynx1Rule) lynx1HLLHHHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHHHLRun,lynx1HLLHHHLHHHHRun⟩
def lynx1HLLHHHLHHTree : Tree 7 :=
  .fork 1 0x32af lynx1HLLHHHLHHLTree lynx1HLLHHHLHHHTree
theorem lynx1HLLHHHLHHRun : lynx1HLLHHHLHHTree.run (check lynx1Rule) lynx1HLLHHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHHLRun,lynx1HLLHHHLHHHRun⟩
def lynx1HLLHHHLHTree : Tree 7 :=
  .fork 6 0x4187 lynx1HLLHHHLHLTree lynx1HLLHHHLHHTree
theorem lynx1HLLHHHLHRun : lynx1HLLHHHLHTree.run (check lynx1Rule) lynx1HLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLHLRun,lynx1HLLHHHLHHRun⟩
def lynx1HLLHHHLTree : Tree 7 :=
  .fork 2 0x10c8e lynx1HLLHHHLLTree lynx1HLLHHHLHTree
theorem lynx1HLLHHHLRun : lynx1HLLHHHLTree.run (check lynx1Rule) lynx1HLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLLRun,lynx1HLLHHHLHRun⟩

def lynx1HLLHHHHBox : Block 7 := Tree.upper lynx1HLLHHHBox 6 0x830e

def lynx1HLLHHHHLBox : Block 7 := Tree.lower lynx1HLLHHHHBox 6 0xc495

def lynx1HLLHHHHLLBox : Block 7 := Tree.lower lynx1HLLHHHHLBox 1 0x32af
def lynx1HLLHHHHLLTree : Tree 7 :=
  (Bits.readTree 3 0x1411800000000000000000000000000000017628c3500c350048c00000000000000000000000000000002f53186a0186a00badc40000000000000000797061a8061a803ccf2000000000000000034bc186a0186a00008e010c8e301480061a84023700c3504)
theorem lynx1HLLHHHHLLRun : lynx1HLLHHHHLLTree.run (check lynx1Rule) lynx1HLLHHHHLLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHHLHBox : Block 7 := Tree.upper lynx1HLLHHHHLBox 1 0x32af

def lynx1HLLHHHHLHLBox : Block 7 := Tree.lower lynx1HLLHHHHLHBox 2 0x10c8e
def lynx1HLLHHHHLHLTree : Tree 7 :=
  (Bits.readTree 6 0x1211c00000000000000021aa800000000001055861a8061a802cb600000000000000000000000000000008b7a30d4030d4015da0000000000000001192e00000000000000001a5e0c3500c3500006d0051e8bd520199700000000000000000000000000000001de10c3500c350068720156800000000003a10400000000000000007b6630d4030d40001b40061a8803bc0147a2e04140124f8bb5c0000000000000001202b00000000000000001a5e0c3500c35004271000000000000000165fd000000000000000034bc186a0186a0000db00a3d17010700927c5020d0013fb605750061a84066600c3504)
theorem lynx1HLLHHHHLHLRun : lynx1HLLHHHHLHLTree.run (check lynx1Rule) lynx1HLLHHHHLHLBox = true :=
  by
    decide +kernel

def lynx1HLLHHHHLHHBox : Block 7 := Tree.upper lynx1HLLHHHHLHBox 2 0x10c8e
def lynx1HLLHHHHLHHTree : Tree 7 :=
  (Bits.readTree 6 0x1b8a80000000000000000000000000000001a5e0c3500c35004d560000000000000000000000000000000697830d4030d401e80013e8000000000000000000000000000000058ae30d4030d40162d0027b000000000012bb5800000000000000010db0c3500c3500006d00186a200ef0051e8be4700c3e800000000000000000000000000000019cc8c3500c3500549a0099c0000000000504220000000000000000673230d4030d40001b40061a8803bc0147a2e04140124f8bb9380403800000000000000000000000000000011748c3500c3500494d000000000000000218cc00000000000000001c4e186a0186a0000db0030d4401e100a3d178ba8008140000000000000000000000000000000d16461a8061a8039e50000000000000002b6c600000000000000003459186a0186a0000da0030d4401e000a3d17020c00927c504450013fb608b10061a8409a300c3504)
theorem lynx1HLLHHHHLHHRun : lynx1HLLHHHHLHHTree.run (check lynx1Rule) lynx1HLLHHHHLHHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHHLHTree : Tree 7 :=
  .fork 2 0x10c8e lynx1HLLHHHHLHLTree lynx1HLLHHHHLHHTree
theorem lynx1HLLHHHHLHRun : lynx1HLLHHHHLHTree.run (check lynx1Rule) lynx1HLLHHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHHLHLRun,lynx1HLLHHHHLHHRun⟩
def lynx1HLLHHHHLTree : Tree 7 :=
  .fork 1 0x32af lynx1HLLHHHHLLTree lynx1HLLHHHHLHTree
theorem lynx1HLLHHHHLRun : lynx1HLLHHHHLTree.run (check lynx1Rule) lynx1HLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHHLLRun,lynx1HLLHHHHLHRun⟩

def lynx1HLLHHHHHBox : Block 7 := Tree.upper lynx1HLLHHHHBox 6 0xc495
def lynx1HLLHHHHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx1HLLHHHHHRun : lynx1HLLHHHHHTree.run (check lynx1Rule) lynx1HLLHHHHHBox = true :=
  by
    decide +kernel
def lynx1HLLHHHHTree : Tree 7 :=
  .fork 6 0xc495 lynx1HLLHHHHLTree lynx1HLLHHHHHTree
theorem lynx1HLLHHHHRun : lynx1HLLHHHHTree.run (check lynx1Rule) lynx1HLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHHLRun,lynx1HLLHHHHHRun⟩
def lynx1HLLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx1HLLHHHLTree lynx1HLLHHHHTree
theorem lynx1HLLHHHRun : lynx1HLLHHHTree.run (check lynx1Rule) lynx1HLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHHLRun,lynx1HLLHHHHRun⟩
def lynx1HLLHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx1HLLHHLTree lynx1HLLHHHTree
theorem lynx1HLLHHRun : lynx1HLLHHTree.run (check lynx1Rule) lynx1HLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHHLRun,lynx1HLLHHHRun⟩
def lynx1HLLHTree : Tree 7 :=
  .fork 1 0x21ca lynx1HLLHLTree lynx1HLLHHTree
theorem lynx1HLLHRun : lynx1HLLHTree.run (check lynx1Rule) lynx1HLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLHLRun,lynx1HLLHHRun⟩
def lynx1HLLTree : Tree 7 :=
  .fork 2 0xf424 lynx1HLLLTree lynx1HLLHTree
theorem lynx1HLLRun : lynx1HLLTree.run (check lynx1Rule) lynx1HLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLLRun,lynx1HLLHRun⟩

def lynx1HLHBox : Block 7 := Tree.upper lynx1HLBox 4 0xc350

def lynx1HLHLBox : Block 7 := Tree.lower lynx1HLHBox 1 0x21ca
def lynx1HLHLTree : Tree 7 :=
  (Bits.readTree 6 0x727400000000000000000000007c0000000000030d4030d401fcf200000000000000001072186a0186a00008d00c3504c616800000000000000000000c3500c35007d15f000000000000000005bf186a0186a009625a1389f00000000000058a186a0186a0000900041877d49220000000000000000221830d4030d40118d600000000000032230d4030d401cd4644d34000000000000426461a8061a800023c0186a1004cc01061dc07b80493e140d94030d413be8c3500c3500692fc00000000000000000bb6186a0186a00ee461120e00000000000000030d4030d401cbee851a3c000000000002de061a8061a800023c0186a10051801061debf6080000000000000000dac0c3500c35005e528000000000009398c3500c350067ba6185c2000000000001b58186a0186a00008f0061a840133004187701ee0124f85041b00c3504047e00f424308c800830e7)
theorem lynx1HLHLRun : lynx1HLHLTree.run (check lynx1Rule) lynx1HLHLBox = true :=
  by
    decide +kernel

def lynx1HLHHBox : Block 7 := Tree.upper lynx1HLHBox 1 0x21ca

def lynx1HLHHLBox : Block 7 := Tree.lower lynx1HLHHBox 2 0xf424

def lynx1HLHHLLBox : Block 7 := Tree.lower lynx1HLHHLBox 6 0x830e

def lynx1HLHHLLLBox : Block 7 := Tree.lower lynx1HLHHLLBox 4 0x124f8
def lynx1HLHHLLLTree : Tree 7 :=
  (Bits.readTree 8 0x293e00000000000697830d4030d401c9d8c3500c350064140000000000000004439a00000000000000005ae030d4030d401bd8000000000000000fe3c00000000000000000a81061a8061a800035c00cabc807740186a10090c030d4130c25228000000000000000dbd080000000000000000a66061a8061a80003700186a100438030d4130cb980000000000009fc461a8061a802440000000000000002b99289f538000000000013c78c3500c3500404e000000000000000be708204980000000000036b030d4030d401ed00000000000000004ce1e000000000000000028e4186a0186a00f9980000000000000030fb28a4470000000000014720c3500c3500006c801061b80ef007a12281720009fdb5310000000000000005b7be1b6680000000000034bc186a0186a0000d700dbba304ea0061a84059000c350405c20032af2072e0041877)
theorem lynx1HLHHLLLRun : lynx1HLHHLLLTree.run (check lynx1Rule) lynx1HLHHLLLBox = true :=
  by
    decide +kernel

def lynx1HLHHLLHBox : Block 7 := Tree.upper lynx1HLHHLLBox 4 0x124f8
def lynx1HLHHLLHTree : Tree 7 :=
  (Bits.readTree 4 0x23ef186a0186a00a41800000000000628461a8061a80377800000000000000122bb000000000000000006d0c61a8061a80003600186a13d93000000000000c1d8c3500c3500552f0000000000000005815108e68000000000001b58186a0186a00bf600000000000000069feb14a8f000000000001993186a0186a0000d80032af201df0061a8402820041877042800c3504)
theorem lynx1HLHHLLHRun : lynx1HLHHLLHTree.run (check lynx1Rule) lynx1HLHHLLHBox = true :=
  by
    decide +kernel
def lynx1HLHHLLTree : Tree 7 :=
  .fork 4 0x124f8 lynx1HLHHLLLTree lynx1HLHHLLHTree
theorem lynx1HLHHLLRun : lynx1HLHHLLTree.run (check lynx1Rule) lynx1HLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHLLLRun,lynx1HLHHLLHRun⟩

def lynx1HLHHLHBox : Block 7 := Tree.upper lynx1HLHHLBox 6 0x830e
def lynx1HLHHLHTree : Tree 7 :=
  (Bits.readTree 4 0x614a0000000000000000000000000000000697830d4030d40178000000000000000000000000000000036b030d4030d401d9c00000000000000077b32000000000000000036b030d4030d40001b000c3508038801892afe3000000000000000000000000000000006f3e30d4030d40122c00000000000000020884000000000000000034bc186a0186a0000d90061a8401c900c495701f50124f85041100c3504)
theorem lynx1HLHHLHRun : lynx1HLHHLHTree.run (check lynx1Rule) lynx1HLHHLHBox = true :=
  by
    decide +kernel
def lynx1HLHHLTree : Tree 7 :=
  .fork 6 0x830e lynx1HLHHLLTree lynx1HLHHLHTree
theorem lynx1HLHHLRun : lynx1HLHHLTree.run (check lynx1Rule) lynx1HLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHLLRun,lynx1HLHHLHRun⟩

def lynx1HLHHHBox : Block 7 := Tree.upper lynx1HLHHBox 2 0xf424

def lynx1HLHHHLBox : Block 7 := Tree.lower lynx1HLHHHBox 6 0x830e

def lynx1HLHHHLLBox : Block 7 := Tree.lower lynx1HLHHHLBox 4 0x124f8

def lynx1HLHHHLLLBox : Block 7 := Tree.lower lynx1HLHHHLLBox 6 0x4187

def lynx1HLHHHLLLLBox : Block 7 := Tree.lower lynx1HLHHHLLLBox 3 0xc350

def lynx1HLHHHLLLLLBox : Block 7 := Tree.lower lynx1HLHHHLLLLBox 1 0x32af

def lynx1HLHHHLLLLLLBox : Block 7 := Tree.lower lynx1HLHHHLLLLLBox 3 0x61a8

def lynx1HLHHHLLLLLLLBox : Block 7 := Tree.lower lynx1HLHHHLLLLLLBox 2 0x10c8e
def lynx1HLHHHLLLLLLLTree : Tree 7 :=
  (Bits.readTree 5 0x5a90000000000000001884b0400540000000000052a861a8061a803be40000000000000009bb0a0000000000000000371a30d4030d401e71e000000000000d5e0c3500c350071c400000000000000155dc83b7d0000000000006d6061a8061a800036400c351005fc00830dc0a1003d09177ea000000000000000b5d1c0000000000000000291e30d4030d401862300000000000025c030d4030d401625000000000000000301b40660d8000000000007410c3500c3500006d00186a200c1001061bc3b80000000000000000000016c74000000000007a8c61a8061a8022000000000000000004995a00000000000000001b58186a0186a0000da0030d44c3118000000000001add186a0186a009d6c000000000000000b266e11afc0000000000036b030d4030d40165c000000000000000699b2124fc000000000001b58186a0186a0000d9002a3c201e00030d4402880020c37049300f424507460013fb6)
theorem lynx1HLHHHLLLLLLLRun : lynx1HLHHHLLLLLLLTree.run (check lynx1Rule) lynx1HLHHHLLLLLLLBox = true :=
  by
    decide +kernel

def lynx1HLHHHLLLLLLHBox : Block 7 := Tree.upper lynx1HLHHHLLLLLLBox 2 0x10c8e
def lynx1HLHHHLLLLLLHTree : Tree 7 :=
  (Bits.readTree 4 0x3ac2000000000000000ced361a5dc000000000000fa030d4030d401cda000000000000000ab76200000000000000002f6830d4030d40166a80000000000000030ed4056750000000000007dc0c3500c3500006d001061b80ef007a122c00a000000000000000d5ae818c6c000000000000fa030d4030d4012f400000000000000000000049f2000000000001551186a0186a00c48c000000000000001459980000000000000000404061a8061a800036800c35130c4600000000000050a461a8061a8031780000000000000005c84a0b17b000000000000fd3186a0186a0000da0030d4401820020c37038d00f424504930013fb6)
theorem lynx1HLHHHLLLLLLHRun : lynx1HLHHHLLLLLLHTree.run (check lynx1Rule) lynx1HLHHHLLLLLLHBox = true :=
  by
    decide +kernel
def lynx1HLHHHLLLLLLTree : Tree 7 :=
  .fork 2 0x10c8e lynx1HLHHHLLLLLLLTree lynx1HLHHHLLLLLLHTree
theorem lynx1HLHHHLLLLLLRun : lynx1HLHHHLLLLLLTree.run (check lynx1Rule) lynx1HLHHHLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLLLLLLLRun,lynx1HLHHHLLLLLLHRun⟩

def lynx1HLHHHLLLLLHBox : Block 7 := Tree.upper lynx1HLHHHLLLLLBox 3 0x61a8
def lynx1HLHHHLLLLLHTree : Tree 7 :=
  (.leaf 0xba750000000000019da186a0186a0)
theorem lynx1HLHHHLLLLLHRun : lynx1HLHHHLLLLLHTree.run (check lynx1Rule) lynx1HLHHHLLLLLHBox = true :=
  by
    decide +kernel
def lynx1HLHHHLLLLLTree : Tree 7 :=
  .fork 3 0x61a8 lynx1HLHHHLLLLLLTree lynx1HLHHHLLLLLHTree
theorem lynx1HLHHHLLLLLRun : lynx1HLHHHLLLLLTree.run (check lynx1Rule) lynx1HLHHHLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLLLLLLRun,lynx1HLHHHLLLLLHRun⟩

def lynx1HLHHHLLLLHBox : Block 7 := Tree.upper lynx1HLHHHLLLLBox 1 0x32af
def lynx1HLHHHLLLLHTree : Tree 7 :=
  (Bits.readTree 5 0x185774000000000000000510950566d00000000000177c186a0186a00b3a4000000000000000a76420b6fa00000000000295430d4030d4013c7800000000000000108ec800000000000000006d6061a8061a8035a2000000000000000277e98166f800000000000dac0c3500c3500006d801061b80f1007a122fe070000000000000004899a00000000000000001b8d186a0186a0000db0013fb603f0010c8e304f70061a84)
theorem lynx1HLHHHLLLLHRun : lynx1HLHHHLLLLHTree.run (check lynx1Rule) lynx1HLHHHLLLLHBox = true :=
  by
    decide +kernel
def lynx1HLHHHLLLLTree : Tree 7 :=
  .fork 1 0x32af lynx1HLHHHLLLLLTree lynx1HLHHHLLLLHTree
theorem lynx1HLHHHLLLLRun : lynx1HLHHHLLLLTree.run (check lynx1Rule) lynx1HLHHHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLLLLLRun,lynx1HLHHHLLLLHRun⟩

def lynx1HLHHHLLLHBox : Block 7 := Tree.upper lynx1HLHHHLLLBox 3 0xc350
def lynx1HLHHHLLLHTree : Tree 7 :=
  (.leaf 3)
theorem lynx1HLHHHLLLHRun : lynx1HLHHHLLLHTree.run (check lynx1Rule) lynx1HLHHHLLLHBox = true :=
  by
    decide +kernel
def lynx1HLHHHLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx1HLHHHLLLLTree lynx1HLHHHLLLHTree
theorem lynx1HLHHHLLLRun : lynx1HLHHHLLLTree.run (check lynx1Rule) lynx1HLHHHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLLLLRun,lynx1HLHHHLLLHRun⟩

def lynx1HLHHHLLHBox : Block 7 := Tree.upper lynx1HLHHHLLBox 6 0x4187
def lynx1HLHHHLLHTree : Tree 7 :=
  (Bits.readTree 7 0x885461a8061a8021b1186a0186a009b720000000000000007e0da00000000000000002fca30d4030d4013bd80000000000000023da480000000000000000dac0c3500c3500665e00000000000000065d7e0000000000000000436830d4030d40130b4000000000000000e903c00000000000000006e3461a8061a800036c018929c078403d09174030000000000000001dcda00000000000000000dc68c3500c3500006d8009fdb01f70086471da2e0000000000000009de9c0000000000000000222e30d4030d4019e40000000000000004985200000000000000001b58186a0186a0000d9010c8e301df0032af207000061a84076600c3504)
theorem lynx1HLHHHLLHRun : lynx1HLHHHLLHTree.run (check lynx1Rule) lynx1HLHHHLLHBox = true :=
  by
    decide +kernel
def lynx1HLHHHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx1HLHHHLLLTree lynx1HLHHHLLHTree
theorem lynx1HLHHHLLRun : lynx1HLHHHLLTree.run (check lynx1Rule) lynx1HLHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLLLRun,lynx1HLHHHLLHRun⟩

def lynx1HLHHHLHBox : Block 7 := Tree.upper lynx1HLHHHLBox 4 0x124f8
def lynx1HLHHHLHTree : Tree 7 :=
  (Bits.readTree 3 0x1f4061a8061a803e3c000000000001f4061a8061a802fce000000000000000aa98e000000000000000011e830d4030d40001b200c3509ac68000000000000fa030d4030d4019c600000000000000067d7d0f5ba0000000000007d0186a0186a0000d90061a84017d0041877032200c3504)
theorem lynx1HLHHHLHRun : lynx1HLHHHLHTree.run (check lynx1Rule) lynx1HLHHHLHBox = true :=
  by
    decide +kernel
def lynx1HLHHHLTree : Tree 7 :=
  .fork 4 0x124f8 lynx1HLHHHLLTree lynx1HLHHHLHTree
theorem lynx1HLHHHLRun : lynx1HLHHHLTree.run (check lynx1Rule) lynx1HLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLLRun,lynx1HLHHHLHRun⟩

def lynx1HLHHHHBox : Block 7 := Tree.upper lynx1HLHHHBox 6 0x830e
def lynx1HLHHHHTree : Tree 7 :=
  (Bits.readTree 6 0x17e30000000000000000000000000000000110a8c3500c35004680000000000000000000000000000000221630d4030d4018d700000000000000049196000000000000000008f4186a0186a0000d90061a8401c700c495790880000000000000000000000000000000edd0c3500c35005dc4000000000000000613da0000000000000000353830d4030d401057000000000000000085b000000000000000000798061a8061a800036c043238fd84700000000000000001a9c186a0186a00008e0032af2029b0061a84038c00c495703b80124f8505d700c3504)
theorem lynx1HLHHHHRun : lynx1HLHHHHTree.run (check lynx1Rule) lynx1HLHHHHBox = true :=
  by
    decide +kernel
def lynx1HLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx1HLHHHLTree lynx1HLHHHHTree
theorem lynx1HLHHHRun : lynx1HLHHHTree.run (check lynx1Rule) lynx1HLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHHLRun,lynx1HLHHHHRun⟩
def lynx1HLHHTree : Tree 7 :=
  .fork 2 0xf424 lynx1HLHHLTree lynx1HLHHHTree
theorem lynx1HLHHRun : lynx1HLHHTree.run (check lynx1Rule) lynx1HLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHHLRun,lynx1HLHHHRun⟩
def lynx1HLHTree : Tree 7 :=
  .fork 1 0x21ca lynx1HLHLTree lynx1HLHHTree
theorem lynx1HLHRun : lynx1HLHTree.run (check lynx1Rule) lynx1HLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLHLRun,lynx1HLHHRun⟩
def lynx1HLTree : Tree 7 :=
  .fork 4 0xc350 lynx1HLLTree lynx1HLHTree
theorem lynx1HLRun : lynx1HLTree.run (check lynx1Rule) lynx1HLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLLRun,lynx1HLHRun⟩

def lynx1HHBox : Block 7 := Tree.upper lynx1HBox 2 0x124f8

def lynx1HHLBox : Block 7 := Tree.lower lynx1HHBox 4 0xc350

def lynx1HHLLBox : Block 7 := Tree.lower lynx1HHLBox 1 0x21ca
def lynx1HHLLTree : Tree 7 :=
  (Bits.readTree 6 0x161080000000000000000000008a900000000000c3500c3500705f80000000000000000318461a8061a8000234030d4128a30d4030d401c7b080000000000000000000061a8061a8022b0e447c9c00000000000000061a8061a800024001061defa13000000000000000003e30c3500c3500765c045ab0000000000000000c3500c35006886f11f360000000000007c6186a0186a00008f0061a840147004187702020061a85cc15800000000000000001d0c30d4030d4010df000000000000006430d4030d401b93544619c00000000000386461a8061a800023c0186a1004cc01061deae59800000000000000009f60c3500c35004a578000000000006800c3500c3500629af122ff0000000000013ec186a0186a00008f0061a840133004187701ee0061a8504080155cc307ad00c3504080e00830e7)
theorem lynx1HHLLRun : lynx1HHLLTree.run (check lynx1Rule) lynx1HHLLBox = true :=
  by
    decide +kernel

def lynx1HHLHBox : Block 7 := Tree.upper lynx1HHLBox 1 0x21ca

def lynx1HHLHLBox : Block 7 := Tree.lower lynx1HHLHBox 2 0x155cc

def lynx1HHLHLLBox : Block 7 := Tree.lower lynx1HHLHLBox 4 0x61a8

def lynx1HHLHLLLBox : Block 7 := Tree.lower lynx1HHLHLLBox 6 0x830e

def lynx1HHLHLLLLBox : Block 7 := Tree.lower lynx1HHLHLLLBox 6 0x4187

def lynx1HHLHLLLLLBox : Block 7 := Tree.lower lynx1HHLHLLLLBox 1 0x32af
def lynx1HHLHLLLLLTree : Tree 7 :=
  (Bits.readTree 7 0xc20c96000000000000dac0c3500c35004c4c00000000000000134b2c3937c000000000006c8061a8061a8028d2000000000000000486880000000000000000128c186a0186a00c311800000000000119d186a0186a00a54800000000000000138b3c2d01c000000000004a3061a8061a800036800c3510060800830de5a30000000000000004958d0a91a000000000001b58186a0186a0000da0030d45038e0013fb69414000000000000001054e800000000000000007ba861a8061a802b0e3800000000000dac0c3500c350047f000000000000000094c241794a000000000003dd430d4030d40001b40061a880302004186f6c38000000000000002306804ede0000000000016908c3500c3500006d00186a2ce8c000000000000000000000d2a4000000000008d8461a8061a802fac0000000000000003dd0300000000000000001b58186a0186a0000da0030d44c311800000000000186b186a0186a00bf6000000000000000126dd02bb18000000000006d6061a8061a800036800c3510060800830def1c000000000000000493aa098d0000000000002d70186a0186a0000da0030d4504930013fb6084c013d6230d0b0061a840db200c3504)
theorem lynx1HHLHLLLLLRun : lynx1HHLHLLLLLTree.run (check lynx1Rule) lynx1HHLHLLLLLBox = true :=
  by
    decide +kernel

def lynx1HHLHLLLLHBox : Block 7 := Tree.upper lynx1HHLHLLLLBox 1 0x32af
def lynx1HHLHLLLLHTree : Tree 7 :=
  (Bits.readTree 7 0x1861c580000000000000000e0a9400000000000000006ba061a8061a80272d800000000000000000000000000000000000119c0c3500c35006c97000000000000000333e200000000000000001eaa186a0186a0000db0030d44e1b800000000000000078a5e00000000000000003d5430d4030d40001b6004186f9cb00000000000000015c8180000000000000001a5e0c3500c35006e140000000000000003b3c3000000000000000034bc186a0186a0000db0020c3701e10030d45aa1d00000000000000036e3f00000000000000001eea186a0186a0000dc0013fb605fe013d62307050061a84073700c3504)
theorem lynx1HHLHLLLLHRun : lynx1HHLHLLLLHTree.run (check lynx1Rule) lynx1HHLHLLLLHBox = true :=
  by
    decide +kernel
def lynx1HHLHLLLLTree : Tree 7 :=
  .fork 1 0x32af lynx1HHLHLLLLLTree lynx1HHLHLLLLHTree
theorem lynx1HHLHLLLLRun : lynx1HHLHLLLLTree.run (check lynx1Rule) lynx1HHLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLLLLRun,lynx1HHLHLLLLHRun⟩

def lynx1HHLHLLLHBox : Block 7 := Tree.upper lynx1HHLHLLLBox 6 0x4187

def lynx1HHLHLLLHLBox : Block 7 := Tree.lower lynx1HHLHLLLHBox 1 0x32af
def lynx1HHLHLLLHLTree : Tree 7 :=
  (Bits.readTree 3 0x1d8da000000000004a7c30d4030d4013bc0c3500c350057a8000000000000000f3a4400000000000000006d6061a8061a8028aa0000000000000002d71500000000000000001f2a186a0186a0000da013d62301df0061a84024500c3504)
theorem lynx1HHLHLLLHLRun : lynx1HHLHLLLHLTree.run (check lynx1Rule) lynx1HHLHLLLHLBox = true :=
  by
    decide +kernel

def lynx1HHLHLLLHHBox : Block 7 := Tree.upper lynx1HHLHLLLHBox 1 0x32af
def lynx1HHLHLLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x1864aa30d4030d4015e700000000000000015dc780000000000000000d900c3500c3500730e0000000000000003828e000000000000000036b030d4030d401f1d00000000000000012d0b00000000000000000dac0c3500c3500006d003125380f000186a2f3550000000000000002b9c900000000000000001b20186a0186a0000db0013fb603ed0061a84b9e0160e0000000000000000000000000000000777630d4030d401fad002b400000000000000000000000000000002fd4186a0186a00d464000000000000000654d80000000000000000935861a8061a800036800c35121510000000000000000000000000000000000002f61186a0186a00f3a00000000000000007e7dc0000000000000000844061a8061a800036800c35100780018929f5750000000000000001d570000000000000000034bc186a0186a0000da0030d45af6a000000000000000000000000000000000000488030d4030d401ba180000000000000009437400000000000000007ba861a8061a800036c00c35139890000000000000001893b80000000000000000f750c3500c3500006d8031253f0d800000000000000027bfa000000000000000034bc186a0186a0000db0030d4503f00013fb6090d0061a840a10013d6230e8f00c3504)
theorem lynx1HHLHLLLHHRun : lynx1HHLHLLLHHTree.run (check lynx1Rule) lynx1HHLHLLLHHBox = true :=
  by
    decide +kernel
def lynx1HHLHLLLHTree : Tree 7 :=
  .fork 1 0x32af lynx1HHLHLLLHLTree lynx1HHLHLLLHHTree
theorem lynx1HHLHLLLHRun : lynx1HHLHLLLHTree.run (check lynx1Rule) lynx1HHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLLHLRun,lynx1HHLHLLLHHRun⟩
def lynx1HHLHLLLTree : Tree 7 :=
  .fork 6 0x4187 lynx1HHLHLLLLTree lynx1HHLHLLLHTree
theorem lynx1HHLHLLLRun : lynx1HHLHLLLTree.run (check lynx1Rule) lynx1HHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLLLRun,lynx1HHLHLLLHRun⟩

def lynx1HHLHLLHBox : Block 7 := Tree.upper lynx1HHLHLLBox 6 0x830e

def lynx1HHLHLLHLBox : Block 7 := Tree.lower lynx1HHLHLLHBox 6 0xc495

def lynx1HHLHLLHLLBox : Block 7 := Tree.lower lynx1HHLHLLHLBox 3 0xc350
def lynx1HHLHLLHLLTree : Tree 7 :=
  (Bits.readTree 7 0x192b00000000000000000000000000000002def186a0186a00b6a80000000000000007be3800000000000000006c8061a8061a8000368028f45fa24000df0000000000124b900000000000000001b58186a0186a0000da00a3d1701060030d45f9740000000000000007aa3800000000000000006d6061a8061a803abf00000000000000011d4900000000000000001fa6186a0186a0000da0030d4501e00013fb604440061a84cf600000000000000000000000000000001d158c3500c35006bd80c11800000000000000000000000000000017ea0c3500c35004c6800e2600000000003186e0000000000000000507230d4030d40001b40061a8803bc0147a2f89e0200e00000000001af17000000000000000034bc186a0186a0000d90030d4580f0015900000000000000000000000000000000c0a861a8061a80380200000000000000013ee300000000000000002487186a0186a0000da0030d4401e000a3d17e5a0000000000000000416280000000000000000d2f061a8061a800036800c35140c48004fed819340186a101cf804f588e5d40000000000000000000000000000000a21461a8061a8022cc700000000000000001d41186a0186a00008e0061a84017e0032af2)
theorem lynx1HHLHLLHLLRun : lynx1HHLHLLHLLTree.run (check lynx1Rule) lynx1HHLHLLHLLBox = true :=
  by
    decide +kernel

def lynx1HHLHLLHLHBox : Block 7 := Tree.upper lynx1HHLHLLHLBox 3 0xc350
def lynx1HHLHLLHLHTree : Tree 7 :=
  (.leaf 0x3fe80000000000000000000000000000000253e186a0186a0)
theorem lynx1HHLHLLHLHRun : lynx1HHLHLLHLHTree.run (check lynx1Rule) lynx1HHLHLLHLHBox = true :=
  by
    decide +kernel
def lynx1HHLHLLHLTree : Tree 7 :=
  .fork 3 0xc350 lynx1HHLHLLHLLTree lynx1HHLHLLHLHTree
theorem lynx1HHLHLLHLRun : lynx1HHLHLLHLTree.run (check lynx1Rule) lynx1HHLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLHLLRun,lynx1HHLHLLHLHRun⟩

def lynx1HHLHLLHHBox : Block 7 := Tree.upper lynx1HHLHLLHBox 6 0xc495
def lynx1HHLHLLHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx1HHLHLLHHRun : lynx1HHLHLLHHTree.run (check lynx1Rule) lynx1HHLHLLHHBox = true :=
  by
    decide +kernel
def lynx1HHLHLLHTree : Tree 7 :=
  .fork 6 0xc495 lynx1HHLHLLHLTree lynx1HHLHLLHHTree
theorem lynx1HHLHLLHRun : lynx1HHLHLLHTree.run (check lynx1Rule) lynx1HHLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLHLRun,lynx1HHLHLLHHRun⟩
def lynx1HHLHLLTree : Tree 7 :=
  .fork 6 0x830e lynx1HHLHLLLTree lynx1HHLHLLHTree
theorem lynx1HHLHLLRun : lynx1HHLHLLTree.run (check lynx1Rule) lynx1HHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLLRun,lynx1HHLHLLHRun⟩

def lynx1HHLHLHBox : Block 7 := Tree.upper lynx1HHLHLBox 4 0x61a8

def lynx1HHLHLHLBox : Block 7 := Tree.lower lynx1HHLHLHBox 6 0x830e

def lynx1HHLHLHLLBox : Block 7 := Tree.lower lynx1HHLHLHLBox 3 0xc350

def lynx1HHLHLHLLLBox : Block 7 := Tree.lower lynx1HHLHLHLLBox 6 0x4187

def lynx1HHLHLHLLLLBox : Block 7 := Tree.lower lynx1HHLHLHLLLBox 1 0x32af

def lynx1HHLHLHLLLLLBox : Block 7 := Tree.lower lynx1HHLHLHLLLLBox 3 0x61a8
def lynx1HHLHLHLLLLLTree : Tree 7 :=
  (Bits.readTree 5 0x4e90000000000000000aa556146da000000000000fa030d4030d40107b800000000000000319f1854460000000000000000c3500c350053c6000000000000000a35740000000000000000168830d4030d40186230000000000000fa030d4030d40153d8000000000000002b0b10540b8000000000005720c3500c3500006d00186a200c1001061b814400493e281c70009fdb5b96000000000000000a2dec00000000000000001d7030d4030d4016278000000000000002f4618515e0000000000007400c3500c3500006d001061be98400000000000000124f240000000000000000670c61a8061a8027b50000000000000a9a8c3500c350066d80000000000000014514037f1800000000000670c61a8061a800036400c3510060000830dc0a140249f1705a00000000000000000000052a60000000000026d430d4030d4018400000000000000002747a800000000000000007688c3500c3500006d00186a26188c0000000000009b50c3500c3500618c000000000000000b1f2814766000000000001d3030d4030d40001b40061a880304004186f5090000000000000000000002b24000000000001b58186a0186a00a96c00000000000000115d48000000000000000057b461a8061a800036800c35130c46000000000000556461a8061a803b3b0000000000000004eb9908d280000000000011c0186a0186a0000da0030d4401820020c37038d00927c507460013fb60c03013d623)
theorem lynx1HHLHLHLLLLLRun : lynx1HHLHLHLLLLLTree.run (check lynx1Rule) lynx1HHLHLHLLLLLBox = true :=
  by
    decide +kernel

def lynx1HHLHLHLLLLHBox : Block 7 := Tree.upper lynx1HHLHLHLLLLBox 3 0x61a8
def lynx1HHLHLHLLLLHTree : Tree 7 :=
  (.leaf 0x126f000000000000178c186a0186a0)
theorem lynx1HHLHLHLLLLHRun : lynx1HHLHLHLLLLHTree.run (check lynx1Rule) lynx1HHLHLHLLLLHBox = true :=
  by
    decide +kernel
def lynx1HHLHLHLLLLTree : Tree 7 :=
  .fork 3 0x61a8 lynx1HHLHLHLLLLLTree lynx1HHLHLHLLLLHTree
theorem lynx1HHLHLHLLLLRun : lynx1HHLHLHLLLLTree.run (check lynx1Rule) lynx1HHLHLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLHLLLLLRun,lynx1HHLHLHLLLLHRun⟩

def lynx1HHLHLHLLLHBox : Block 7 := Tree.upper lynx1HHLHLHLLLBox 1 0x32af
def lynx1HHLHLHLLLHTree : Tree 7 :=
  (Bits.readTree 6 0x616a5c000000000000001267680b480000000000001f4061a8061a802dcd800000000000000265f881e72000000000000ae40c3500c3500700e00000000000000000000000000000000000036b030d4030d4017018000000000000000f886800000000000000006d6061a8061a800036c00c35139178000000000000002468600453800000000000cc70c3500c3500006d801061b817400493e2f8650000000000000004439600000000000000001745186a0186a0000db0013fb604f6013d62305fd0061a84)
theorem lynx1HHLHLHLLLHRun : lynx1HHLHLHLLLHTree.run (check lynx1Rule) lynx1HHLHLHLLLHBox = true :=
  by
    decide +kernel
def lynx1HHLHLHLLLTree : Tree 7 :=
  .fork 1 0x32af lynx1HHLHLHLLLLTree lynx1HHLHLHLLLHTree
theorem lynx1HHLHLHLLLRun : lynx1HHLHLHLLLTree.run (check lynx1Rule) lynx1HHLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLHLLLLRun,lynx1HHLHLHLLLHRun⟩

def lynx1HHLHLHLLHBox : Block 7 := Tree.upper lynx1HHLHLHLLBox 6 0x4187
def lynx1HHLHLHLLHTree : Tree 7 :=
  (Bits.readTree 7 0x1a640102a00000000000000000000000000000001b58186a0186a0098340000000000000006e2b20000000000000000241230d4030d40192f8000000000000001d35b80000000000000000b418c3500c350065a6010e60000000000000000000000000000000416030d4030d401ebc80000000000000011af180000000000000000dac0c3500c3500006d00186a277a800000000000000000000000000000000000036b030d4030d4010b88000000000000000b7efc00000000000000006d6061a8061a800036c00c35100784018929c0fb40249f16e1b8000000000000002048e80000000000000000b418c3500c35007f22000000000000000000000000000000000000428c30d4030d40173ec000000000000000c032000000000000000006d6061a8061a800036c00c35138690000000000000001e62880000000000000000ce18c3500c3500006d8031253817400493e281f78009fdb0487009eb11850a8030d426d6061a8061a802aed00000000000000047df800000000000000000ba3186a0186a0081e0c00000000000000002e8a30d4030d4018c680000000000000024ee9800000000000000007840c3500c350076d0000000000000000fb0c0000000000000000067e061a8061a8029cc00000000000000000000000000000000000039ca30d4030d401d500000000000000003fc4f000000000000000019f8186a0186a0000d90030d4401de00624a702e300927c503e90013fb604a4013d62305aa0061a84060f0032af2)
theorem lynx1HHLHLHLLHRun : lynx1HHLHLHLLHTree.run (check lynx1Rule) lynx1HHLHLHLLHBox = true :=
  by
    decide +kernel
def lynx1HHLHLHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx1HHLHLHLLLTree lynx1HHLHLHLLHTree
theorem lynx1HHLHLHLLRun : lynx1HHLHLHLLTree.run (check lynx1Rule) lynx1HHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLHLLLRun,lynx1HHLHLHLLHRun⟩

def lynx1HHLHLHLHBox : Block 7 := Tree.upper lynx1HHLHLHLBox 3 0xc350
def lynx1HHLHLHLHTree : Tree 7 :=
  (.leaf 0x1b58186a0186a0)
theorem lynx1HHLHLHLHRun : lynx1HHLHLHLHTree.run (check lynx1Rule) lynx1HHLHLHLHBox = true :=
  by
    decide +kernel
def lynx1HHLHLHLTree : Tree 7 :=
  .fork 3 0xc350 lynx1HHLHLHLLTree lynx1HHLHLHLHTree
theorem lynx1HHLHLHLRun : lynx1HHLHLHLTree.run (check lynx1Rule) lynx1HHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLHLLRun,lynx1HHLHLHLHRun⟩

def lynx1HHLHLHHBox : Block 7 := Tree.upper lynx1HHLHLHBox 6 0x830e
def lynx1HHLHLHHTree : Tree 7 :=
  (Bits.readTree 9 0x169980000000000000000000000000000000dac0c3500c3500551c000000000000000000000000000000036b030d4030d401886000000000000000133a2800000000000000009718c3500c350068ea0000000000000005ccca00000000000000002e1a30d4030d40001b40147a2f48302aa90000000000000000000000000000000210c186a0186a00d8e8026b40000000000817e000000000000000006d6061a8061a800036800c3510077c028f45c082c0249f1646d8000000000000001733680000000000000000b9a8c3500c35006c3a012ea0000000000000000000000000000000428c30d4030d40106700000000000000007aa8000000000000000006d6061a8061a800036c00c35100784028f45c08340249f140c50004fed819f404f588c1e0c0186a13c94000000000000000000000000000000069ec61a8061a8035e6600000000000000001677186a0186a00008e0061a84017e0032af20a1f00c35040b1100c4957)
theorem lynx1HHLHLHHRun : lynx1HHLHLHHTree.run (check lynx1Rule) lynx1HHLHLHHBox = true :=
  by
    decide +kernel
def lynx1HHLHLHTree : Tree 7 :=
  .fork 6 0x830e lynx1HHLHLHLTree lynx1HHLHLHHTree
theorem lynx1HHLHLHRun : lynx1HHLHLHTree.run (check lynx1Rule) lynx1HHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLHLRun,lynx1HHLHLHHRun⟩
def lynx1HHLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx1HHLHLLTree lynx1HHLHLHTree
theorem lynx1HHLHLRun : lynx1HHLHLTree.run (check lynx1Rule) lynx1HHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLLRun,lynx1HHLHLHRun⟩

def lynx1HHLHHBox : Block 7 := Tree.upper lynx1HHLHBox 2 0x155cc
def lynx1HHLHHTree : Tree 7 :=
  (Bits.readTree 6 0x1bad00000000000000000000000000000000dac0c3500c35005f900000000000000000000000000000000000186a0186a00d538000000000000001bd39800000000000000000000c3500c3500006c8030d4200e400624abde000000000000000000000000000000000564061a8061a803d7c0000000000000003695800000000000000001eba30d4030d40001b200c3508039401892ae03ec00c350a082c0186a09b58186a0186a00c3500c35006788000000000000001130d00000000000000000000061a8061a80003640186a1238e800000000000000030d4030d401ac200000000000000056b860cc62000000000000000186a0186a0000d90061a84017e0041877b880000000000000000000000000000000dac0c3500c350052b4000000000000000594ac00000000000000000fa030d4030d40001b400c3509962400000000000288a30d4030d4016c4c000000000000000f00600a240000000000002d9861a8061a8022eb0000000000000004c2e10a2880000000000007d0186a0186a0000da0032af201e10061a840285004187704780061a85077c00c350407e100830e7)
theorem lynx1HHLHHRun : lynx1HHLHHTree.run (check lynx1Rule) lynx1HHLHHBox = true :=
  by
    decide +kernel
def lynx1HHLHTree : Tree 7 :=
  .fork 2 0x155cc lynx1HHLHLTree lynx1HHLHHTree
theorem lynx1HHLHRun : lynx1HHLHTree.run (check lynx1Rule) lynx1HHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLHLRun,lynx1HHLHHRun⟩
def lynx1HHLTree : Tree 7 :=
  .fork 1 0x21ca lynx1HHLLTree lynx1HHLHTree
theorem lynx1HHLRun : lynx1HHLTree.run (check lynx1Rule) lynx1HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLLRun,lynx1HHLHRun⟩

def lynx1HHHBox : Block 7 := Tree.upper lynx1HHBox 4 0xc350

def lynx1HHHLBox : Block 7 := Tree.lower lynx1HHHBox 6 0x830e

def lynx1HHHLLBox : Block 7 := Tree.lower lynx1HHHLBox 3 0xc350

def lynx1HHHLLLBox : Block 7 := Tree.lower lynx1HHHLLBox 1 0x21ca
def lynx1HHHLLLTree : Tree 7 :=
  (Bits.readTree 4 0x8dc441266f000000000000000186a0186a00952ac1278b000000000000000186a0186a00f18ba00000000000000000fa030d4030d4012f938494e8000000000000000c3500c35007fb3010e20000000000000000186a0186a00008f0061a840149004187702040124f8502c00155cc3)
theorem lynx1HHHLLLRun : lynx1HHHLLLTree.run (check lynx1Rule) lynx1HHHLLLBox = true :=
  by
    decide +kernel

def lynx1HHHLLHBox : Block 7 := Tree.upper lynx1HHHLLBox 1 0x21ca
def lynx1HHHLLHTree : Tree 7 :=
  (Bits.readTree 5 0x8091200000000000000000000186a0186a0080e20000000000000000c3500c35004253d09aaf8000000000000000c3500c350000480030d42009a8020c3bdec00000000000000030d4030d40124e000000000000000b4db60000000000000000000030d4030d40001b000c35090f1c000000000000000186a0186a00a850000000000000006d052107f1000000000000000186a0186a0000d80061a84017d0041877031f0124f859b7000000000000000186a0186a008ff0000000000000006423c00000000000000000000186a0186a0000d80061a8485fd8000000000000000c3500c35005338000000000000003b212884f90000000000000000c3500c3500006c0030d4200be8020c3bfd0186a0186a0099e000000000000000132edc00000000000000001f4061a8061a80003680186a123d3600000000000000030d4030d4018b4c00000000000000154a400039c00000000000000061a8061a8022710000000000000006700b0b7480000000000007d0186a0186a0000da0032af201e10061a840286004187703ef0124f85073c0155cc3)
theorem lynx1HHHLLHRun : lynx1HHHLLHTree.run (check lynx1Rule) lynx1HHHLLHBox = true :=
  by
    decide +kernel
def lynx1HHHLLTree : Tree 7 :=
  .fork 1 0x21ca lynx1HHHLLLTree lynx1HHHLLHTree
theorem lynx1HHHLLRun : lynx1HHHLLTree.run (check lynx1Rule) lynx1HHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHHLLLRun,lynx1HHHLLHRun⟩

def lynx1HHHLHBox : Block 7 := Tree.upper lynx1HHHLBox 3 0xc350
def lynx1HHHLHTree : Tree 7 :=
  (.leaf 0x35e4300000000000000000000186a0186a0)
theorem lynx1HHHLHRun : lynx1HHHLHTree.run (check lynx1Rule) lynx1HHHLHBox = true :=
  by
    decide +kernel
def lynx1HHHLTree : Tree 7 :=
  .fork 3 0xc350 lynx1HHHLLTree lynx1HHHLHTree
theorem lynx1HHHLRun : lynx1HHHLTree.run (check lynx1Rule) lynx1HHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHHLLRun,lynx1HHHLHRun⟩

def lynx1HHHHBox : Block 7 := Tree.upper lynx1HHHBox 6 0x830e
def lynx1HHHHTree : Tree 7 :=
  (Bits.readTree 6 0x20830000000000347ca0000001b4b0000000000186a0186a009170000000000000004d03c00000000000000000000186a0186a008d90000000000000005876600000000000000000000186a0186a0091a00000000000000000000000000000000fa030d4030d4014188000000000000001ebd7800000000000000003e80c3500c3500006d0030d4200e480624ab80fa80927c2817c80aae61cc6dd0000000000000000049e186a0186a00008f0021ca204b800c3504)
theorem lynx1HHHHRun : lynx1HHHHTree.run (check lynx1Rule) lynx1HHHHBox = true :=
  by
    decide +kernel
def lynx1HHHTree : Tree 7 :=
  .fork 6 0x830e lynx1HHHLTree lynx1HHHHTree
theorem lynx1HHHRun : lynx1HHHTree.run (check lynx1Rule) lynx1HHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHHLRun,lynx1HHHHRun⟩
def lynx1HHTree : Tree 7 :=
  .fork 4 0xc350 lynx1HHLTree lynx1HHHTree
theorem lynx1HHRun : lynx1HHTree.run (check lynx1Rule) lynx1HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HHLRun,lynx1HHHRun⟩
def lynx1HTree : Tree 7 :=
  .fork 2 0x124f8 lynx1HLTree lynx1HHTree
theorem lynx1HRun : lynx1HTree.run (check lynx1Rule) lynx1HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1HLRun,lynx1HHRun⟩
def lynx1Tree : Tree 7 :=
  .fork 2 0xc350 lynx1LTree lynx1HTree
theorem lynx1Run : lynx1Tree.run (check lynx1Rule) lynx1Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx1LRun,lynx1HRun⟩

end
end Wren.Lynx
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section

def lynx2Rule : Rule := ⟨0x16184,0x364c,0x17318,0x57e40,0x7724,0x11558,0,0⟩

def lynx2Box : Block 7 := ![(0x19640,0x1adb0),(0,0x4394),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]

def lynx2LBox : Block 7 := Tree.lower lynx2Box 2 0xc350

def lynx2LLBox : Block 7 := Tree.lower lynx2LBox 2 0x61a8

def lynx2LLLBox : Block 7 := Tree.lower lynx2LLBox 2 0x30d4

def lynx2LLLLBox : Block 7 := Tree.lower lynx2LLLBox 2 0x186a

def lynx2LLLLLBox : Block 7 := Tree.lower lynx2LLLLBox 4 0xc350

def lynx2LLLLLLBox : Block 7 := Tree.lower lynx2LLLLLBox 2 0xc35

def lynx2LLLLLLLBox : Block 7 := Tree.lower lynx2LLLLLLBox 2 0x61a
def lynx2LLLLLLLTree : Tree 7 :=
  (Bits.readTree 6 0x603600000000000000000000000000000021e7430d40000001047b900000000008ca490000000a2400000101d0186a000658000c70124f848a3db0000000a240000010f3f186a0005930009000c4957ae3c0000000001a793c000000aac0000004da3061a80015cc003180186a140a9c008728b0100000000001a982c000000000000000474a061a80022f000310030d4139e8900000000000000008e940c35000417078d6a0c7b0000000000011d28186a0010db0008f00c3504014a00830e7)
theorem lynx2LLLLLLLRun : lynx2LLLLLLLTree.run (check lynx2Rule) lynx2LLLLLLLBox = true :=
  by
    decide +kernel

def lynx2LLLLLLHBox : Block 7 := Tree.upper lynx2LLLLLLBox 2 0x61a

def lynx2LLLLLLHLBox : Block 7 := Tree.lower lynx2LLLLLLHBox 6 0x830e
def lynx2LLLLLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x10a83186a000000083220203a030d400000014d7101d0186a0025a70004d0010e5200c60124f84820d5101d0186a0000000e64080e80c3500147f800268008729006380927c2007c8020c3bcda3061a8008c88000f40186a140a18008728a3a501c6ea0796c11d280e37503cb60003d0021ca200a600c3504)
theorem lynx2LLLLLLHLRun : lynx2LLLLLLHLTree.run (check lynx2Rule) lynx2LLLLLLHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLLHHBox : Block 7 := Tree.upper lynx2LLLLLLHBox 6 0x830e

def lynx2LLLLLLHHLBox : Block 7 := Tree.lower lynx2LLLLLLHHBox 3 0xc350
def lynx2LLLLLLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x115ca0996101e490af48000000000000000000000000006ca080e8084d000b1284498000000000000000000000000000e16203a030d40046680018c0021ca53720000000000000000000000000000000874d09b9881853800630030d42443c861a800b24421356186320561e0007a00c3508014c01892afd4e0000000000000000000000000000001368c09a3901ae6000c50061a85046c0021ca2)
theorem lynx2LLLLLLHHLRun : lynx2LLLLLLHHLTree.run (check lynx2Rule) lynx2LLLLLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLLHHHBox : Block 7 := Tree.upper lynx2LLLLLLHHBox 3 0xc350

def lynx2LLLLLLHHHLBox : Block 7 := Tree.lower lynx2LLLLLLHHHBox 1 0x21ca

def lynx2LLLLLLHHHLLBox : Block 7 := Tree.lower lynx2LLLLLLHHHLBox 4 0x61a8
def lynx2LLLLLLHHHLLTree : Tree 7 :=
  (Bits.readTree 3 0x10447a0000000000000000000000000000001368c186a00000008ca000000000000000000000000000000026d182daf8039b60018e0021ca403740249f09368c186a0021f90003d00c4957)
theorem lynx2LLLLLLHHHLLRun : lynx2LLLLLLHHHLLTree.run (check lynx2Rule) lynx2LLLLLLHHHLLBox = true :=
  by
    decide +kernel

def lynx2LLLLLLHHHLHBox : Block 7 := Tree.upper lynx2LLLLLLHHHLBox 4 0x61a8

def lynx2LLLLLLHHHLHLBox : Block 7 := Tree.lower lynx2LLLLLLHHHLHBox 6 0xc495
def lynx2LLLLLLHHHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x41241101d0186a0000000d74101d0186a0024a40004c0010e5200c50124f84)
theorem lynx2LLLLLLHHHLHLRun : lynx2LLLLLLHHHLHLTree.run (check lynx2Rule) lynx2LLLLLLHHHLHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLLHHHLHHBox : Block 7 := Tree.upper lynx2LLLLLLHHHLHBox 6 0xc495

def lynx2LLLLLLHHHLHHLBox : Block 7 := Tree.lower lynx2LLLLLLHHHLHHBox 3 0x124f8
def lynx2LLLLLLHHHLHHLTree : Tree 7 :=
  (Bits.readTree 11 0x1b5900000000000000000000000000061e880e80c3500000005a5d00000000000000000000000000237c101d0186a001bb30bbc4000000000000000000000423e02f04203a030d40050541441800000000030c46000000157540d5504074061a800abe00031c0010e4aa50000000000000000000000000000c4f080e80c3500141d8400007000439200fa010c8e4c5b80cd3880e80c350012ac06188c0000002aea81ba1880e80c3500157c0004800021c94ef4000000000000000000000000001aa1101d0186a00267c000c7010c8e4021000f5ba7b79e0000000000000000000000f6c00000203a0269be03d540018e0155ccb4738000000000000000000000000006b284074061a8008d980031c0055ed81c080021c8a46b000000000000000000000000000cd9080e80c35001448048d60000000000000000000000000019b2101d0186a002890000c7000872201ba00f42449c204074061a8006ecc2de04eda203a030d4003a08000ba0010e45458203a030d40047720009801e8488029e01cab0f0584000000000000000000000000000000474a061a8008e9c0031c0249f16d1b000000000000000000000000000000102f6186a0028af000c60013fb60d3b0010e52)
theorem lynx2LLLLLLHHHLHHLRun : lynx2LLLLLLHHHLHHLTree.run (check lynx2Rule) lynx2LLLLLLHHHLHHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLLHHHLHHHBox : Block 7 := Tree.upper lynx2LLLLLLHHHLHHBox 3 0x124f8
def lynx2LLLLLLHHHLHHHTree : Tree 7 :=
  (.leaf 2)
theorem lynx2LLLLLLHHHLHHHRun : lynx2LLLLLLHHHLHHHTree.run (check lynx2Rule) lynx2LLLLLLHHHLHHHBox = true :=
  by
    decide +kernel
def lynx2LLLLLLHHHLHHTree : Tree 7 :=
  .fork 3 0x124f8 lynx2LLLLLLHHHLHHLTree lynx2LLLLLLHHHLHHHTree
theorem lynx2LLLLLLHHHLHHRun : lynx2LLLLLLHHHLHHTree.run (check lynx2Rule) lynx2LLLLLLHHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLHHHLHHLRun,lynx2LLLLLLHHHLHHHRun⟩
def lynx2LLLLLLHHHLHTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLLLLLHHHLHLTree lynx2LLLLLLHHHLHHTree
theorem lynx2LLLLLLHHHLHRun : lynx2LLLLLLHHHLHTree.run (check lynx2Rule) lynx2LLLLLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLHHHLHLRun,lynx2LLLLLLHHHLHHRun⟩
def lynx2LLLLLLHHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx2LLLLLLHHHLLTree lynx2LLLLLLHHHLHTree
theorem lynx2LLLLLLHHHLRun : lynx2LLLLLLHHHLTree.run (check lynx2Rule) lynx2LLLLLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLHHHLLRun,lynx2LLLLLLHHHLHRun⟩

def lynx2LLLLLLHHHHBox : Block 7 := Tree.upper lynx2LLLLLLHHHBox 1 0x21ca
def lynx2LLLLLLHHHHTree : Tree 7 :=
  (.leaf 0x354e00000000000000000000000000000010f3b186a000000)
theorem lynx2LLLLLLHHHHRun : lynx2LLLLLLHHHHTree.run (check lynx2Rule) lynx2LLLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx2LLLLLLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLLLLLHHHLTree lynx2LLLLLLHHHHTree
theorem lynx2LLLLLLHHHRun : lynx2LLLLLLHHHTree.run (check lynx2Rule) lynx2LLLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLHHHLRun,lynx2LLLLLLHHHHRun⟩
def lynx2LLLLLLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLLLLLHHLTree lynx2LLLLLLHHHTree
theorem lynx2LLLLLLHHRun : lynx2LLLLLLHHTree.run (check lynx2Rule) lynx2LLLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLHHLRun,lynx2LLLLLLHHHRun⟩
def lynx2LLLLLLHTree : Tree 7 :=
  .fork 6 0x830e lynx2LLLLLLHLTree lynx2LLLLLLHHTree
theorem lynx2LLLLLLHRun : lynx2LLLLLLHTree.run (check lynx2Rule) lynx2LLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLHLRun,lynx2LLLLLLHHRun⟩
def lynx2LLLLLLTree : Tree 7 :=
  .fork 2 0x61a lynx2LLLLLLLTree lynx2LLLLLLHTree
theorem lynx2LLLLLLRun : lynx2LLLLLLTree.run (check lynx2Rule) lynx2LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLLRun,lynx2LLLLLLHRun⟩

def lynx2LLLLLHBox : Block 7 := Tree.upper lynx2LLLLLBox 2 0xc35

def lynx2LLLLLHLBox : Block 7 := Tree.lower lynx2LLLLLHBox 6 0x830e
def lynx2LLLLLHLTree : Tree 7 :=
  (Bits.readTree 3 0x10b38186a000000089178c3500237e8001e8010e51470d842d0c16dec2596002ee00000000000000000000000000000026d18075300515c001b200c350b1d281136605d0d0003d0021ca201ab00c3504)
theorem lynx2LLLLLHLRun : lynx2LLLLLHLTree.run (check lynx2Rule) lynx2LLLLLHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLHHBox : Block 7 := Tree.upper lynx2LLLLLHBox 6 0x830e

def lynx2LLLLLHHLBox : Block 7 := Tree.lower lynx2LLLLLHHBox 3 0xc350
def lynx2LLLLLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x1113f0afc803ce30003d00c4957ec1c0000000000000000000000000000004da3011fc40a120003180186a17bce000000000000000000000000000000101d016ca404f790ed68000000000000000000000000000000407405ca6415e6000318004394b20d000000000000000000000000000000101d006e0a04750000c60061a84889f857e401e718001e80624abca080000000000000000000000000000001368c094e5036f5000c70061a8504060021ca2)
theorem lynx2LLLLLHHLRun : lynx2LLLLLHHLTree.run (check lynx2Rule) lynx2LLLLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLHHHBox : Block 7 := Tree.upper lynx2LLLLLHHBox 3 0xc350

def lynx2LLLLLHHHLBox : Block 7 := Tree.lower lynx2LLLLLHHHBox 1 0x21ca

def lynx2LLLLLHHHLLBox : Block 7 := Tree.lower lynx2LLLLLHHHLBox 4 0x61a8
def lynx2LLLLLHHHLLTree : Tree 7 :=
  (Bits.readTree 2 0x20a96a00000000000000000000000000000023a5018b28067c00018e0249f091d28063b9029e80003d00c4957)
theorem lynx2LLLLLHHHLLRun : lynx2LLLLLHHHLLTree.run (check lynx2Rule) lynx2LLLLLHHHLLBox = true :=
  by
    decide +kernel

def lynx2LLLLLHHHLHBox : Block 7 := Tree.upper lynx2LLLLLHHHLBox 4 0x61a8

def lynx2LLLLLHHHLHLBox : Block 7 := Tree.lower lynx2LLLLLHHHLHBox 6 0xc495
def lynx2LLLLLHHHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x8203a02df6e096a2101d016fb704b510003d0010e5200a60124f84)
theorem lynx2LLLLLHHHLHLRun : lynx2LLLLLHHHLHLTree.run (check lynx2Rule) lynx2LLLLLHHHLHLBox = true :=
  by
    decide +kernel

def lynx2LLLLLHHHLHHBox : Block 7 := Tree.upper lynx2LLLLLHHHLHBox 6 0xc495
def lynx2LLLLLHHHLHHTree : Tree 7 :=
  (Bits.readTree 12 0x412d70000000000000000000000000000000407404fba41025c2f058000000000000000000000409009cd880e80c350024e5058850000000000000000000001439013a4101d0186a004aca000c7000cab2b812000000000000000000000000000000203a030d4009f160018e02191c8055a01eb74fa7cc000000000000000000000594c000004074061a80128200031c02ab9970dc00000000000000000000007e580000080e80c3500274b00063800abdb5ad000000000000000000000043900392a101d0186a0059c7000c70008722ae20000000000000000000000000000000203a030d400a0441ffb800000000000000000000000000000080e80c3500c35000063000439100dc807a12274c00000203a030d40091ec10e400f5c04074061a801671c0018c0021c8a22c800000000000000000000000000000080e80ba528271d00063807a12200f00072ac3ed32000000000000000000000000000000115fe0f916038e90e0e8000000000000000000000000000000474a02f8280d1d000318039561c06e40249f1706e000000000000000000000000000000101d01298e03f6c000c60013fb60c7a0010e520d6d0124f84)
theorem lynx2LLLLLHHHLHHRun : lynx2LLLLLHHHLHHTree.run (check lynx2Rule) lynx2LLLLLHHHLHHBox = true :=
  by
    decide +kernel
def lynx2LLLLLHHHLHTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLLLLHHHLHLTree lynx2LLLLLHHHLHHTree
theorem lynx2LLLLLHHHLHRun : lynx2LLLLLHHHLHTree.run (check lynx2Rule) lynx2LLLLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLHHHLHLRun,lynx2LLLLLHHHLHHRun⟩
def lynx2LLLLLHHHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx2LLLLLHHHLLTree lynx2LLLLLHHHLHTree
theorem lynx2LLLLLHHHLRun : lynx2LLLLLHHHLTree.run (check lynx2Rule) lynx2LLLLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLHHHLLRun,lynx2LLLLLHHHLHRun⟩

def lynx2LLLLLHHHHBox : Block 7 := Tree.upper lynx2LLLLLHHHBox 1 0x21ca
def lynx2LLLLLHHHHTree : Tree 7 :=
  (.leaf 0x410000000000000000000000000000000010fd4186a000000)
theorem lynx2LLLLLHHHHRun : lynx2LLLLLHHHHTree.run (check lynx2Rule) lynx2LLLLLHHHHBox = true :=
  by
    decide +kernel
def lynx2LLLLLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLLLLHHHLTree lynx2LLLLLHHHHTree
theorem lynx2LLLLLHHHRun : lynx2LLLLLHHHTree.run (check lynx2Rule) lynx2LLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLHHHLRun,lynx2LLLLLHHHHRun⟩
def lynx2LLLLLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLLLLHHLTree lynx2LLLLLHHHTree
theorem lynx2LLLLLHHRun : lynx2LLLLLHHTree.run (check lynx2Rule) lynx2LLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLHHLRun,lynx2LLLLLHHHRun⟩
def lynx2LLLLLHTree : Tree 7 :=
  .fork 6 0x830e lynx2LLLLLHLTree lynx2LLLLLHHTree
theorem lynx2LLLLLHRun : lynx2LLLLLHTree.run (check lynx2Rule) lynx2LLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLHLRun,lynx2LLLLLHHRun⟩
def lynx2LLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx2LLLLLLTree lynx2LLLLLHTree
theorem lynx2LLLLLRun : lynx2LLLLLTree.run (check lynx2Rule) lynx2LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLLRun,lynx2LLLLLHRun⟩

def lynx2LLLLHBox : Block 7 := Tree.upper lynx2LLLLBox 4 0xc350

def lynx2LLLLHLBox : Block 7 := Tree.lower lynx2LLLLHBox 2 0xc35

def lynx2LLLLHLLBox : Block 7 := Tree.lower lynx2LLLLHLBox 2 0x61a
def lynx2LLLLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x58a4000000000000000000000000030d40203a030d40000001f9a0000000000946be0000002ab0186a0101d0186a00054d000c50021ca28dfa00000000000186a0101d0186a0008480009000c350491ffd0000000000186a011d1b186a00082e09e1790ff8900000186a011d28186a0010db0009000c3504014c00830e7)
theorem lynx2LLLLHLLRun : lynx2LLLLHLLTree.run (check lynx2Rule) lynx2LLLLHLLBox = true :=
  by
    decide +kernel

def lynx2LLLLHLHBox : Block 7 := Tree.upper lynx2LLLLHLBox 2 0x61a

def lynx2LLLLHLHLBox : Block 7 := Tree.lower lynx2LLLLHLHBox 6 0x830e
def lynx2LLLLHLHLTree : Tree 7 :=
  (Bits.readTree 6 0xc350080e80c35000000061a803827061a801b624209ecd00000061a803827061a801fadc001e80493e1002b001061de0c350080e80c35000000061a804074061a800969c00144004394803380493e120c350080e80c35000000061a804074061a800a40000144004394803380493e10040001061dc08b00493e140e04008728b0d3e23a5030d400b9861b7a00000186a00e09c186a0087680c350080e80c3500187e061a804074058de015494001440186a130d40203a030d4006e661869f11a8e186a0068be000510061a8400ce004187701c80124f8502690021ca202e600c3504)
theorem lynx2LLLLHLHLRun : lynx2LLLLHLHLTree.run (check lynx2Rule) lynx2LLLLHLHLBox = true :=
  by
    decide +kernel

def lynx2LLLLHLHHBox : Block 7 := Tree.upper lynx2LLLLHLHBox 6 0x830e

def lynx2LLLLHLHHLBox : Block 7 := Tree.lower lynx2LLLLHLHHBox 3 0xc350
def lynx2LLLLHLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x186a0101d014820034990c3500704e0c35003327857a0000000000000000000000000061a804074058de00672c224b00000000000000000000000001869f101d0186a002334000c60010e52a2000000000000000000000000000c350080e80c350021d185100000000000000000000000000061a804074061a8010e8c00314004394806d80186a130d40203a030d4005948186a0101d01637804185000510061a8400ce00c495704930124f8505100021ca2)
theorem lynx2LLLLHLHHLRun : lynx2LLLLHLHHLTree.run (check lynx2Rule) lynx2LLLLHLHHLBox = true :=
  by
    decide +kernel

def lynx2LLLLHLHHHBox : Block 7 := Tree.upper lynx2LLLLHLHHBox 3 0xc350

def lynx2LLLLHLHHHLBox : Block 7 := Tree.lower lynx2LLLLHLHHHBox 1 0x21ca

def lynx2LLLLHLHHHLLBox : Block 7 := Tree.lower lynx2LLLLHLHHHLBox 4 0x124f8

def lynx2LLLLHLHHHLLLBox : Block 7 := Tree.lower lynx2LLLLHLHHHLLBox 6 0xc495
def lynx2LLLLHLHHHLLLTree : Tree 7 :=
  (Bits.readTree 2 0x830d40203a030d4000000186a0101d0186a0024a4000510010e5200ce0124f84)
theorem lynx2LLLLHLHHHLLLRun : lynx2LLLLHLHHHLLLTree.run (check lynx2Rule) lynx2LLLLHLHHHLLLBox = true :=
  by
    decide +kernel

def lynx2LLLLHLHHHLLHBox : Block 7 := Tree.upper lynx2LLLLHLHHHLLBox 6 0xc495

def lynx2LLLLHLHHHLLHLBox : Block 7 := Tree.lower lynx2LLLLHLHHHLLHBox 3 0x124f8
def lynx2LLLLHLHHHLLHLTree : Tree 7 :=
  (Bits.readTree 11 0xdac4000000000000000000000000061a804074061a80000002e060000000000000000000000a24186a00e09c186a0033140b4b8000000000000000000000000030d40203a0075300240c147a400000000000000000000022f061a804074061a80093d02ef1000000000000000000000108f8c350080e80c35001415051050000000000c311800000055d5186a0101d0186a002af8000c70004392a93e000000000000000000000000030d40203a030d4005076100001c0010e4803e8043239316e30d40203a030d4004ab0186230000000abaa30d40203a030d40055f00012000087253bcc000000000000000000000000061a804074061a80099f00031c0432390084003d6e9c1470036ee968e680000000000000000000000000c350080e80a6ab810a100063800abdb0381000439148d50000000000000000000000000186a0101d0186a002890091aa000000000000000000000000030d40203a030d40051200018e0010e44037401e848986a0101d007a50012ef0b78c350080e80c35000e820002e800439161a804074061a8008ee40014403d0910055c039561c2d7803d0916ccb0000000000000000000000000186a0101d0186a0028ac000c60013fb60d420010e52)
theorem lynx2LLLLHLHHHLLHLRun : lynx2LLLLHLHHHLLHLTree.run (check lynx2Rule) lynx2LLLLHLHHHLLHLBox = true :=
  by
    decide +kernel

def lynx2LLLLHLHHHLLHHBox : Block 7 := Tree.upper lynx2LLLLHLHHHLLHBox 3 0x124f8
def lynx2LLLLHLHHHLLHHTree : Tree 7 :=
  (.leaf 2)
theorem lynx2LLLLHLHHHLLHHRun : lynx2LLLLHLHHHLLHHTree.run (check lynx2Rule) lynx2LLLLHLHHHLLHHBox = true :=
  by
    decide +kernel
def lynx2LLLLHLHHHLLHTree : Tree 7 :=
  .fork 3 0x124f8 lynx2LLLLHLHHHLLHLTree lynx2LLLLHLHHHLLHHTree
theorem lynx2LLLLHLHHHLLHRun : lynx2LLLLHLHHHLLHTree.run (check lynx2Rule) lynx2LLLLHLHHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLHHHLLHLRun,lynx2LLLLHLHHHLLHHRun⟩
def lynx2LLLLHLHHHLLTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLLLHLHHHLLLTree lynx2LLLLHLHHHLLHTree
theorem lynx2LLLLHLHHHLLRun : lynx2LLLLHLHHHLLTree.run (check lynx2Rule) lynx2LLLLHLHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLHHHLLLRun,lynx2LLLLHLHHHLLHRun⟩

def lynx2LLLLHLHHHLHBox : Block 7 := Tree.upper lynx2LLLLHLHHHLBox 4 0x124f8
def lynx2LLLLHLHHHLHTree : Tree 7 :=
  (Bits.readTree 2 0x82a96000000000000000000000144830d401c13830d400c3460018a0249f0986a00e09c186a0065ba0005100c4957)
theorem lynx2LLLLHLHHHLHRun : lynx2LLLLHLHHHLHTree.run (check lynx2Rule) lynx2LLLLHLHHHLHBox = true :=
  by
    decide +kernel
def lynx2LLLLHLHHHLTree : Tree 7 :=
  .fork 4 0x124f8 lynx2LLLLHLHHHLLTree lynx2LLLLHLHHHLHTree
theorem lynx2LLLLHLHHHLRun : lynx2LLLLHLHHHLTree.run (check lynx2Rule) lynx2LLLLHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLHHHLLRun,lynx2LLLLHLHHHLHRun⟩

def lynx2LLLLHLHHHHBox : Block 7 := Tree.upper lynx2LLLLHLHHHBox 1 0x21ca
def lynx2LLLLHLHHHHTree : Tree 7 :=
  (.leaf 0x31420000000000000000000000000186a0101d0186a000000)
theorem lynx2LLLLHLHHHHRun : lynx2LLLLHLHHHHTree.run (check lynx2Rule) lynx2LLLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx2LLLLHLHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLLLHLHHHLTree lynx2LLLLHLHHHHTree
theorem lynx2LLLLHLHHHRun : lynx2LLLLHLHHHTree.run (check lynx2Rule) lynx2LLLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLHHHLRun,lynx2LLLLHLHHHHRun⟩
def lynx2LLLLHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLLLHLHHLTree lynx2LLLLHLHHHTree
theorem lynx2LLLLHLHHRun : lynx2LLLLHLHHTree.run (check lynx2Rule) lynx2LLLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLHHLRun,lynx2LLLLHLHHHRun⟩
def lynx2LLLLHLHTree : Tree 7 :=
  .fork 6 0x830e lynx2LLLLHLHLTree lynx2LLLLHLHHTree
theorem lynx2LLLLHLHRun : lynx2LLLLHLHTree.run (check lynx2Rule) lynx2LLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLHLRun,lynx2LLLLHLHHRun⟩
def lynx2LLLLHLTree : Tree 7 :=
  .fork 2 0x61a lynx2LLLLHLLTree lynx2LLLLHLHTree
theorem lynx2LLLLHLRun : lynx2LLLLHLTree.run (check lynx2Rule) lynx2LLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLLRun,lynx2LLLLHLHRun⟩

def lynx2LLLLHHBox : Block 7 := Tree.upper lynx2LLLLHBox 2 0xc35

def lynx2LLLLHHLBox : Block 7 := Tree.lower lynx2LLLLHHBox 6 0x830e
def lynx2LLLLHHLTree : Tree 7 :=
  (Bits.readTree 2 0xc350080e80c35000000061a804074061a801203c00144008728b0d40203a030d400ecca186a0101d0186a007665000510021ca200ce00c3504)
theorem lynx2LLLLHHLRun : lynx2LLLLHHLTree.run (check lynx2Rule) lynx2LLLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLLLHHHBox : Block 7 := Tree.upper lynx2LLLLHHBox 6 0x830e

def lynx2LLLLHHHLBox : Block 7 := Tree.lower lynx2LLLLHHHBox 3 0xc350
def lynx2LLLLHHHLTree : Tree 7 :=
  (Bits.readTree 5 0x39660000000000000000000000000186a0101d0186a006a430c3500704e0c35003f23076a6000000000000000000000000030d40203a030d400b3b41da980000000000000000000000000c350080e80c35002ced00063000872962ca0000000000000000000000000186a0101d0186a00896c0e0e000000000000000000000000000000203a030d4030d40001860021ca4036c00c350986a0101d01132a04b560005100c495704170124f8504940021ca2)
theorem lynx2LLLLHHHLRun : lynx2LLLLHHHLTree.run (check lynx2Rule) lynx2LLLLHHHLBox = true :=
  by
    decide +kernel

def lynx2LLLLHHHHBox : Block 7 := Tree.upper lynx2LLLLHHHBox 3 0xc350

def lynx2LLLLHHHHLBox : Block 7 := Tree.lower lynx2LLLLHHHHBox 1 0x21ca

def lynx2LLLLHHHHLLBox : Block 7 := Tree.lower lynx2LLLLHHHHLBox 4 0x124f8

def lynx2LLLLHHHHLLLBox : Block 7 := Tree.lower lynx2LLLLHHHHLLBox 6 0xc495
def lynx2LLLLHHHHLLLTree : Tree 7 :=
  (Bits.readTree 2 0x830d40203a030d4009b82186a0101d0186a004dc1000510010e5200ce0124f84)
theorem lynx2LLLLHHHHLLLRun : lynx2LLLLHHHHLLLTree.run (check lynx2Rule) lynx2LLLLHHHHLLLBox = true :=
  by
    decide +kernel

def lynx2LLLLHHHHLLHBox : Block 7 := Tree.upper lynx2LLLLHHHHLLBox 6 0xc495
def lynx2LLLLHHHHLLHTree : Tree 7 :=
  (Bits.readTree 12 0x41393c000000000000000000000000061a804074061a801220031160000000000000000000000699186a00e09c186a004a500a3c800000000000000000000032d230d401f3da30d400a5ae1782c000000000000000000000204861a804074061a80127282c420000000000000000000000a1c8c350080e80c3500256500063800655959f80000000000000000000000000186a0101d0186a004fbf000c7010c8e402ad00f5ba702d900dbba5bb0800000000000000000000020c230d40203a030d4009ede0018e002af6d6b400000000000000000000010e4061a804074061a801671c0031c0021c8a99d80000000000000000000000000c350080e80c3500282007ba8000000000000000000000000030d40203a0226e4218f00018c0010e44037201e84895c186a0101d0186a0049bc0872030d40203a030d400b38e000c60010e4513a4000000000000000000000000061a804074061a80141000031c03d0910077c039561c268803d09170480000000000000000000000000186a0101d0186a0048a9000c60013fb60b860010e520c790124f84)
theorem lynx2LLLLHHHHLLHRun : lynx2LLLLHHHHLLHTree.run (check lynx2Rule) lynx2LLLLHHHHLLHBox = true :=
  by
    decide +kernel
def lynx2LLLLHHHHLLTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLLLHHHHLLLTree lynx2LLLLHHHHLLHTree
theorem lynx2LLLLHHHHLLRun : lynx2LLLLHHHHLLTree.run (check lynx2Rule) lynx2LLLLHHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHHHHLLLRun,lynx2LLLLHHHHLLHRun⟩

def lynx2LLLLHHHHLHBox : Block 7 := Tree.upper lynx2LLLLHHHHLBox 4 0x124f8
def lynx2LLLLHHHHLHTree : Tree 7 :=
  (.leaf 0xf50000000000000000000001c7e1869f0e09c186a007966)
theorem lynx2LLLLHHHHLHRun : lynx2LLLLHHHHLHTree.run (check lynx2Rule) lynx2LLLLHHHHLHBox = true :=
  by
    decide +kernel
def lynx2LLLLHHHHLTree : Tree 7 :=
  .fork 4 0x124f8 lynx2LLLLHHHHLLTree lynx2LLLLHHHHLHTree
theorem lynx2LLLLHHHHLRun : lynx2LLLLHHHHLTree.run (check lynx2Rule) lynx2LLLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHHHHLLRun,lynx2LLLLHHHHLHRun⟩

def lynx2LLLLHHHHHBox : Block 7 := Tree.upper lynx2LLLLHHHHBox 1 0x21ca
def lynx2LLLLHHHHHTree : Tree 7 :=
  (.leaf 0x3be00000000000000000000000000186a0101d0186a000000)
theorem lynx2LLLLHHHHHRun : lynx2LLLLHHHHHTree.run (check lynx2Rule) lynx2LLLLHHHHHBox = true :=
  by
    decide +kernel
def lynx2LLLLHHHHTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLLLHHHHLTree lynx2LLLLHHHHHTree
theorem lynx2LLLLHHHHRun : lynx2LLLLHHHHTree.run (check lynx2Rule) lynx2LLLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHHHHLRun,lynx2LLLLHHHHHRun⟩
def lynx2LLLLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLLLHHHLTree lynx2LLLLHHHHTree
theorem lynx2LLLLHHHRun : lynx2LLLLHHHTree.run (check lynx2Rule) lynx2LLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHHHLRun,lynx2LLLLHHHHRun⟩
def lynx2LLLLHHTree : Tree 7 :=
  .fork 6 0x830e lynx2LLLLHHLTree lynx2LLLLHHHTree
theorem lynx2LLLLHHRun : lynx2LLLLHHTree.run (check lynx2Rule) lynx2LLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHHLRun,lynx2LLLLHHHRun⟩
def lynx2LLLLHTree : Tree 7 :=
  .fork 2 0xc35 lynx2LLLLHLTree lynx2LLLLHHTree
theorem lynx2LLLLHRun : lynx2LLLLHTree.run (check lynx2Rule) lynx2LLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLHLRun,lynx2LLLLHHRun⟩
def lynx2LLLLTree : Tree 7 :=
  .fork 4 0xc350 lynx2LLLLLTree lynx2LLLLHTree
theorem lynx2LLLLRun : lynx2LLLLTree.run (check lynx2Rule) lynx2LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLLRun,lynx2LLLLHRun⟩

def lynx2LLLHBox : Block 7 := Tree.upper lynx2LLLBox 2 0x186a

def lynx2LLLHLBox : Block 7 := Tree.lower lynx2LLLHBox 4 0xc350

def lynx2LLLHLLBox : Block 7 := Tree.lower lynx2LLLHLBox 6 0x830e

def lynx2LLLHLLLBox : Block 7 := Tree.lower lynx2LLLHLLBox 2 0x249f
def lynx2LLLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x407400c48c0ae48203a00b71c0ac5a0007a004394501d0052e2048210818000000000000000000000000000000111550625206252000c40061a8488d400000000000000000001a6be00000000000423742bf202bf200036801061dffc600a400000000000000000000000000000002566c083b20812e001b200c350b01d00c6f5070010003d0021ca203a100c3504)
theorem lynx2LLLHLLLRun : lynx2LLLHLLLTree.run (check lynx2Rule) lynx2LLLHLLLBox = true :=
  by
    decide +kernel

def lynx2LLLHLLHBox : Block 7 := Tree.upper lynx2LLLHLLBox 2 0x249f

def lynx2LLLHLLHLBox : Block 7 := Tree.lower lynx2LLLHLLHBox 1 0x21ca
def lynx2LLLHLLHLTree : Tree 7 :=
  (Bits.readTree 1 0x30f0600000000001eab8137dc137c6101d0180c6180c60003d00c3504)
theorem lynx2LLLHLLHLRun : lynx2LLLHLLHLTree.run (check lynx2Rule) lynx2LLLHLLHLBox = true :=
  by
    decide +kernel

def lynx2LLLHLLHHBox : Block 7 := Tree.upper lynx2LLLHLLHBox 1 0x21ca
def lynx2LLLHLLHHTree : Tree 7 :=
  (Bits.readTree 9 0xd47ae0000000000203a014d1014bea14a1000000000000000000000000000000101d007414073df0819c00000000000203a00ee700ee70104a800000000000000032cb40000000000407401dce01dce00031c0249f1272880000000000000000000208218000000000088b3857e4057e40006d8031253813a80493e2e848000000000000000000006ec480000000000203a01388013880001b40027f6d01d007c3e07c3e0003d0032af288981533000000000000000000000000000000085e3051fe851fe8006c8030d4268cb0000000000000000000071e40000000000010c3d109a0109a0000db004187706e100c350494b26000000000011d2809cb509cb50d89a4000000000023a5010f6610f66187a052630000000000000000e38400000000001127b0767f0767f000d900927c492a2000000000000000000004c974000000000011d280b2080b208000dc00624a79f2608cbe0000000000000000730200000000002483c0cc700cc70001b60061a8b09260000000000000000000086f12000000000023a501388013880001b80027f6d1324000000000011d2807ce707ce7000790032af2912c052d900000000000000000000000000000011d280b12e0b12e000dc0061a84f7ac00000000000000000000828ce000000000011d281037210372000dc0041877074c00c350407f40061a85)
theorem lynx2LLLHLLHHRun : lynx2LLLHLLHHTree.run (check lynx2Rule) lynx2LLLHLLHHBox = true :=
  by
    decide +kernel
def lynx2LLLHLLHTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLLHLLHLTree lynx2LLLHLLHHTree
theorem lynx2LLLHLLHRun : lynx2LLLHLLHTree.run (check lynx2Rule) lynx2LLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLLHLRun,lynx2LLLHLLHHRun⟩
def lynx2LLLHLLTree : Tree 7 :=
  .fork 2 0x249f lynx2LLLHLLLTree lynx2LLLHLLHTree
theorem lynx2LLLHLLRun : lynx2LLLHLLTree.run (check lynx2Rule) lynx2LLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLLLRun,lynx2LLLHLLHRun⟩

def lynx2LLLHLHBox : Block 7 := Tree.upper lynx2LLLHLBox 6 0x830e

def lynx2LLLHLHLBox : Block 7 := Tree.lower lynx2LLLHLHBox 4 0x61a8

def lynx2LLLHLHLLBox : Block 7 := Tree.lower lynx2LLLHLHLBox 2 0x249f
def lynx2LLLHLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x8cfc00000000000000000000000000000023a5007378072a80018e01892af3fc4000000000000000000000000000000474a0260941250c0031c008728acf40000000000000000000000000000000970e02710021d284da100000000000000000000000000000011d280568105681000c70021ca201ba00c3504)
theorem lynx2LLLHLHLLRun : lynx2LLLHLHLLTree.run (check lynx2Rule) lynx2LLLHLHLLBox = true :=
  by
    decide +kernel

def lynx2LLLHLHLHBox : Block 7 := Tree.upper lynx2LLLHLHLBox 2 0x249f
def lynx2LLLHLHLHTree : Tree 7 :=
  (Bits.readTree 9 0xa65b00000000000000000000007d000000101d006ef406e28000c80021ca282c0680000000000000000000000000000008d2982b9082b078560b0000000000000000000000000000001123e0621306213000c70032af201ba0124f848364000000000000000000000000000000203a00d78a0d5c20018e004394405be01892af507c0000000000000000f390000000000044eb818b8818b8837d6000000000000000071c200000000000893d83b3f83b3f8006380493e200dd0051e8bcaf900000000000000001cc080000000000920f0331c0331c0006400186a2d2b8302800000000000000000000000000000008e94034a6834a68006c0009fdb53cb000000000000000000000000000000108cc0718c0718c000c70032af281be80000000000000000000000000000008e940589705897000648030d4202e300624abcae200000000000000000000000000000011d280d6d80d6d8000c70021ca206e500c3504)
theorem lynx2LLLHLHLHRun : lynx2LLLHLHLHTree.run (check lynx2Rule) lynx2LLLHLHLHBox = true :=
  by
    decide +kernel
def lynx2LLLHLHLTree : Tree 7 :=
  .fork 2 0x249f lynx2LLLHLHLLTree lynx2LLLHLHLHTree
theorem lynx2LLLHLHLRun : lynx2LLLHLHLTree.run (check lynx2Rule) lynx2LLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHLLRun,lynx2LLLHLHLHRun⟩

def lynx2LLLHLHHBox : Block 7 := Tree.upper lynx2LLLHLHBox 4 0x61a8

def lynx2LLLHLHHLBox : Block 7 := Tree.lower lynx2LLLHLHHBox 2 0x249f

def lynx2LLLHLHHLLBox : Block 7 := Tree.lower lynx2LLLHLHHLBox 3 0xc350
def lynx2LLLHLHHLLTree : Tree 7 :=
  (Bits.readTree 3 0x3fd8000000000000000000000000000000203a00ea600979e18fd00000000000000000000000000000008171830d4030d4000630030d4200db80624abe3780000000000000000000000000000000ff4009c40064c20d50000000000000000000000000000000f6370516c050db000c000c495701b30021ca2)
theorem lynx2LLLHLHHLLRun : lynx2LLLHLHHLLTree.run (check lynx2Rule) lynx2LLLHLHHLLBox = true :=
  by
    decide +kernel

def lynx2LLLHLHHLHBox : Block 7 := Tree.upper lynx2LLLHLHHLBox 3 0xc350
def lynx2LLLHLHHLHTree : Tree 7 :=
  (Bits.readTree 9 0x83a240000000000000000000000000000000f7b7075bc0488f000c60124f8400f800c4957827b78000000000000000000000000000000769802f6b0231f85b0f000000000000000000000036100000101d01482007327000c70019572a060000000000000000000000000000000203a030a280f7500018e01e8488055a01cab0f80140000000000000000000003d380a6d04074061a8020b600031c004394bf3a000000000000000000000004c80000080e805e8802dab860c1000000000000000000000b13400000101d00c3500c350000c70010e5201ba00927c5dafe000000000000000000000000000000203a02c6f00ed2413ac40000000000000000000000000091584074061a80208080031c004394806e8004fed81e600493e120fb1a0a8f4051160003c0124f84006e00c495708640021ca2)
theorem lynx2LLLHLHHLHRun : lynx2LLLHLHHLHTree.run (check lynx2Rule) lynx2LLLHLHHLHBox = true :=
  by
    decide +kernel
def lynx2LLLHLHHLTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLLHLHHLLTree lynx2LLLHLHHLHTree
theorem lynx2LLLHLHHLRun : lynx2LLLHLHHLTree.run (check lynx2Rule) lynx2LLLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHHLLRun,lynx2LLLHLHHLHRun⟩

def lynx2LLLHLHHHBox : Block 7 := Tree.upper lynx2LLLHLHHBox 2 0x249f

def lynx2LLLHLHHHLBox : Block 7 := Tree.lower lynx2LLLHLHHHBox 6 0xc495

def lynx2LLLHLHHHLLBox : Block 7 := Tree.lower lynx2LLLHLHHHLBox 1 0x21ca
def lynx2LLLHLHHHLLTree : Tree 7 :=
  (Bits.readTree 2 0x20b1740000000000000000000000000000003ca681d6381d604003180493e1391e000000000000000000000000000000101d01753217532000c600c3504)
theorem lynx2LLLHLHHHLLRun : lynx2LLLHLHHHLLTree.run (check lynx2Rule) lynx2LLLHLHHHLLBox = true :=
  by
    decide +kernel

def lynx2LLLHLHHHLHBox : Block 7 := Tree.upper lynx2LLLHLHHHLBox 1 0x21ca

def lynx2LLLHLHHHLHLBox : Block 7 := Tree.lower lynx2LLLHLHHHLHBox 1 0x32af
def lynx2LLLHLHHHLHLTree : Tree 7 :=
  (Bits.readTree 6 0x4149340000000000000000000000000000003a5a81a09819d8820408000000000000000000000000000000744a04e20038d100063807a1227f0303890838418001e0051e8b811100927c24103680000000000000000000000000000004074019620193fc0031c0493e1003e40249f160c3080000000000000000000000000000003d21c1999419718003180493e1003e0004fedbcf60000000000000000000000000000000feff07cc607c1309b7e000000000000000000000000000000203a00e6920e6920018e0124f8b189c00000000000000000000000000000040740210c0210c00031c004feda3fc000000000000000000000000000000109fa0effb0effb000c60061a84039e00c3504)
theorem lynx2LLLHLHHHLHLRun : lynx2LLLHLHHHLHLTree.run (check lynx2Rule) lynx2LLLHLHHHLHLBox = true :=
  by
    decide +kernel

def lynx2LLLHLHHHLHHBox : Block 7 := Tree.upper lynx2LLLHLHHHLHBox 1 0x32af
def lynx2LLLHLHHHLHHTree : Tree 7 :=
  (Bits.readTree 6 0x290e800000000000000000000000000000080e802f1b82ec5052ca0000000000000000000000000000000f5ae09c4007e470e618000000000000000000000000000000203a0168f8168f80018e00c35091d4400000000000000000000000000000040740199ec197642d19800000000000000044f00000000000080e803b9c03b9c0006380493e200dd0051e8bc64c800000000000000000000000000000085e3051fe851fe800640030d42016d00493e2d6f2000000000000000000000000000000101d00738a0733e0d72e05f02000000000000000000000000000000101d00d4710d471000dc0061a8401cf0013fb606bb00c3504)
theorem lynx2LLLHLHHHLHHRun : lynx2LLLHLHHHLHHTree.run (check lynx2Rule) lynx2LLLHLHHHLHHBox = true :=
  by
    decide +kernel
def lynx2LLLHLHHHLHTree : Tree 7 :=
  .fork 1 0x32af lynx2LLLHLHHHLHLTree lynx2LLLHLHHHLHHTree
theorem lynx2LLLHLHHHLHRun : lynx2LLLHLHHHLHTree.run (check lynx2Rule) lynx2LLLHLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHHHLHLRun,lynx2LLLHLHHHLHHRun⟩
def lynx2LLLHLHHHLTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLLHLHHHLLTree lynx2LLLHLHHHLHTree
theorem lynx2LLLHLHHHLRun : lynx2LLLHLHHHLTree.run (check lynx2Rule) lynx2LLLHLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHHHLLRun,lynx2LLLHLHHHLHRun⟩

def lynx2LLLHLHHHHBox : Block 7 := Tree.upper lynx2LLLHLHHHBox 6 0xc495
def lynx2LLLHLHHHHTree : Tree 7 :=
  (Bits.readTree 9 0x106f620000000000000000000000000000000e09c0707506fc60bd300000000000000000000006ee6000001c1381434611f380018e0032ae5736c0000000000000000000000000000003b48c203a8200b80031c03d09100ab4039561fd3e000000000000000000000029600000080e803a98039c40006380493e2eba60000000000000000000000000000000fb210bbce089b4000c70013fb68e4e000000000000000000001d514000001c13830d4030d400018e0021ca40b640249f080bc80043945d672800000000000000000000000000000080e80ba990ba99052680000000000000000000000000000003827061a8061a8000314004394babde0000000000000000000000000000000fd4c186a0186a0000ca0061a8402b10021ca202dd00c3504)
theorem lynx2LLLHLHHHHRun : lynx2LLLHLHHHHTree.run (check lynx2Rule) lynx2LLLHLHHHHBox = true :=
  by
    decide +kernel
def lynx2LLLHLHHHTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLLHLHHHLTree lynx2LLLHLHHHHTree
theorem lynx2LLLHLHHHRun : lynx2LLLHLHHHTree.run (check lynx2Rule) lynx2LLLHLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHHHLRun,lynx2LLLHLHHHHRun⟩
def lynx2LLLHLHHTree : Tree 7 :=
  .fork 2 0x249f lynx2LLLHLHHLTree lynx2LLLHLHHHTree
theorem lynx2LLLHLHHRun : lynx2LLLHLHHTree.run (check lynx2Rule) lynx2LLLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHHLRun,lynx2LLLHLHHHRun⟩
def lynx2LLLHLHTree : Tree 7 :=
  .fork 4 0x61a8 lynx2LLLHLHLTree lynx2LLLHLHHTree
theorem lynx2LLLHLHRun : lynx2LLLHLHTree.run (check lynx2Rule) lynx2LLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLHLRun,lynx2LLLHLHHRun⟩
def lynx2LLLHLTree : Tree 7 :=
  .fork 6 0x830e lynx2LLLHLLTree lynx2LLLHLHTree
theorem lynx2LLLHLRun : lynx2LLLHLTree.run (check lynx2Rule) lynx2LLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLLRun,lynx2LLLHLHRun⟩

def lynx2LLLHHBox : Block 7 := Tree.upper lynx2LLLHBox 4 0xc350

def lynx2LLLHHLBox : Block 7 := Tree.lower lynx2LLLHHBox 6 0x830e
def lynx2LLLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x61a803827061a802704c30d401c13830d4013826000a2004394561300000186a00b5a4186a00d8240c3500704e0c35005ba90690a05c9c000000000000000000000000030d3e203a030d4021138001b400c35097e30e0000030d3a203a02bc762bc76000f800830ee03fe0249f0b86a00f80d186a00ac5d000510021ca2031d00c3504)
theorem lynx2LLLHHLRun : lynx2LLLHHLTree.run (check lynx2Rule) lynx2LLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLLHHHBox : Block 7 := Tree.upper lynx2LLLHHBox 6 0x830e

def lynx2LLLHHHLBox : Block 7 := Tree.lower lynx2LLLHHHBox 3 0xc350
def lynx2LLLHHHLTree : Tree 7 :=
  (Bits.readTree 5 0x888000000000000000000000000061a7c2d69061a802a18037d2000000000000000000000000030d401c13830d40151cc1ca30000000000000000000000000186a00e09c186a009fd2000c50032af2f94a000000000000000000000000030d3e203a030d40211380018e00c3508055201892ae05aa0249f0b86a00b5a4186a00adc40885c0000000000000000000000000186a00e09c186a009c130e0880000000000000000000000000c3500704e0b31b0b30b000628008729460a6000000000000000000000000000000203a030d4030d400019400c3509fda0000000000000000000000000186a00e09c186a009c130a66000000000000000000000000000000101d0186a0186a0000c40061a8401b500c495704900124f85050d0021ca2)
theorem lynx2LLLHHHLRun : lynx2LLLHHHLTree.run (check lynx2Rule) lynx2LLLHHHLBox = true :=
  by
    decide +kernel

def lynx2LLLHHHHBox : Block 7 := Tree.upper lynx2LLLHHHBox 3 0xc350

def lynx2LLLHHHHLBox : Block 7 := Tree.lower lynx2LLLHHHHBox 4 0x124f8

def lynx2LLLHHHHLLBox : Block 7 := Tree.lower lynx2LLLHHHHLBox 6 0xc495
def lynx2LLLHHHHLLTree : Tree 7 :=
  (Bits.readTree 8 0x106ce6000000000000000000000000030d3e1c13830d401216e0018c0249f09063030d401c13830d40135e8186a00e09c186a0087830c3500704e0c350043c180028800cab94738000000000000000000000000030d401c13830d40125b2186a00e09c186a008fe2000510019572014300f4244c3500704e0c35004aef800288051e8b815d007a122d768000000000000000000000000030d401c13830d40128be0018c0027f6d09a186a0101d0186a00a010000610010e5204c30124f8404f50021ca2)
theorem lynx2LLLHHHHLLRun : lynx2LLLHHHHLLTree.run (check lynx2Rule) lynx2LLLHHHHLLBox = true :=
  by
    decide +kernel

def lynx2LLLHHHHLHBox : Block 7 := Tree.upper lynx2LLLHHHHLBox 6 0xc495
def lynx2LLLHHHHLHTree : Tree 7 :=
  (Bits.readTree 9 0x209694000000000000000000000063030d401c13830d40135e81f7a4000000000000000000000000061a803827061a8029354261a80000000000000000000000000c3500704e0c3500390a8578a00000000000000000000002dd186a00f332186a007b4f000c7001957201ba00249f39a7e000000000000000000000000030d401c13830d4011fc4134fc000000000000000000000000061a803827061a8023f880031c00655c806e803d0910124c039561c12fc03d0916bad00000000000000000000000000c3500704e0c35004928000638009fdb603e00000000000000000000011011869f101d0186a00a035000c70010e5207980124f8407ca0021ca2)
theorem lynx2LLLHHHHLHRun : lynx2LLLHHHHLHTree.run (check lynx2Rule) lynx2LLLHHHHLHBox = true :=
  by
    decide +kernel
def lynx2LLLHHHHLTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLLHHHHLLTree lynx2LLLHHHHLHTree
theorem lynx2LLLHHHHLRun : lynx2LLLHHHHLTree.run (check lynx2Rule) lynx2LLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHHHHLLRun,lynx2LLLHHHHLHRun⟩

def lynx2LLLHHHHHBox : Block 7 := Tree.upper lynx2LLLHHHHBox 4 0x124f8
def lynx2LLLHHHHHTree : Tree 7 :=
  (Bits.readTree 1 0x1c96000000000000000000000000030d4016b4830d40000001efb1869f0b5a4186a00a217000610021ca2)
theorem lynx2LLLHHHHHRun : lynx2LLLHHHHHTree.run (check lynx2Rule) lynx2LLLHHHHHBox = true :=
  by
    decide +kernel
def lynx2LLLHHHHTree : Tree 7 :=
  .fork 4 0x124f8 lynx2LLLHHHHLTree lynx2LLLHHHHHTree
theorem lynx2LLLHHHHRun : lynx2LLLHHHHTree.run (check lynx2Rule) lynx2LLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHHHHLRun,lynx2LLLHHHHHRun⟩
def lynx2LLLHHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLLHHHLTree lynx2LLLHHHHTree
theorem lynx2LLLHHHRun : lynx2LLLHHHTree.run (check lynx2Rule) lynx2LLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHHHLRun,lynx2LLLHHHHRun⟩
def lynx2LLLHHTree : Tree 7 :=
  .fork 6 0x830e lynx2LLLHHLTree lynx2LLLHHHTree
theorem lynx2LLLHHRun : lynx2LLLHHTree.run (check lynx2Rule) lynx2LLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHHLRun,lynx2LLLHHHRun⟩
def lynx2LLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx2LLLHLTree lynx2LLLHHTree
theorem lynx2LLLHRun : lynx2LLLHTree.run (check lynx2Rule) lynx2LLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLHLRun,lynx2LLLHHRun⟩
def lynx2LLLTree : Tree 7 :=
  .fork 2 0x186a lynx2LLLLTree lynx2LLLHTree
theorem lynx2LLLRun : lynx2LLLTree.run (check lynx2Rule) lynx2LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLLRun,lynx2LLLHRun⟩

def lynx2LLHBox : Block 7 := Tree.upper lynx2LLBox 2 0x30d4

def lynx2LLHLBox : Block 7 := Tree.lower lynx2LLHBox 4 0xc350

def lynx2LLHLLBox : Block 7 := Tree.lower lynx2LLHLBox 6 0x830e

def lynx2LLHLLLBox : Block 7 := Tree.lower lynx2LLHLLBox 2 0x493e

def lynx2LLHLLLLBox : Block 7 := Tree.lower lynx2LLHLLLBox 2 0x3d09

def lynx2LLHLLLLLBox : Block 7 := Tree.lower lynx2LLHLLLLBox 1 0x21ca
def lynx2LLHLLLLLTree : Tree 7 :=
  (.leaf 0xa117300000000000f28a186a0186a0)
theorem lynx2LLHLLLLLRun : lynx2LLHLLLLLTree.run (check lynx2Rule) lynx2LLHLLLLLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHBox : Block 7 := Tree.upper lynx2LLHLLLLBox 1 0x21ca

def lynx2LLHLLLLHLBox : Block 7 := Tree.lower lynx2LLHLLLLHBox 4 0x61a8

def lynx2LLHLLLLHLLBox : Block 7 := Tree.lower lynx2LLHLLLLHLBox 3 0xc350

def lynx2LLHLLLLHLLLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLBox 6 0x4187
def lynx2LLHLLLLHLLLTree : Tree 7 :=
  (.leaf 0x153ba0000000000000000000083075000000000011d2814cee14cee)
theorem lynx2LLHLLLLHLLLRun : lynx2LLHLLLLHLLLTree.run (check lynx2Rule) lynx2LLHLLLLHLLLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLBox 6 0x4187

def lynx2LLHLLLLHLLHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHBox 1 0x32af
def lynx2LLHLLLLHLLHLTree : Tree 7 :=
  (.leaf 0x4dc480000000000101d00d6d80d6d8)
theorem lynx2LLHLLLLHLLHLRun : lynx2LLHLLLLHLLHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHBox 1 0x32af

def lynx2LLHLLLLHLLHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHHBox 5 0x13fb
def lynx2LLHLLLLHLLHHLTree : Tree 7 :=
  (.leaf 0xf91f0000000000000000000055ecb000000000011d280ea600ea60)
theorem lynx2LLHLLLLHLLHHLRun : lynx2LLHLLLLHLLHHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHHBox 5 0x13fb

def lynx2LLHLLLLHLLHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHHHBox 4 0x30d4
def lynx2LLHLLLLHLLHHHLTree : Tree 7 :=
  (Bits.readTree 8 0x32e0000000000000006188c000000000008e9405c2105c21045830aad80000000000000002be55000000000011d280b8420b8420d46a0769f00000000000000000000000000000011d280c9170c917000dc007a124830e8000000000000000000027afc800000000008e9406b6c06b6c0006e8039563dd630a5c40000000000000002fc71000000000011d8a0afc80afc8000db00186a58720800000000000000000001cea6000000000008e94061a8061a80006e800abdb474a03029030290000f400ec84815940249f12674400000000000000000000b59ea000000000023a501d4c01d4c0001ba00c494f0efd0619a00000000000000000000000000000011d280daf70daf7000dd0061a84)
theorem lynx2LLHLLLLHLLHHHLRun : lynx2LLHLLLLHLLHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHHHBox 4 0x30d4

def lynx2LLHLLLLHLLHHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHHHHBox 6 0x624a
def lynx2LLHLLLLHLLHHHHLTree : Tree 7 :=
  (.leaf 0xe89b000000000000000000005f6f8000000000011d28109a0109a0)
theorem lynx2LLHLLLLHLLHHHHLRun : lynx2LLHLLLLHLLHHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHHHHBox 6 0x624a

def lynx2LLHLLLLHLLHHHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHHHHHBox 1 0x3b21
def lynx2LLHLLLLHLLHHHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x83a9c0000000000226281adb01adb01111711d2811d280003d0061a84)
theorem lynx2LLHLLLLHLLHHHHHLRun : lynx2LLHLLLLHLLHHHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHHHHHBox 1 0x3b21

def lynx2LLHLLLLHLLHHHHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHHHHHHBox 5 0x157b
def lynx2LLHLLLLHLLHHHHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x1acd200000000000000000000aaa54000000000022b301d4c01d4c015a070000000000000000000000000000000000011d280fe2b0fe2b000dd0061a84)
theorem lynx2LLHLLLLHLLHHHHHHLRun : lynx2LLHLLLLHLLHHHHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHHHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHHHHHHBox 5 0x157b

def lynx2LLHLLLLHLLHHHHHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHLLHHHHHHHBox 4 0x493e
def lynx2LLHLLLLHLLHHHHHHHLTree : Tree 7 :=
  (Bits.readTree 6 0x18595e181440000000000000007b8da00000000002298e1adb01adb01c6380eb1a00000000000000000000000000000023a501cb301cb30001b800f424803c40124f8916d30756f00000000000000000000000000000011d28109a0109a0000dd0061a84c21bc0a5be0000000000000002e969000000000011d280b32f0b32f0c07e06cb300000000000000000000000000000011d280c5980c598000dc007a12401e200927c4db4a0669d00000000000000000000000000000011d280d95d0d95d000dc0061a84031c0036ee38df4a000000000023a501adb01adb011d280ebb50ebb50003d0061a8400e4003f5a2d51500000000000000000000491e9000000000011d280d6d80d6d8000dc0072ac7)
theorem lynx2LLHLLLLHLLHHHHHHHLRun : lynx2LLHLLLLHLLHHHHHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHLLHHHHHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHLLHHHHHHHBox 4 0x493e
def lynx2LLHLLLLHLLHHHHHHHHTree : Tree 7 :=
  (Bits.readTree 6 0x615a82d4a4000000000000000fb028000000000042680351fc351fc2b1f818c2000000000000000000000000000000042aa835b6035b600037001e8490077c0249f13c49c1a6000000000000000000000000000000004549c4268042680003700186a130b4a841a38000000000000001192b00000000000854c8522c0522c04e458305e8000000000000000000000000000000890a061a8061a80006e003d09200f080493e266b2830a200000000000000000000000000000008b5087260072600006e0030d42018d801b771e188c00000000000830705fc505fc5040a7600000000002057c15fb815fb8000f40124f89162d109a0109a00003d0061a84018b003f5a2c62400000000000000000000441d20000000000112b30d6d80d6d8000dc0072ac7)
theorem lynx2LLHLLLLHLLHHHHHHHHRun : lynx2LLHLLLLHLLHHHHHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLLLLHLLHHHHHHHTree : Tree 7 :=
  .fork 4 0x493e lynx2LLHLLLLHLLHHHHHHHLTree lynx2LLHLLLLHLLHHHHHHHHTree
theorem lynx2LLHLLLLHLLHHHHHHHRun : lynx2LLHLLLLHLLHHHHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHHHHHHHLRun,lynx2LLHLLLLHLLHHHHHHHHRun⟩
def lynx2LLHLLLLHLLHHHHHHTree : Tree 7 :=
  .fork 5 0x157b lynx2LLHLLLLHLLHHHHHHLTree lynx2LLHLLLLHLLHHHHHHHTree
theorem lynx2LLHLLLLHLLHHHHHHRun : lynx2LLHLLLLHLLHHHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHHHHHHLRun,lynx2LLHLLLLHLLHHHHHHHRun⟩
def lynx2LLHLLLLHLLHHHHHTree : Tree 7 :=
  .fork 1 0x3b21 lynx2LLHLLLLHLLHHHHHLTree lynx2LLHLLLLHLLHHHHHHTree
theorem lynx2LLHLLLLHLLHHHHHRun : lynx2LLHLLLLHLLHHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHHHHHLRun,lynx2LLHLLLLHLLHHHHHHRun⟩
def lynx2LLHLLLLHLLHHHHTree : Tree 7 :=
  .fork 6 0x624a lynx2LLHLLLLHLLHHHHLTree lynx2LLHLLLLHLLHHHHHTree
theorem lynx2LLHLLLLHLLHHHHRun : lynx2LLHLLLLHLLHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHHHHLRun,lynx2LLHLLLLHLLHHHHHRun⟩
def lynx2LLHLLLLHLLHHHTree : Tree 7 :=
  .fork 4 0x30d4 lynx2LLHLLLLHLLHHHLTree lynx2LLHLLLLHLLHHHHTree
theorem lynx2LLHLLLLHLLHHHRun : lynx2LLHLLLLHLLHHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHHHLRun,lynx2LLHLLLLHLLHHHHRun⟩
def lynx2LLHLLLLHLLHHTree : Tree 7 :=
  .fork 5 0x13fb lynx2LLHLLLLHLLHHLTree lynx2LLHLLLLHLLHHHTree
theorem lynx2LLHLLLLHLLHHRun : lynx2LLHLLLLHLLHHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHHLRun,lynx2LLHLLLLHLLHHHRun⟩
def lynx2LLHLLLLHLLHTree : Tree 7 :=
  .fork 1 0x32af lynx2LLHLLLLHLLHLTree lynx2LLHLLLLHLLHHTree
theorem lynx2LLHLLLLHLLHRun : lynx2LLHLLLLHLLHTree.run (check lynx2Rule) lynx2LLHLLLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLHLRun,lynx2LLHLLLLHLLHHRun⟩
def lynx2LLHLLLLHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx2LLHLLLLHLLLTree lynx2LLHLLLLHLLHTree
theorem lynx2LLHLLLLHLLRun : lynx2LLHLLLLHLLTree.run (check lynx2Rule) lynx2LLHLLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLLRun,lynx2LLHLLLLHLLHRun⟩

def lynx2LLHLLLLHLHBox : Block 7 := Tree.upper lynx2LLHLLLLHLBox 3 0xc350
def lynx2LLHLLLLHLHTree : Tree 7 :=
  (.leaf 0xc3118000000000011d280e4270e427)
theorem lynx2LLHLLLLHLHRun : lynx2LLHLLLLHLHTree.run (check lynx2Rule) lynx2LLHLLLLHLHBox = true :=
  by
    decide +kernel
def lynx2LLHLLLLHLTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLHLLLLHLLTree lynx2LLHLLLLHLHTree
theorem lynx2LLHLLLLHLRun : lynx2LLHLLLLHLTree.run (check lynx2Rule) lynx2LLHLLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLLRun,lynx2LLHLLLLHLHRun⟩

def lynx2LLHLLLLHHBox : Block 7 := Tree.upper lynx2LLHLLLLHBox 4 0x61a8

def lynx2LLHLLLLHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHHBox 6 0x4187
def lynx2LLHLLLLHHLTree : Tree 7 :=
  (Bits.readTree 1 0x30e6ae000000000000000000007b4da0000000000101d01770017700000dc00c3504)
theorem lynx2LLHLLLLHHLRun : lynx2LLHLLLLHHLTree.run (check lynx2Rule) lynx2LLHLLLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHHBox 6 0x4187

def lynx2LLHLLLLHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHHHBox 1 0x32af
def lynx2LLHLLLLHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x53d430000000000080e808e9408e940433270000000000101d00ecaf0ecaf0007b00c3504)
theorem lynx2LLHLLLLHHHLRun : lynx2LLHLLLLHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHHHBox 1 0x32af

def lynx2LLHLLLLHHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHHHHBox 5 0x13fb
def lynx2LLHLLLLHHHHLTree : Tree 7 :=
  (Bits.readTree 1 0x30d3e3000000000000000000007bafe0000000000101d013f9013f90000dc00c3504)
theorem lynx2LLHLLLLHHHHLRun : lynx2LLHLLLLHHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHHHHBox 5 0x13fb

def lynx2LLHLLLLHHHHHLBox : Block 7 := Tree.lower lynx2LLHLLLLHHHHHBox 4 0x927c
def lynx2LLHLLLLHHHHHLTree : Tree 7 :=
  (Bits.readTree 10 0x612d0f60000000000203a019c1819c18183e0d4f0000000000000000469b00000000000203a017f9a17f9a001b00124f89b4600aff8000000000000000000000000000000203a02134021340001b800c3509862300000000000203a01cb001cb0017360974b000000000000000391fe0000000000101d00d6d80d6d8000d900927c4937840000000000101d00b0b50b0b508d530000000000000002addb0000000000101d00afc80afc80f9ac0b100000000000000000000000000000000203a0171b8171b8001b600f42495c1800000000000000000000839440000000000203a019ff419ff4001b800e558e05ae0124f8806fe006ddc7aaa00af52000000000000000000000000000000203a01d4c01d4c0001b800c35080c6800f424b4f14000000000000000000008b26c0000000000203a01c4161c4161628200000000000000000000000000000000000101d0109a0109a0000dd0061a8401e500157b69da720000000000203a01d4c01d4c0101d011d2811d280003d0061a8400e4003b212c45000000000000000000000714290000000000101d0136db136db000dc00624a70d1100c3504)
theorem lynx2LLHLLLLHHHHHLRun : lynx2LLHLLLLHHHHHLTree.run (check lynx2Rule) lynx2LLHLLLLHHHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLLHHHHHHBox : Block 7 := Tree.upper lynx2LLHLLLLHHHHHBox 4 0x927c
def lynx2LLHLLLLHHHHHHTree : Tree 7 :=
  (Bits.readTree 4 0x309be2000000000000f59b0ea600ea60081e00000000000000004c85c0000000000203a019b5619b560018e0124f89b4a60000000000000000000100bd20000000000203a02c6f02c6f0001b800c494f04c005365000000000000000000000000000000101d01482014820000dd0061a84038000c3504)
theorem lynx2LLHLLLLHHHHHHRun : lynx2LLHLLLLHHHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHHHHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLLLLHHHHHTree : Tree 7 :=
  .fork 4 0x927c lynx2LLHLLLLHHHHHLTree lynx2LLHLLLLHHHHHHTree
theorem lynx2LLHLLLLHHHHHRun : lynx2LLHLLLLHHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHHHHHLRun,lynx2LLHLLLLHHHHHHRun⟩
def lynx2LLHLLLLHHHHTree : Tree 7 :=
  .fork 5 0x13fb lynx2LLHLLLLHHHHLTree lynx2LLHLLLLHHHHHTree
theorem lynx2LLHLLLLHHHHRun : lynx2LLHLLLLHHHHTree.run (check lynx2Rule) lynx2LLHLLLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHHHHLRun,lynx2LLHLLLLHHHHHRun⟩
def lynx2LLHLLLLHHHTree : Tree 7 :=
  .fork 1 0x32af lynx2LLHLLLLHHHLTree lynx2LLHLLLLHHHHTree
theorem lynx2LLHLLLLHHHRun : lynx2LLHLLLLHHHTree.run (check lynx2Rule) lynx2LLHLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHHHLRun,lynx2LLHLLLLHHHHRun⟩
def lynx2LLHLLLLHHTree : Tree 7 :=
  .fork 6 0x4187 lynx2LLHLLLLHHLTree lynx2LLHLLLLHHHTree
theorem lynx2LLHLLLLHHRun : lynx2LLHLLLLHHTree.run (check lynx2Rule) lynx2LLHLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHHLRun,lynx2LLHLLLLHHHRun⟩
def lynx2LLHLLLLHTree : Tree 7 :=
  .fork 4 0x61a8 lynx2LLHLLLLHLTree lynx2LLHLLLLHHTree
theorem lynx2LLHLLLLHRun : lynx2LLHLLLLHTree.run (check lynx2Rule) lynx2LLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLHLRun,lynx2LLHLLLLHHRun⟩
def lynx2LLHLLLLTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLHLLLLLTree lynx2LLHLLLLHTree
theorem lynx2LLHLLLLRun : lynx2LLHLLLLTree.run (check lynx2Rule) lynx2LLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLLRun,lynx2LLHLLLLHRun⟩

def lynx2LLHLLLHBox : Block 7 := Tree.upper lynx2LLHLLLBox 2 0x3d09

def lynx2LLHLLLHLBox : Block 7 := Tree.lower lynx2LLHLLLHBox 1 0x21ca
def lynx2LLHLLLHLTree : Tree 7 :=
  (.leaf 0x7408600000000000e09c186a0186a0)
theorem lynx2LLHLLLHLRun : lynx2LLHLLLHLTree.run (check lynx2Rule) lynx2LLHLLLHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLHHBox : Block 7 := Tree.upper lynx2LLHLLLHBox 1 0x21ca

def lynx2LLHLLLHHLBox : Block 7 := Tree.lower lynx2LLHLLLHHBox 4 0x61a8
def lynx2LLHLLLHHLTree : Tree 7 :=
  (Bits.readTree 12 0x6188c000000000008e940870f8870f86188c0000000000081fd8753007530051b035b1c00000000000000149eb0000000000040740437684376824ef000000000000000000000a79860000000000203a023a5023a50001ba00e558f7bc83393c0000000000000012631800000000004547442680426800036c0124f96c64c00000000000000000000bc1ea0000000000207d4246cc246cc001ba002af6d046111d2811d280003d003b212045b00927c4a4ac0000000000000000000032d72800000000008cb78a4e28a4e28006e8031253ca92c18c6800000000000000000000000000000044f804c2c04c2c0003740186a1302a8000000000000006188c000000000008e940795c0795c055bf0ec1d00000000000000052a10000000000011d28109a0109a0000db00927c4d5e60000000000000000000036e7b800000000008e940a4100a4100006e8031253d9a041cfd4000000000000000000000000000000474a0474a0474a0003740186a100f8000c3517323000000000000000000000ffc76000000000022cac2c6f02c6f0001ba0027f6d169f00000000000203a02dc022dc02000f800655e59be1000000000000000000007f9500000000000115a5186a0186a0000dd00418770ddb00c3504)
theorem lynx2LLHLLLHHLRun : lynx2LLHLLLHHLTree.run (check lynx2Rule) lynx2LLHLLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLLLHHHBox : Block 7 := Tree.upper lynx2LLHLLLHHBox 4 0x61a8
def lynx2LLHLLLHHHTree : Tree 7 :=
  (Bits.readTree 6 0x18623000000000001c138262fa262fa18ac6000000000000000b1ee600000000001c1382c6f02c6f019fe0a9fa0000000000000004dbeb0000000000101d01212312123000d900927c5b4c4800000000000000000003a6738000000000080e80c3500c3500006e8009fdb77db60000000000101d0186a0186a00007b0032af2cb30058ff000000000000000000000000000000101d01637816378000dc0061a84c53a000000000000000000006bf6b000000000010190186a0186a0000dc0041877058d00c3504)
theorem lynx2LLHLLLHHHRun : lynx2LLHLLLHHHTree.run (check lynx2Rule) lynx2LLHLLLHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLLLHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx2LLHLLLHHLTree lynx2LLHLLLHHHTree
theorem lynx2LLHLLLHHRun : lynx2LLHLLLHHTree.run (check lynx2Rule) lynx2LLHLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLHHLRun,lynx2LLHLLLHHHRun⟩
def lynx2LLHLLLHTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLHLLLHLTree lynx2LLHLLLHHTree
theorem lynx2LLHLLLHRun : lynx2LLHLLLHTree.run (check lynx2Rule) lynx2LLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLHLRun,lynx2LLHLLLHHRun⟩
def lynx2LLHLLLTree : Tree 7 :=
  .fork 2 0x3d09 lynx2LLHLLLLTree lynx2LLHLLLHTree
theorem lynx2LLHLLLRun : lynx2LLHLLLTree.run (check lynx2Rule) lynx2LLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLLRun,lynx2LLHLLLHRun⟩

def lynx2LLHLLHBox : Block 7 := Tree.upper lynx2LLHLLBox 2 0x493e
def lynx2LLHLLHTree : Tree 7 :=
  (Bits.readTree 5 0x30c4600000000000382705bb885bb8824138418e80000000000000032d1600000000000704e0c3500c3500006d8061a826188c000000000008b490a1528a152845ea1ec04000000000000000cd32e0000000000209582c6f02c6f014fb907d2a000000000000000000000000000000111ff186a0186a0000dd0061a84b4c2800000000000000000003074a0000000000080e80c3500c3500006e8020c3b81760061a8201ca0030d42c61a900000000000c258186a0186a00007b0021ca2)
theorem lynx2LLHLLHRun : lynx2LLHLLHTree.run (check lynx2Rule) lynx2LLHLLHBox = true :=
  by
    decide +kernel
def lynx2LLHLLTree : Tree 7 :=
  .fork 2 0x493e lynx2LLHLLLTree lynx2LLHLLHTree
theorem lynx2LLHLLRun : lynx2LLHLLTree.run (check lynx2Rule) lynx2LLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLLRun,lynx2LLHLLHRun⟩

def lynx2LLHLHBox : Block 7 := Tree.upper lynx2LLHLBox 6 0x830e

def lynx2LLHLHLBox : Block 7 := Tree.lower lynx2LLHLHBox 2 0x493e

def lynx2LLHLHLLBox : Block 7 := Tree.lower lynx2LLHLHLBox 4 0x61a8

def lynx2LLHLHLLLBox : Block 7 := Tree.lower lynx2LLHLHLLBox 2 0x3d09

def lynx2LLHLHLLLLBox : Block 7 := Tree.lower lynx2LLHLHLLLBox 6 0xc495

def lynx2LLHLHLLLLLBox : Block 7 := Tree.lower lynx2LLHLHLLLLBox 1 0x21ca
def lynx2LLHLHLLLLLTree : Tree 7 :=
  (.leaf 0xb14300000101d0109a0109a0)
theorem lynx2LLHLHLLLLLRun : lynx2LLHLHLLLLLTree.run (check lynx2Rule) lynx2LLHLHLLLLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHBox : Block 7 := Tree.upper lynx2LLHLHLLLLBox 1 0x21ca

def lynx2LLHLHLLLLHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHBox 1 0x32af
def lynx2LLHLHLLLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x4168460000000000000002abb80000000000203a013db413db4146ca000000000004113c2710027100390680000000000000008c380000000000080e804e2004e2000063807a12200b70051e8be6b40000000000000001c51e000000000008e94057d0057d00006400186a2cc4400000000000000016941000000000008392057e4057e4000640009fdb022500927c25266000000000000000000000000000000101d00a9930a993000c700c3504)
theorem lynx2LLHLHLLLLHLRun : lynx2LLHLHLLLLHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHBox 1 0x32af

def lynx2LLHLHLLLLHHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHBox 5 0x13fb
def lynx2LLHLHLLLLHHLTree : Tree 7 :=
  (Bits.readTree 2 0x34982000000000000001862300000000000203a014fe614fe61bfec00000000000000081b96000000000023a501adb01adb01108d0729300000000000000000000000000000011d28105fd105fd000dd0061a8401d100c3504)
theorem lynx2LLHLHLLLLHHLRun : lynx2LLHLHLLLLHHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHBox 5 0x13fb

def lynx2LLHLHLLLLHHHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHBox 4 0x30d4
def lynx2LLHLHLLLLHHHLTree : Tree 7 :=
  (Bits.readTree 5 0xf5c30000000000000004c1f7000000000011d280afa00afa00d6040000000000000003f1e8000000000011d280b5620b5620ed2f0000000000000003003e000000000011d280b8420b84208d9600000000000000000000000000000023a5018148181480018e007642403760124f88055e0147a2f709600000000000000000000000000000011d280daf70daf7000c90061a8403d000c3504)
theorem lynx2LLHLHLLLLHHHLRun : lynx2LLHLHLLLLHHHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHBox 4 0x30d4

def lynx2LLHLHLLLLHHHHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHHBox 6 0xa3d1

def lynx2LLHLHLLLLHHHHLLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHHLBox 1 0x3b21
def lynx2LLHLHLLLLHHHHLLTree : Tree 7 :=
  (Bits.readTree 8 0xc2aa00000000000000038d380000000000109a00afab0afab0a2ac000000000000000210c80000000000109a00aae70aae70d377000000000000000000000000000000101d00a6040a604000c800aae6489730000000000000000000000000000000846d061cb061cb0006480493e25eb480000000000000016a6c000000000008787056fd056fd046264000000000000000000000000000000441882bf202bf200032402ab992a6c600000000000000000000000000000023a501955219552001920124f88056400927cb7d60000000000000000410ce000000000021edc15f9015f9000190002af6d5d7a0000000000000006e1840000000000203a019856198561f8b8000000000000000000000000000000830487530075300006300493e254fe0000000000000000a4d10000000000101d008977089770801000000000000000000000000000000020e48165e8165e80018e0124f880374006ddc759ef0000000000101d00a0370a037000790036e8296ea00000000000000029006000000000010ecb0afc80afc808a5a00000000000000000000000000000023a5019552195520018e0124f88037600927cb99ec0000000000000008219c000000000043db82bf202bf200031c0055ed81c7c024dbde8fb000000000000000000000000000000111d411d2811d28000c60061a840ec000c3504)
theorem lynx2LLHLHLLLLHHHHLLRun : lynx2LLHLHLLLLHHHHLLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHHHLHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHHLBox 1 0x3b21

def lynx2LLHLHLLLLHHHHLHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHHLHBox 3 0xc350

def lynx2LLHLHLLLLHHHHLHLLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHHLHLBox 5 0x157b
def lynx2LLHLHLLLLHHHHLHLLTree : Tree 7 :=
  (Bits.readTree 2 0x1ca880000000000000009dcca0000000000211da185641856413d20bf9000000000000000037c65000000000011d280d42b0d42b000d900927c4ec9306d7500000000000000000000000000000011d280fe2b0fe2b000dc0061a84)
theorem lynx2LLHLHLLLLHHHHLHLLRun : lynx2LLHLHLLLLHHHHLHLLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHHHLHLHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHHLHLBox 5 0x157b

def lynx2LLHLHLLLLHHHHLHLHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHHLHLHBox 4 0x493e
def lynx2LLHLHLLLLHHHHLHLHLTree : Tree 7 :=
  (Bits.readTree 6 0x36cac0000000000000011d29c000000000044f9033988339883b544000000000000000f71b400000000004531c35b6035b602d1a000000000000000000000000000000023a501d2301d2300019200f4248037a0124f898c4200000000000000000000000000000011d28109a0109a0000c90061a84c0e700000000000000039b7e000000000011d280b32f0b32f0c77a0000000000000002e969000000000011d280b32f0b32f0969900000000000000000000000000000008e94062cc062cc00064803d09200de80493e25079c000000000000000000000000000000474a03657436574003240186a100e9800dbb8ed988000000000000000d98840000000000429e83179c3179c23048000000000000000000000000000000853d062f3862f38006380493e25cc800000000000000000000000000000023a5023a5023a500018c00c35095b7400000000000000060dc8000000000023a5015f9015f90126a0000000000000000000000000000000474a02dc102dc100031c0249f12f4200000000000000000000000000000011d280ea600ea60000c60061a8402ad0036ee30586003f5a20d2a00936f7)
theorem lynx2LLHLHLLLLHHHHLHLHLRun : lynx2LLHLHLLLLHHHHLHLHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHHHLHLHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHHLHLHBox 4 0x493e

def lynx2LLHLHLLLLHHHHLHLHHLBox : Block 7 := Tree.lower lynx2LLHLHLLLLHHHHLHLHHBox 6 0x936f
def lynx2LLHLHLLLLHHHHLHLHHLTree : Tree 7 :=
  (Bits.readTree 8 0x19748000000000000000826420000000000209e8186a0186a019b900000000000000007d64a0000000000213401adb01adb015a8e0000000000000000000000000000001099b0e3d50e3d5000c9007a12401bd00927c4ad5380000000000000000000000000000008a93884d0084d0000648030d425a6f0000000000000001aea70000000000083e30530d8530d84cee0000000000000001192b00000000000854c8522c0522c07ea40000000000000000000000000000000890a061a8061a800064003d09200de00493e24db5c00000000000000000000000000000045f543a9803a980003240186a100e9400dbb8e9df8000000000000000bec8c0000000000413d030d4030d40227a8000000000000000000000000000000827a061a8061a80006380493e2598e0000000000000000000000000000002294c26160261600018c00c3509d951000000000000000c311800000000001047c098f6098f609a1900000000000000029c590000000000101d00a5020a50209ca00000000000000002a1850000000000107a70a3580a358000c80055735fbb00000000000000003c154000000000020bd013880138800018e0343f032e5a00000000000000054980000000000020942146861468600190002c76c07460155cc916a000000000000000000000000000000041f182986c2986c0031c0249f12d830000000000000000000000000000001167a109a0109a0000c60061a84067d0036ee30956003f5a2)
theorem lynx2LLHLHLLLLHHHHLHLHHLRun : lynx2LLHLHLLLLHHHHLHLHHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLHHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLLLLHHHHLHLHHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHHLHLHHBox 6 0x936f
def lynx2LLHLHLLLLHHHHLHLHHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx2LLHLHLLLLHHHHLHLHHHRun : lynx2LLHLHLLLLHHHHLHLHHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLLLLHHHHLHLHHTree : Tree 7 :=
  .fork 6 0x936f lynx2LLHLHLLLLHHHHLHLHHLTree lynx2LLHLHLLLLHHHHLHLHHHTree
theorem lynx2LLHLHLLLLHHHHLHLHHRun : lynx2LLHLHLLLLHHHHLHLHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHHLHLHHLRun,lynx2LLHLHLLLLHHHHLHLHHHRun⟩
def lynx2LLHLHLLLLHHHHLHLHTree : Tree 7 :=
  .fork 4 0x493e lynx2LLHLHLLLLHHHHLHLHLTree lynx2LLHLHLLLLHHHHLHLHHTree
theorem lynx2LLHLHLLLLHHHHLHLHRun : lynx2LLHLHLLLLHHHHLHLHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHHLHLHLRun,lynx2LLHLHLLLLHHHHLHLHHRun⟩
def lynx2LLHLHLLLLHHHHLHLTree : Tree 7 :=
  .fork 5 0x157b lynx2LLHLHLLLLHHHHLHLLTree lynx2LLHLHLLLLHHHHLHLHTree
theorem lynx2LLHLHLLLLHHHHLHLRun : lynx2LLHLHLLLLHHHHLHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHHLHLLRun,lynx2LLHLHLLLLHHHHLHLHRun⟩

def lynx2LLHLHLLLLHHHHLHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHHLHBox 3 0xc350
def lynx2LLHLHLLLLHHHHLHHTree : Tree 7 :=
  (.leaf 0x1ee34000000000000000c311800000000001041e0926909269)
theorem lynx2LLHLHLLLLHHHHLHHRun : lynx2LLHLHLLLLHHHHLHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLLLLHHHHLHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLHLHLLLLHHHHLHLTree lynx2LLHLHLLLLHHHHLHHTree
theorem lynx2LLHLHLLLLHHHHLHRun : lynx2LLHLHLLLLHHHHLHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHHLHLRun,lynx2LLHLHLLLLHHHHLHHRun⟩
def lynx2LLHLHLLLLHHHHLTree : Tree 7 :=
  .fork 1 0x3b21 lynx2LLHLHLLLLHHHHLLTree lynx2LLHLHLLLLHHHHLHTree
theorem lynx2LLHLHLLLLHHHHLRun : lynx2LLHLHLLLLHHHHLTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHHLLRun,lynx2LLHLHLLLLHHHHLHRun⟩

def lynx2LLHLHLLLLHHHHHBox : Block 7 := Tree.upper lynx2LLHLHLLLLHHHHBox 6 0xa3d1
def lynx2LLHLHLLLLHHHHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx2LLHLHLLLLHHHHHRun : lynx2LLHLHLLLLHHHHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLLLLHHHHTree : Tree 7 :=
  .fork 6 0xa3d1 lynx2LLHLHLLLLHHHHLTree lynx2LLHLHLLLLHHHHHTree
theorem lynx2LLHLHLLLLHHHHRun : lynx2LLHLHLLLLHHHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHHLRun,lynx2LLHLHLLLLHHHHHRun⟩
def lynx2LLHLHLLLLHHHTree : Tree 7 :=
  .fork 4 0x30d4 lynx2LLHLHLLLLHHHLTree lynx2LLHLHLLLLHHHHTree
theorem lynx2LLHLHLLLLHHHRun : lynx2LLHLHLLLLHHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHHLRun,lynx2LLHLHLLLLHHHHRun⟩
def lynx2LLHLHLLLLHHTree : Tree 7 :=
  .fork 5 0x13fb lynx2LLHLHLLLLHHLTree lynx2LLHLHLLLLHHHTree
theorem lynx2LLHLHLLLLHHRun : lynx2LLHLHLLLLHHTree.run (check lynx2Rule) lynx2LLHLHLLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHHLRun,lynx2LLHLHLLLLHHHRun⟩
def lynx2LLHLHLLLLHTree : Tree 7 :=
  .fork 1 0x32af lynx2LLHLHLLLLHLTree lynx2LLHLHLLLLHHTree
theorem lynx2LLHLHLLLLHRun : lynx2LLHLHLLLLHTree.run (check lynx2Rule) lynx2LLHLHLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLHLRun,lynx2LLHLHLLLLHHRun⟩
def lynx2LLHLHLLLLTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLHLHLLLLLTree lynx2LLHLHLLLLHTree
theorem lynx2LLHLHLLLLRun : lynx2LLHLHLLLLTree.run (check lynx2Rule) lynx2LLHLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLLRun,lynx2LLHLHLLLLHRun⟩

def lynx2LLHLHLLLHBox : Block 7 := Tree.upper lynx2LLHLHLLLBox 6 0xc495
def lynx2LLHLHLLLHTree : Tree 7 :=
  (Bits.readTree 2 0x17cd600000000000000000000051ba00000080e8084d0084d0000650010e514bd9b00000000000000000000000000000011d28186a0186a0000cb00c3504)
theorem lynx2LLHLHLLLHRun : lynx2LLHLHLLLHTree.run (check lynx2Rule) lynx2LLHLHLLLHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLLLTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLHLHLLLLTree lynx2LLHLHLLLHTree
theorem lynx2LLHLHLLLRun : lynx2LLHLHLLLTree.run (check lynx2Rule) lynx2LLHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLLRun,lynx2LLHLHLLLHRun⟩

def lynx2LLHLHLLHBox : Block 7 := Tree.upper lynx2LLHLHLLBox 2 0x3d09
def lynx2LLHLHLLHTree : Tree 7 :=
  (Bits.readTree 10 0x20a780000000000000000000008fd080000080e80c3500c35004129020000000000000006882a0000000000101d00ea600ea600c2f4000000000000000373e70000000000101d00ea600ea60000c80032af201bd0124f84aa640000000000000000000035124000004074061a8061a800031800872880b84031255ffb9400000000000000000000000000000011d28186a0186a0082f08000000000000002b7eb8000000000084d0084d0084d007cb4800000000000000268550000000000084d0084d0084d0041960000000000000000000000000000001046111d2811d28000c7003b21201bb00927c402b000a3d17e27c80000000000000000000000000000008cc10a4100a410000648030d424e350000000000000001b652c0000000000474a042554425542baae000000000000000a5420000000000023a502134021340001920124f88037c0147a2f06f380000000000000000000000000000008e940985809858000650030d42017000186a2c7de2528e000000000000000c5350000000000022a662616026160001b40027f6d3f58000000000000000000000000000000407404c2c04c2c00031c00cabcaa99000000000000000000000000000000101d0186a0186a0000c60021ca209c800c49570abe00c3504)
theorem lynx2LLHLHLLHRun : lynx2LLHLHLLHTree.run (check lynx2Rule) lynx2LLHLHLLHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLLTree : Tree 7 :=
  .fork 2 0x3d09 lynx2LLHLHLLLTree lynx2LLHLHLLHTree
theorem lynx2LLHLHLLRun : lynx2LLHLHLLTree.run (check lynx2Rule) lynx2LLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLLRun,lynx2LLHLHLLHRun⟩

def lynx2LLHLHLHBox : Block 7 := Tree.upper lynx2LLHLHLBox 4 0x61a8

def lynx2LLHLHLHLBox : Block 7 := Tree.lower lynx2LLHLHLHBox 4 0x927c

def lynx2LLHLHLHLLBox : Block 7 := Tree.lower lynx2LLHLHLHLBox 6 0xc495

def lynx2LLHLHLHLLLBox : Block 7 := Tree.lower lynx2LLHLHLHLLBox 5 0x13fb
def lynx2LLHLHLHLLLTree : Tree 7 :=
  (Bits.readTree 4 0x834818000000000000001862300000000000203a01b0e61b0e6164f200000000000000097db60000000000203a01d4c01d4c00019000655e4037a0249f0955c80000000000000000000041e580000080e8082c9082c9000630010e514193800000000000000191aa8000000000040740474a0474a033928000000000000000958b0000000000080e806c3986c398006380195795ae70204c80000000000000000000000000000004074055ca055ca0003740186a12630000000000000000000000000000000101d0186a0186a0000c60021ca203b700c3504)
theorem lynx2LLHLHLHLLLRun : lynx2LLHLHLHLLLTree.run (check lynx2Rule) lynx2LLHLHLHLLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHBox : Block 7 := Tree.upper lynx2LLHLHLHLLBox 5 0x13fb

def lynx2LLHLHLHLLHLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHBox 6 0xa3d1

def lynx2LLHLHLHLLHLLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLBox 1 0x21ca
def lynx2LLHLHLHLLHLLTree : Tree 7 :=
  (.leaf 0xea4e000000f1ce1770017700)
theorem lynx2LLHLHLHLLHLLRun : lynx2LLHLHLHLLHLLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHLHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLBox 1 0x21ca

def lynx2LLHLHLHLLHLHLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHBox 2 0x3d09

def lynx2LLHLHLHLLHLHLLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLBox 1 0x32af
def lynx2LLHLHLHLLHLHLLTree : Tree 7 :=
  (Bits.readTree 3 0x2095a2800000000004074025bdc25bdc2657000000000000000000000000000000080e804f0a84f0a80063807a12200b680927c24bb5000000000000000000000000000000101d00baa90baa9000c700c3504)
theorem lynx2LLHLHLHLLHLHLLRun : lynx2LLHLHLHLLHLHLLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHLHLHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLBox 1 0x32af

def lynx2LLHLHLHLLHLHLHLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHBox 1 0x3b21

def lynx2LLHLHLHLLHLHLHLLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHLBox 5 0x157b
def lynx2LLHLHLHLLHLHLHLLTree : Tree 7 :=
  (Bits.readTree 2 0x156f40000000000000006bcb20000000000203a01735e1735e1f14000000000000000056dcc0000000000407402bf202bf2021dc000000000000000000000000000000101d011d2811d28000c60061a8401b900c3504)
theorem lynx2LLHLHLHLLHLHLHLLRun : lynx2LLHLHLHLLHLHLHLLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHLHLHLHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHLBox 5 0x157b

def lynx2LLHLHLHLLHLHLHLHLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHLHBox 3 0xc350

def lynx2LLHLHLHLLHLHLHLHLLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHLHLBox 4 0x7a12
def lynx2LLHLHLHLLHLHLHLHLLTree : Tree 7 :=
  (Bits.readTree 5 0x32dc8000000000000000d773400000000004074035b6035b6032e64000000000000000000000000000000203a02134021340001920124f89f00000000000000000027af400000000004074023ce023ce022f08000000000000000000000000000000203a017ba617ba6001920124f880378006ddc7c9280000000000000003812000000000004074029de029de03d88000000000000000000000000000000101d00d6d80d6d8000c600927c401b90036e82e638800000000000000000000000000000080e80985809858000648030d424c8a0000000000000001c8120000000000080e806b6c06b6c052c500000000000000009ebd0000000000101d008f3808f380f620000000000000000000000000000000407402bff82bff8003180249f1006e400dbb8e410000000000000000000000000000000101d011d2811d28000c60061a84039f00936f7)
theorem lynx2LLHLHLHLLHLHLHLHLLRun : lynx2LLHLHLHLLHLHLHLHLLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHLHLHLHLHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHLHLBox 4 0x7a12
def lynx2LLHLHLHLLHLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x1329e0000000000000003e92c00000000001f40016166161661401a000000000000000000000000000000203a016efa16efa001900155cc90d4c000000000000000000000000000000101d00d6d80d6d8000c900927c4d6520000000000000003ac9a00000000001f40015f9015f901e10000000000000000000000000000000080e8066ce866ce8006300493e200dc8049b7bf3470000000000000000f1fe0000000000101d00afbb0afbb0f1fe0000000000101d00afbb0afbb0007800936f7e994000000000000000000000000000000407403a9803a980003180249f10097400dba0a337000000000000000000000000000000101d01482014820000c60061a84)
theorem lynx2LLHLHLHLLHLHLHLHLHRun : lynx2LLHLHLHLLHLHLHLHLHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLLHLHLHLHLTree : Tree 7 :=
  .fork 4 0x7a12 lynx2LLHLHLHLLHLHLHLHLLTree lynx2LLHLHLHLLHLHLHLHLHTree
theorem lynx2LLHLHLHLLHLHLHLHLRun : lynx2LLHLHLHLLHLHLHLHLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHLHLLRun,lynx2LLHLHLHLLHLHLHLHLHRun⟩

def lynx2LLHLHLHLLHLHLHLHHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHLHBox 3 0xc350
def lynx2LLHLHLHLLHLHLHLHHTree : Tree 7 :=
  (Bits.readTree 2 0x2098b000000000000000026c7700000000000fa000afc80afc8000c80124f84aa100000000000000002e19d0000000000101d00afc80afc8000c8007a125)
theorem lynx2LLHLHLHLLHLHLHLHHRun : lynx2LLHLHLHLLHLHLHLHHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLLHLHLHLHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLHLHLHLLHLHLHLHLTree lynx2LLHLHLHLLHLHLHLHHTree
theorem lynx2LLHLHLHLLHLHLHLHRun : lynx2LLHLHLHLLHLHLHLHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHLHLRun,lynx2LLHLHLHLLHLHLHLHHRun⟩
def lynx2LLHLHLHLLHLHLHLTree : Tree 7 :=
  .fork 5 0x157b lynx2LLHLHLHLLHLHLHLLTree lynx2LLHLHLHLLHLHLHLHTree
theorem lynx2LLHLHLHLLHLHLHLRun : lynx2LLHLHLHLLHLHLHLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHLLRun,lynx2LLHLHLHLLHLHLHLHRun⟩

def lynx2LLHLHLHLLHLHLHHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHBox 1 0x3b21

def lynx2LLHLHLHLLHLHLHHLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHHBox 3 0xc350

def lynx2LLHLHLHLLHLHLHHLLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHHLBox 5 0x157b
def lynx2LLHLHLHLLHLHLHHLLTree : Tree 7 :=
  (Bits.readTree 1 0xc5900000000000000003ab310000000000101d00d5f10d5f10f91106971000000000000000000000000000000101d0109a0109a0000dc0061a84)
theorem lynx2LLHLHLHLLHLHLHHLLRun : lynx2LLHLHLHLLHLHLHHLLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHLHLHHLHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHHLBox 5 0x157b

def lynx2LLHLHLHLLHLHLHHLHLBox : Block 7 := Tree.lower lynx2LLHLHLHLLHLHLHHLHBox 4 0x7a12
def lynx2LLHLHLHLLHLHLHHLHLTree : Tree 7 :=
  (Bits.readTree 6 0xb6be000000000000000381990000000000101d00c8d80c8d80bca30000000000000003819c0000000000101d00d6d80d6d8000c800927c4b7c1000000000000000000000000000000080e808e9408e94000648030d424fbc000000000000000165fb8000000000080e8054fc854fc8500c80000000000000010fa60000000000080e805458854588737a000000000000000000000000000000080e805c6e05c6e00064003d09200de00493e24c670000000000000000000000000000000407403a9803a980003240186a100e9400dbb8e9520000000000000000be96c00000000004074032fc832fc8216c800000000000000000000000000000080e80646c0646c0006380493e24e6c000000000000000000000000000000203a029040290400018c00c350925620000000000000004e40e0000000000203a0153f2153f210c1c000000000000000000000000000000407402a7e42a7e40031c0249f128c4000000000000000000000000000000101d0109a0109a0000c60061a8402ad0036ee30586003f5a20c3400936f7)
theorem lynx2LLHLHLHLLHLHLHHLHLRun : lynx2LLHLHLHLLHLHLHHLHLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHLHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHLLHLHLHHLHHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHHLHBox 4 0x7a12
def lynx2LLHLHLHLLHLHLHHLHHTree : Tree 7 :=
  (Bits.readTree 3 0xc6b700000000000000035ef40000000000101d00e3220e3220b52200000000000000033d520000000000101d00e3220e322000c800927c4f770000000000000000385340000000000203a0145fa145fa10826000000000000000399ba0000000000203a015fbc15fbc001900124f880376006ddc7322c000000000000000000000000000000101d0109a0109a0000c90061a84)
theorem lynx2LLHLHLHLLHLHLHHLHHRun : lynx2LLHLHLHLLHLHLHHLHHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHLHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLLHLHLHHLHTree : Tree 7 :=
  .fork 4 0x7a12 lynx2LLHLHLHLLHLHLHHLHLTree lynx2LLHLHLHLLHLHLHHLHHTree
theorem lynx2LLHLHLHLLHLHLHHLHRun : lynx2LLHLHLHLLHLHLHHLHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHHLHLRun,lynx2LLHLHLHLLHLHLHHLHHRun⟩
def lynx2LLHLHLHLLHLHLHHLTree : Tree 7 :=
  .fork 5 0x157b lynx2LLHLHLHLLHLHLHHLLTree lynx2LLHLHLHLLHLHLHHLHTree
theorem lynx2LLHLHLHLLHLHLHHLRun : lynx2LLHLHLHLLHLHLHHLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHHLLRun,lynx2LLHLHLHLLHLHLHHLHRun⟩

def lynx2LLHLHLHLLHLHLHHHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHLHHBox 3 0xc350
def lynx2LLHLHLHLLHLHLHHHTree : Tree 7 :=
  (.leaf 0x1eaf2000000000000000c31180000000000101d009ced09ced)
theorem lynx2LLHLHLHLLHLHLHHHRun : lynx2LLHLHLHLLHLHLHHHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLLHLHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2LLHLHLHLLHLHLHHLTree lynx2LLHLHLHLLHLHLHHHTree
theorem lynx2LLHLHLHLLHLHLHHRun : lynx2LLHLHLHLLHLHLHHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHHLRun,lynx2LLHLHLHLLHLHLHHHRun⟩
def lynx2LLHLHLHLLHLHLHTree : Tree 7 :=
  .fork 1 0x3b21 lynx2LLHLHLHLLHLHLHLTree lynx2LLHLHLHLLHLHLHHTree
theorem lynx2LLHLHLHLLHLHLHRun : lynx2LLHLHLHLLHLHLHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLHLRun,lynx2LLHLHLHLLHLHLHHRun⟩
def lynx2LLHLHLHLLHLHLTree : Tree 7 :=
  .fork 1 0x32af lynx2LLHLHLHLLHLHLLTree lynx2LLHLHLHLLHLHLHTree
theorem lynx2LLHLHLHLLHLHLRun : lynx2LLHLHLHLLHLHLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLLRun,lynx2LLHLHLHLLHLHLHRun⟩

def lynx2LLHLHLHLLHLHHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHLHBox 2 0x3d09
def lynx2LLHLHLHLLHLHHTree : Tree 7 :=
  (Bits.readTree 4 0x20fcc400000000000000059ed000000000000f6a711d2811d280be6c0000000000000003b1d200000000000f4c5109a0109a0000c80032af201bc0124f84fe6c000000000000000559600000000000101d012c1312c130e0b100000000000000047a430000000000101d011d2811d28000c800927c4916c000000000000000000000000000000201e82c6f02c6f00018e00655e5bbd8000000000000000000000000000000101d01637816378000c90061a8403a400c3504)
theorem lynx2LLHLHLHLLHLHHRun : lynx2LLHLHLHLLHLHHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLLHLHTree : Tree 7 :=
  .fork 2 0x3d09 lynx2LLHLHLHLLHLHLTree lynx2LLHLHLHLLHLHHTree
theorem lynx2LLHLHLHLLHLHRun : lynx2LLHLHLHLLHLHTree.run (check lynx2Rule) lynx2LLHLHLHLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLHLRun,lynx2LLHLHLHLLHLHHRun⟩
def lynx2LLHLHLHLLHLTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLHLHLHLLHLLTree lynx2LLHLHLHLLHLHTree
theorem lynx2LLHLHLHLLHLRun : lynx2LLHLHLHLLHLTree.run (check lynx2Rule) lynx2LLHLHLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLLRun,lynx2LLHLHLHLLHLHRun⟩

def lynx2LLHLHLHLLHHBox : Block 7 := Tree.upper lynx2LLHLHLHLLHBox 6 0xa3d1
def lynx2LLHLHLHLLHHTree : Tree 7 :=
  (Bits.readTree 7 0x208a15000000000000000264f900000000000753188b5b88b5b8006480927c2515be000000000000000000000000000000203a030d4030d40001940186a0905f530000000000000000000000000000000f94b08779087790bd5e0000000000000000000000000000001f2c612fc812fc80018e00547850b70000000000000000000000000000000203a013c2a13c2a175ac0000000000000000000000000000003d5c428b0028b000031c00a8f0806ec03d09100e840493e100f4c00cabcb5d40000000000000000000000000000000407402eaa42eaa40032000cabca5aa4000000000000000000000000000000101d0186a0186a0000ca0061a8401ea00c35040615003d093e7ec00000000000000000000256c0000004074041f5841f583599000000000000000000000000000000101d0186a0186a0000c600c350401b80021ca2)
theorem lynx2LLHLHLHLLHHRun : lynx2LLHLHLHLLHHTree.run (check lynx2Rule) lynx2LLHLHLHLLHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLLHTree : Tree 7 :=
  .fork 6 0xa3d1 lynx2LLHLHLHLLHLTree lynx2LLHLHLHLLHHTree
theorem lynx2LLHLHLHLLHRun : lynx2LLHLHLHLLHTree.run (check lynx2Rule) lynx2LLHLHLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLHLRun,lynx2LLHLHLHLLHHRun⟩
def lynx2LLHLHLHLLTree : Tree 7 :=
  .fork 5 0x13fb lynx2LLHLHLHLLLTree lynx2LLHLHLHLLHTree
theorem lynx2LLHLHLHLLRun : lynx2LLHLHLHLLTree.run (check lynx2Rule) lynx2LLHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLLRun,lynx2LLHLHLHLLHRun⟩

def lynx2LLHLHLHLHBox : Block 7 := Tree.upper lynx2LLHLHLHLBox 6 0xc495
def lynx2LLHLHLHLHTree : Tree 7 :=
  (Bits.readTree 2 0x75a180000000000000000000025e080000040740426804268000324008728b928c000000000000000000000000000000101d0186a0186a0000ca00c3504)
theorem lynx2LLHLHLHLHRun : lynx2LLHLHLHLHTree.run (check lynx2Rule) lynx2LLHLHLHLHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHLTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLHLHLHLLTree lynx2LLHLHLHLHTree
theorem lynx2LLHLHLHLRun : lynx2LLHLHLHLTree.run (check lynx2Rule) lynx2LLHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLLRun,lynx2LLHLHLHLHRun⟩

def lynx2LLHLHLHHBox : Block 7 := Tree.upper lynx2LLHLHLHBox 4 0x927c

def lynx2LLHLHLHHLBox : Block 7 := Tree.lower lynx2LLHLHLHHBox 6 0xc495

def lynx2LLHLHLHHLLBox : Block 7 := Tree.lower lynx2LLHLHLHHLBox 1 0x21ca
def lynx2LLHLHLHHLLTree : Tree 7 :=
  (Bits.readTree 1 0xb2a000000000000000000000200f000000382703f9543f95428570000000000000000000000000000000e40e186a0186a0000c600c3504)
theorem lynx2LLHLHLHHLLRun : lynx2LLHLHLHHLLTree.run (check lynx2Rule) lynx2LLHLHLHHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHHLHBox : Block 7 := Tree.upper lynx2LLHLHLHHLBox 1 0x21ca

def lynx2LLHLHLHHLHLBox : Block 7 := Tree.lower lynx2LLHLHLHHLHBox 5 0x13fb
def lynx2LLHLHLHHLHLTree : Tree 7 :=
  (Bits.readTree 3 0x419e78000000000000000c311800000000000e9050bec80bec80c23900000000000000048f5300000000000e09c0fcd50fbe0000c80032af201bd0124f84a8f90000000000000003ac1900000000000e09c0f07f0efe7082060000000000000000000000000000001dd66195d4195d40018e00655e5369c06ea6000000000000000000000000000000101d0186a0186a0000dd0061a8402c400c3504)
theorem lynx2LLHLHLHHLHLRun : lynx2LLHLHLHHLHLTree.run (check lynx2Rule) lynx2LLHLHLHHLHLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHHLHHBox : Block 7 := Tree.upper lynx2LLHLHLHHLHBox 5 0x13fb

def lynx2LLHLHLHHLHHLBox : Block 7 := Tree.lower lynx2LLHLHLHHLHHBox 6 0xa3d1

def lynx2LLHLHLHHLHHLLBox : Block 7 := Tree.lower lynx2LLHLHLHHLHHLBox 1 0x32af
def lynx2LLHLHLHHLHHLLTree : Tree 7 :=
  (Bits.readTree 4 0x105b8f8000000000000001ce7480000000000704e08e9408e94045af80000000000704e0411d040c5041bf0000000000000000000000000000000e09c0946309463000c700f4244016b003d093025f0124f8482ae0000000000000000000000000000001d2461819818198157d000000000000000000000000000000101d0186a0186a0000c50061a8401b800c3504)
theorem lynx2LLHLHLHHLHHLLRun : lynx2LLHLHLHHLHHLLTree.run (check lynx2Rule) lynx2LLHLHLHHLHHLLBox = true :=
  by
    decide +kernel

def lynx2LLHLHLHHLHHLHBox : Block 7 := Tree.upper lynx2LLHLHLHHLHHLBox 1 0x32af
def lynx2LLHLHLHHLHHLHTree : Tree 7 :=
  (Bits.readTree 9 0x1e0b2000000000000000c311800000000000e09c0cb0f0cb0f082530000000000000002c17e80000000000704e0a4100a41005e4880000000000000000000000000000003827061a8061a80003240186a1006f8030d413c1ce0000000000000018623000000000001c13811f7411f741205e000000000000000420a400000000001c13817eac17dfa1d2b6000000000000000c311800000000000f1090afc80afc80f6960000000000000003ec6000000000001f61c17d5c17d5c0018e0155cc803780126dee03d00155ccb4f0a00000000000000073c4e00000000001f8a619e0619e0600190002af6d11de0000000000000004095600000000001f738199aa199aa001900124f89406b000000000000000000000000000000101d01482014820000c90061a8405b900c350406ae003d093ea500000000000000005362000000000000e09c14820148200ea500000000000000005362000000000000e09c1482014820000c800c3504834f200000000000000008ff280000000000704e04e4f04e4f0006380927c26a190000000000000000c8e000000000000e9660a89c0a89c0f638000000000000000000000000000000407403803c3803c003180249f1207c000000000000000000000000000000101d0186a0186a0000c60061a8402ab00c350403d0003d09305b8003b212)
theorem lynx2LLHLHLHHLHHLHRun : lynx2LLHLHLHHLHHLHTree.run (check lynx2Rule) lynx2LLHLHLHHLHHLHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHHLHHLTree : Tree 7 :=
  .fork 1 0x32af lynx2LLHLHLHHLHHLLTree lynx2LLHLHLHHLHHLHTree
theorem lynx2LLHLHLHHLHHLRun : lynx2LLHLHLHHLHHLTree.run (check lynx2Rule) lynx2LLHLHLHHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHHLHHLLRun,lynx2LLHLHLHHLHHLHRun⟩

def lynx2LLHLHLHHLHHHBox : Block 7 := Tree.upper lynx2LLHLHLHHLHHBox 6 0xa3d1
def lynx2LLHLHLHHLHHHTree : Tree 7 :=
  (Bits.readTree 6 0x41ad18000000000000000661a200000000001c1382104c20fec001900249f0929d30000000000000000000000000000000704e0c3500c350000650061a82418cdc00000000000000000000000000000038270237002351432070000000000000000000000000000000704e04a8084a3180063807a12200dd00927c251540000000000000000000000000000000f27d0ac830ac83000c700c350402df003d093eae000000000000000000000185080000038270433d8433d83a4b0000000000000000000000000000000e09c186a0186a0000c600c3504821028000000000000000000000000000000704e04897048970006380927c24833000000000000000000000000000000101a51770017700000c700c350401ec003d09303d0002a3c208f70032af2)
theorem lynx2LLHLHLHHLHHHRun : lynx2LLHLHLHHLHHHTree.run (check lynx2Rule) lynx2LLHLHLHHLHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHHLHHTree : Tree 7 :=
  .fork 6 0xa3d1 lynx2LLHLHLHHLHHLTree lynx2LLHLHLHHLHHHTree
theorem lynx2LLHLHLHHLHHRun : lynx2LLHLHLHHLHHTree.run (check lynx2Rule) lynx2LLHLHLHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHHLHHLRun,lynx2LLHLHLHHLHHHRun⟩
def lynx2LLHLHLHHLHTree : Tree 7 :=
  .fork 5 0x13fb lynx2LLHLHLHHLHLTree lynx2LLHLHLHHLHHTree
theorem lynx2LLHLHLHHLHRun : lynx2LLHLHLHHLHTree.run (check lynx2Rule) lynx2LLHLHLHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHHLHLRun,lynx2LLHLHLHHLHHRun⟩
def lynx2LLHLHLHHLTree : Tree 7 :=
  .fork 1 0x21ca lynx2LLHLHLHHLLTree lynx2LLHLHLHHLHTree
theorem lynx2LLHLHLHHLRun : lynx2LLHLHLHHLTree.run (check lynx2Rule) lynx2LLHLHLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHHLLRun,lynx2LLHLHLHHLHRun⟩

def lynx2LLHLHLHHHBox : Block 7 := Tree.upper lynx2LLHLHLHHBox 6 0xc495
def lynx2LLHLHLHHHTree : Tree 7 :=
  (Bits.readTree 2 0x50f300000000000000000000020b540000038270403784037800324008728aec740000000000000000000000000000000e09c186a0186a0000ca00c3504)
theorem lynx2LLHLHLHHHRun : lynx2LLHLHLHHHTree.run (check lynx2Rule) lynx2LLHLHLHHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHLHHTree : Tree 7 :=
  .fork 6 0xc495 lynx2LLHLHLHHLTree lynx2LLHLHLHHHTree
theorem lynx2LLHLHLHHRun : lynx2LLHLHLHHTree.run (check lynx2Rule) lynx2LLHLHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHHLRun,lynx2LLHLHLHHHRun⟩
def lynx2LLHLHLHTree : Tree 7 :=
  .fork 4 0x927c lynx2LLHLHLHLTree lynx2LLHLHLHHTree
theorem lynx2LLHLHLHRun : lynx2LLHLHLHTree.run (check lynx2Rule) lynx2LLHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLHLRun,lynx2LLHLHLHHRun⟩
def lynx2LLHLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx2LLHLHLLTree lynx2LLHLHLHTree
theorem lynx2LLHLHLRun : lynx2LLHLHLTree.run (check lynx2Rule) lynx2LLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLLRun,lynx2LLHLHLHRun⟩

def lynx2LLHLHHBox : Block 7 := Tree.upper lynx2LLHLHBox 2 0x493e
def lynx2LLHLHHTree : Tree 7 :=
  (Bits.readTree 5 0x12a1f0000000000000005c04f00000000000e09c186a0186a0000c900c49579010000000000000000000002cc0400000326d061a8061a8000318008728a5026000000000000000a5cea00000000001c13830d4030d40109c00000000000000000000000000000005b740c3500c350000630010e5100dd8061a8267eb8000000000000002042680000000000407405e8e05e8e02e7d000000000000000000000db2700000101d0186a0186a0000c60021ca2abf2000000000000000334cb8000000000082560b1bc0b1bc07f3e0000000000000000000000000000000447fc61a8061a80003240186a1006f8031255eee4000000000000000000000000000000101d0186a0186a0000c60021ca202dc00c350404c30061a85)
theorem lynx2LLHLHHRun : lynx2LLHLHHTree.run (check lynx2Rule) lynx2LLHLHHBox = true :=
  by
    decide +kernel
def lynx2LLHLHTree : Tree 7 :=
  .fork 2 0x493e lynx2LLHLHLTree lynx2LLHLHHTree
theorem lynx2LLHLHRun : lynx2LLHLHTree.run (check lynx2Rule) lynx2LLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLHLRun,lynx2LLHLHHRun⟩
def lynx2LLHLTree : Tree 7 :=
  .fork 6 0x830e lynx2LLHLLTree lynx2LLHLHTree
theorem lynx2LLHLRun : lynx2LLHLTree.run (check lynx2Rule) lynx2LLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLLRun,lynx2LLHLHRun⟩

def lynx2LLHHBox : Block 7 := Tree.upper lynx2LLHBox 4 0xc350

def lynx2LLHHLBox : Block 7 := Tree.lower lynx2LLHHBox 6 0x830e
def lynx2LLHHLTree : Tree 7 :=
  (Bits.readTree 3 0x15837e00000000001722c30d4030d401a5360019c186a00b5a4186a010a86000790021ca28d340000061a8025a5861a805647831c00000000000000069dca00000000000d2ff186a0186a0000c20124f85938c186a0186a00003c0021ca201cc00c3504)
theorem lynx2LLHHLRun : lynx2LLHHLTree.run (check lynx2Rule) lynx2LLHHLBox = true :=
  by
    decide +kernel

def lynx2LLHHHBox : Block 7 := Tree.upper lynx2LLHHBox 6 0x830e
def lynx2LLHHHTree : Tree 7 :=
  (Bits.readTree 7 0x72300000000000000000000013520c35004faf0c3500816c8515d0000000000000000000005ef40c34e0691f8c3500b09d0006400927c280dc0010e5151d80000000000000000000000000000002d69061a8061a8000314008728803c4030d4130d3c0ff8230d4023ac8166d0000000000061a801fbd061a804720c0022c030d4120b01f00000000000000036d2400000000000b5a4186a0186a00843f0000000000000001efbd00000186a00e09c186a00fe7a0b3e6000000000000000144020000030d401c13830d401dfa60018e00655e4037600927c737c00000000000000000000032b30c3500704e0c3500976c000630010e5101d080927c2426d8000000000000000f832800000c3500704e0c35009d5a044740000000000000000000000000186a00e09c186a012b16000c70032af291760000000000000000000000000000001c13830d4030d400018e00c3509d9a0000000000000000000000000000000d0ee186a0186a0000c50021ca2039f00c3504079e0124f8508d200c4957)
theorem lynx2LLHHHRun : lynx2LLHHHTree.run (check lynx2Rule) lynx2LLHHHBox = true :=
  by
    decide +kernel
def lynx2LLHHTree : Tree 7 :=
  .fork 6 0x830e lynx2LLHHLTree lynx2LLHHHTree
theorem lynx2LLHHRun : lynx2LLHHTree.run (check lynx2Rule) lynx2LLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHHLRun,lynx2LLHHHRun⟩
def lynx2LLHTree : Tree 7 :=
  .fork 4 0xc350 lynx2LLHLTree lynx2LLHHTree
theorem lynx2LLHRun : lynx2LLHTree.run (check lynx2Rule) lynx2LLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLHLRun,lynx2LLHHRun⟩
def lynx2LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx2LLLTree lynx2LLHTree
theorem lynx2LLRun : lynx2LLTree.run (check lynx2Rule) lynx2LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLLRun,lynx2LLHRun⟩

def lynx2LHBox : Block 7 := Tree.upper lynx2LBox 2 0x61a8

def lynx2LHLBox : Block 7 := Tree.lower lynx2LHBox 4 0xc350
def lynx2LHLTree : Tree 7 :=
  (Bits.readTree 6 0x1e8e80000000000000003d8d400000000001fbd061a8061a8027f300000000000000006aeb800000000002a84061a8061a80003200186a172b500000000000000000000000000000004b048c3500c350000638061a8243d92800000000003f7a0c3500c35006d5a000000000000000000000bdd0000000000012b6030d4030d40001b40186a08030401061cf88840000000000000006528c000000000016b4830d4030d400019001892af600600000000000000046eb2000000000016b4830d4030d40001900186a091c8a0000000000000004cde700000000000e09c186a0186a0090610000000000000001b07f00000000000704e0c3500c350000648061a8200df0030d42e188c000000000005da68c3500c35004cbb0302d0000000000000002dc6600000000000b5a4186a0186a00c10c05fb6000000000000000360fe00000000000e09c186a0186a0000dc0061a8501e300c3504028b00830e7068900927c394f7186a0186a00003c0021ca2)
theorem lynx2LHLRun : lynx2LHLTree.run (check lynx2Rule) lynx2LHLBox = true :=
  by
    decide +kernel

def lynx2LHHBox : Block 7 := Tree.upper lynx2LHBox 4 0xc350
def lynx2LHHTree : Tree 7 :=
  (Bits.readTree 5 0x19e200000000000b5ee0000002ab00000001b58186a0186a009a8000000000009dd400000000000000006d6061a8061a8000308030d4129d76000000000000000036b030d4030d401aa7a0c2120000000000017068c3500c35005ca3800000000000000001e7430d4030d400011c004394402900186a08040201061cf3a2000000000000000000000083600000029040c3500c35006aed186a0186a00003b00c3504c4460000000000099e830d4030d4015ccb11a96000000000005112186a0186a00d1c4c0000000000000000d2f061a8061a80002380087288051c030d41007a8020c39c0d0c0493e17c8680000000000000009544800000c34b83f7a0c0e48c0d3054120000000000000000275b000000000007ef4186a0186a0000c700c3504e5a0000006a40186a0186a0000600021ca2eb0e00000000000711e186a0186a008b55c00000000001cf1c61a8061a803e07186a0186a00003a0021ca200e000c3504018400830e703f600927c3)
theorem lynx2LHHRun : lynx2LHHTree.run (check lynx2Rule) lynx2LHHBox = true :=
  by
    decide +kernel
def lynx2LHTree : Tree 7 :=
  .fork 4 0xc350 lynx2LHLTree lynx2LHHTree
theorem lynx2LHRun : lynx2LHTree.run (check lynx2Rule) lynx2LHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LHLRun,lynx2LHHRun⟩
def lynx2LTree : Tree 7 :=
  .fork 2 0x61a8 lynx2LLTree lynx2LHTree
theorem lynx2LRun : lynx2LTree.run (check lynx2Rule) lynx2LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LLRun,lynx2LHRun⟩

def lynx2HBox : Block 7 := Tree.upper lynx2Box 2 0xc350

def lynx2HLBox : Block 7 := Tree.lower lynx2HBox 2 0x124f8

def lynx2HLLBox : Block 7 := Tree.lower lynx2HLBox 4 0xc350

def lynx2HLLLBox : Block 7 := Tree.lower lynx2HLLBox 2 0xf424

def lynx2HLLLLBox : Block 7 := Tree.lower lynx2HLLLBox 6 0x830e
def lynx2HLLLLTree : Tree 7 :=
  (Bits.readTree 7 0x154540000000000029040c3500c350046ac000000000000000000000000000000166e061a8061a8023850000000000000000b22600000000000000005208186a0186a0000da0061a84a02b10000000000034bc186a0186a00d05a000000000000000228ca000000000000000076ca30d4030d401f05800000000000000044de80000000000000001482061a8061a800036c036ee8e0d70000000000000002b3ef0b34c000000000003ec0186a0186a0000da0032af202e80061a8403900041877058700c3504a2b0c00000000001fbd061a8061a803e3e028c700000000000000000000000000000006b64186a0186a00c13200fd60000000000081440000000000000000d6c830d4030d40001b600c35096751400000000001a75c61a8061a80341280000000000000009d75000000000000000034eb8c3500c3500006d8030d4200c10020c3b81c78061a82021a8030d42e795c0000000000000000fedc61a8061a803409a000000000000000034bc186a0186a00008e00c350401470021ca2)
theorem lynx2HLLLLRun : lynx2HLLLLTree.run (check lynx2Rule) lynx2HLLLLBox = true :=
  by
    decide +kernel

def lynx2HLLLHBox : Block 7 := Tree.upper lynx2HLLLBox 6 0x830e
def lynx2HLLLHTree : Tree 7 :=
  (Bits.readTree 5 0x663e0000000000000000000001d2c000000a41030d4030d4010d980000000000000000000000000000002cdc0c3500c35004660100580000000000278f800000000000000029040c3500c3500006c0030d4200e500624abd5d5000000000000000034bc186a0186a00008b0021ca202ad00c3504a44e0000000000000000000000000000000fde830d4030d401ed440000000000000000000000000000001ad9061a8061a8038ca000000000002051000000000000000035b20c3500c350000638030d4200dd00624abd2200000000000000000000000000000005208186a0186a0000c30021ca202d500c350403c80061a85)
theorem lynx2HLLLHRun : lynx2HLLLHTree.run (check lynx2Rule) lynx2HLLLHBox = true :=
  by
    decide +kernel
def lynx2HLLLTree : Tree 7 :=
  .fork 6 0x830e lynx2HLLLLTree lynx2HLLLHTree
theorem lynx2HLLLRun : lynx2HLLLTree.run (check lynx2Rule) lynx2HLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLLLRun,lynx2HLLLHRun⟩

def lynx2HLLHBox : Block 7 := Tree.upper lynx2HLLBox 2 0xf424

def lynx2HLLHLBox : Block 7 := Tree.lower lynx2HLLHBox 1 0x21ca
def lynx2HLLHLTree : Tree 7 :=
  (Bits.readTree 3 0x2b3700000000000000000000000000000002762186a0186a00913861a8061a80000e8030d412444186a0186a00aa364000000000000000068fc61a8061a8000238030d41003d0020c39e2d7000000000038ad40000002846000000194c186a0186a00d400000000001448700000000000000000ca60c3500c350000608061a825d80300000000000000000cdf186a0186a00008f00830e7026e0010e52)
theorem lynx2HLLHLRun : lynx2HLLHLTree.run (check lynx2Rule) lynx2HLLHLBox = true :=
  by
    decide +kernel

def lynx2HLLHHBox : Block 7 := Tree.upper lynx2HLLHBox 1 0x21ca

def lynx2HLLHHLBox : Block 7 := Tree.lower lynx2HLLHHBox 4 0x61a8

def lynx2HLLHHLLBox : Block 7 := Tree.lower lynx2HLLHHLBox 6 0x830e

def lynx2HLLHHLLLBox : Block 7 := Tree.lower lynx2HLLHHLLBox 6 0x4187
def lynx2HLLHHLLLTree : Tree 7 :=
  (Bits.readTree 8 0xc30b2f6000000000000000000000000000000000000697830d4030d40129cc0000000000000005c4100000000000000000d2f061a8061a800036c00c351274d80000000000000011ef600000000000000001a5e0c3500c3500006d801061bd60b0000000000000000fa9000000000000000003984186a0186a0000db0030d45ed9e00000000000000030d90000000000000000034bc186a0186a0000dc0013fb604f80061a84c2a138000000000000000c788800000000000000029040c3500c3500006d8030d4200868086471c871c00000000000e9d461a8061a80228a00000000000000028094067000000000000034bc186a0186a0000da0061a84017f0032af2080e00c3504)
theorem lynx2HLLHHLLLRun : lynx2HLLHHLLLTree.run (check lynx2Rule) lynx2HLLHHLLLBox = true :=
  by
    decide +kernel

def lynx2HLLHHLLHBox : Block 7 := Tree.upper lynx2HLLHHLLBox 6 0x4187

def lynx2HLLHHLLHLBox : Block 7 := Tree.lower lynx2HLLHHLLHBox 1 0x32af
def lynx2HLLHHLLHLTree : Tree 7 :=
  (Bits.readTree 2 0x23790c3500c3500776430d4030d401ae6000000000000000139fa000000000000000034bc186a0186a0000d90061a84013f00c3504)
theorem lynx2HLLHHLLHLRun : lynx2HLLHHLLHLTree.run (check lynx2Rule) lynx2HLLHHLLHLBox = true :=
  by
    decide +kernel

def lynx2HLLHHLLHHBox : Block 7 := Tree.upper lynx2HLLHHLLHBox 1 0x32af

def lynx2HLLHHLLHHLBox : Block 7 := Tree.lower lynx2HLLHHLLHHBox 2 0x10c8e
def lynx2HLLHHLLHHLTree : Tree 7 :=
  (Bits.readTree 6 0x30f5a007f6800000000000000000000000000000015ff861a8061a803ff30169900000000000000000000000000000004a8f186a0186a00a3dc00b4a0000000000129120000000000000000951e30d4030d40001b60061a8958e8000000000000000570c80000000000000001482061a8061a800036c018929f746005308000000000000000000000000000000293b0c3500c3500006d80186a2da3c0000000000000000bc5c00000000000000005208186a0186a0000db0013fb604f60061a8405fc00c3504)
theorem lynx2HLLHHLLHHLRun : lynx2HLLHHLLHHLTree.run (check lynx2Rule) lynx2HLLHHLLHHLBox = true :=
  by
    decide +kernel

def lynx2HLLHHLLHHHBox : Block 7 := Tree.upper lynx2HLLHHLLHHBox 2 0x10c8e
def lynx2HLLHHLLHHHTree : Tree 7 :=
  (Bits.readTree 8 0x30f7800cb4800000000000000000000000000000023768c3500c3500514c022c800000000000000000000000000000007c8030d4030d4010e040057c000000000025b000000000000000000d2f061a8061a802703001fa800000000000aee80000000000000001b820c3500c3500006d808c619e8b8000000000000000e6a000000000000000001a5e0c3500c3500006c001d909017300186a274000000000000000000000000000000000000007b5a30d4030d401f61800000000000000056cf80000000000000001a5e0c3500c3500006d00186a200f0003125382fc0030d427760045dc00000000000000000000000000000009ac230d4030d401fbe80cff0000000000000000000000000000000222f8c3500c35005084008a9000000000008d36000000000000000044cb186a0186a0000db0030d44b2e2000000000000000000000000000000000000877e30d4030d401640000000000000000041e040000000000000001113461a8061a800036c00c35100788018929c0fbc0186a1013d400c35170110000000000000000000000000000000000004d17186a0186a00d75c000000000000000000000000000000000000697830d4030d4010d1400000000000000019ff00000000000000000d2f061a8061a800036c00c351255d8000000000000000b95480000000000000001a5e0c3500c3500006d8031253dc7600000000000000012d7d00000000000000004deb186a0186a0000db0030d4503f00061a8404f60013fb6114000c3504)
theorem lynx2HLLHHLLHHHRun : lynx2HLLHHLLHHHTree.run (check lynx2Rule) lynx2HLLHHLLHHHBox = true :=
  by
    decide +kernel
def lynx2HLLHHLLHHTree : Tree 7 :=
  .fork 2 0x10c8e lynx2HLLHHLLHHLTree lynx2HLLHHLLHHHTree
theorem lynx2HLLHHLLHHRun : lynx2HLLHHLLHHTree.run (check lynx2Rule) lynx2HLLHHLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLLHHLRun,lynx2HLLHHLLHHHRun⟩
def lynx2HLLHHLLHTree : Tree 7 :=
  .fork 1 0x32af lynx2HLLHHLLHLTree lynx2HLLHHLLHHTree
theorem lynx2HLLHHLLHRun : lynx2HLLHHLLHTree.run (check lynx2Rule) lynx2HLLHHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLLHLRun,lynx2HLLHHLLHHRun⟩
def lynx2HLLHHLLTree : Tree 7 :=
  .fork 6 0x4187 lynx2HLLHHLLLTree lynx2HLLHHLLHTree
theorem lynx2HLLHHLLRun : lynx2HLLHHLLTree.run (check lynx2Rule) lynx2HLLHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLLLRun,lynx2HLLHHLLHRun⟩

def lynx2HLLHHLHBox : Block 7 := Tree.upper lynx2HLLHHLBox 6 0x830e

def lynx2HLLHHLHLBox : Block 7 := Tree.lower lynx2HLLHHLHBox 6 0xc495

def lynx2HLLHHLHLLBox : Block 7 := Tree.lower lynx2HLLHHLHLBox 1 0x32af
def lynx2HLLHHLHLLTree : Tree 7 :=
  (Bits.readTree 2 0x31ff000000000000000000000000000000045b8186a0186a00c3600000000000000000000000000000001e698c3500c350055cc000000000000000034bc186a0186a00008b0061a84017c00c3504)
theorem lynx2HLLHHLHLLRun : lynx2HLLHHLHLLTree.run (check lynx2Rule) lynx2HLLHHLHLLBox = true :=
  by
    decide +kernel

def lynx2HLLHHLHLHBox : Block 7 := Tree.upper lynx2HLLHHLHLBox 1 0x32af

def lynx2HLLHHLHLHLBox : Block 7 := Tree.lower lynx2HLLHHLHLHBox 2 0x10c8e
def lynx2HLLHHLHLHLTree : Tree 7 :=
  (Bits.readTree 2 0x520c000000000000000182c20000000000029040c3500c35005d42000000000000000000000000000000057fe186a0186a00a6204fb00000000000079d800000000000000005208186a0186a0000d80061a8401cb00c3504)
theorem lynx2HLLHHLHLHLRun : lynx2HLLHHLHLHLTree.run (check lynx2Rule) lynx2HLLHHLHLHLBox = true :=
  by
    decide +kernel

def lynx2HLLHHLHLHHBox : Block 7 := Tree.upper lynx2HLLHHLHLHBox 2 0x10c8e
def lynx2HLLHHLHLHHTree : Tree 7 :=
  (Bits.readTree 8 0x212d00000000000000007bde4000000000011bbc61a8061a8032eb00000000000000000000000000000004c98186a0186a00fd3c0000000000000000000000000000000f90061a8061a8033ae05612000000000012d800000000000000000697830d4030d40173403ac60000000000015dd00000000000000003704186a0186a0000d90118c33ab2a00000000000000001a5e0c3500c35000046801d909014b80186a201c48051e8bdf880000000000000000000000000000000445f186a0186a0088f825a980000000000469b000000000000000022658c3500c3500006c80186a200e60051e8b80fc00186a282ec8030d4252f812d90000000000000000000000000000000268b8c3500c35004e8b01d23000000000000000000000000000000034bc186a0186a00f67c019740000000000000000000000000000000d2f061a8061a800036800c35100784028f45e25f00d1d000000000000000000000000000000022a18c3500c350053de00903000000000005d9f00000000000000004581186a0186a0000db0030d4401e200a3d17020e0030d4504470061a84054b0013fb60c4200c3504)
theorem lynx2HLLHHLHLHHRun : lynx2HLLHHLHLHHTree.run (check lynx2Rule) lynx2HLLHHLHLHHBox = true :=
  by
    decide +kernel
def lynx2HLLHHLHLHTree : Tree 7 :=
  .fork 2 0x10c8e lynx2HLLHHLHLHLTree lynx2HLLHHLHLHHTree
theorem lynx2HLLHHLHLHRun : lynx2HLLHHLHLHTree.run (check lynx2Rule) lynx2HLLHHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLHLHLRun,lynx2HLLHHLHLHHRun⟩
def lynx2HLLHHLHLTree : Tree 7 :=
  .fork 1 0x32af lynx2HLLHHLHLLTree lynx2HLLHHLHLHTree
theorem lynx2HLLHHLHLRun : lynx2HLLHHLHLTree.run (check lynx2Rule) lynx2HLLHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLHLLRun,lynx2HLLHHLHLHRun⟩

def lynx2HLLHHLHHBox : Block 7 := Tree.upper lynx2HLLHHLHBox 6 0xc495
def lynx2HLLHHLHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx2HLLHHLHHRun : lynx2HLLHHLHHTree.run (check lynx2Rule) lynx2HLLHHLHHBox = true :=
  by
    decide +kernel
def lynx2HLLHHLHTree : Tree 7 :=
  .fork 6 0xc495 lynx2HLLHHLHLTree lynx2HLLHHLHHTree
theorem lynx2HLLHHLHRun : lynx2HLLHHLHTree.run (check lynx2Rule) lynx2HLLHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLHLRun,lynx2HLLHHLHHRun⟩
def lynx2HLLHHLTree : Tree 7 :=
  .fork 6 0x830e lynx2HLLHHLLTree lynx2HLLHHLHTree
theorem lynx2HLLHHLRun : lynx2HLLHHLTree.run (check lynx2Rule) lynx2HLLHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLLRun,lynx2HLLHHLHRun⟩

def lynx2HLLHHHBox : Block 7 := Tree.upper lynx2HLLHHBox 4 0x61a8

def lynx2HLLHHHLBox : Block 7 := Tree.lower lynx2HLLHHHBox 6 0x830e

def lynx2HLLHHHLLBox : Block 7 := Tree.lower lynx2HLLHHHLBox 6 0x4187
def lynx2HLLHHHLLTree : Tree 7 :=
  (Bits.readTree 8 0x18614054000000000000000c307c0000000000000000790461a8061a80208200000000000000000000000000000000000034bc186a0186a009b8200000000000000037e1800000000000000004c6430d4030d40001b60061a896bd4000000000000000a8dcc00000000000000008a6061a8061a800036c00830dc0ba00249f1639f4000000000000000be53c00000000000000008ae061a8061a8000370004feda99200000000000000012c60800000000000000013838c3500c350059180000000000000001cbf1000000000000000034bc186a0186a0000db00927c5c13200000000000000036275000000000000000034bc186a0186a0000dc0013fb602ea010c8e3080d0061a84083f00c3504c293df8000000000010c30c3500c35006594000000000000000613340564600000000000375830d4030d401a4f0000000000000002e92807f6d0000000000028b4186a0186a0000d9010c8e301df0061a84028600c350402b80032af2)
theorem lynx2HLLHHHLLRun : lynx2HLLHHHLLTree.run (check lynx2Rule) lynx2HLLHHHLLBox = true :=
  by
    decide +kernel

def lynx2HLLHHHLHBox : Block 7 := Tree.upper lynx2HLLHHHLBox 6 0x4187

def lynx2HLLHHHLHLBox : Block 7 := Tree.lower lynx2HLLHHHLHBox 1 0x32af
def lynx2HLLHHHLHLTree : Tree 7 :=
  (Bits.readTree 2 0xca9c61a8061a802ef5186a0186a00f2f0000000000000001f10300000000000000002528186a0186a0000d80061a84013e00c3504)
theorem lynx2HLLHHHLHLRun : lynx2HLLHHHLHLTree.run (check lynx2Rule) lynx2HLLHHHLHLBox = true :=
  by
    decide +kernel

def lynx2HLLHHHLHHBox : Block 7 := Tree.upper lynx2HLLHHHLHBox 1 0x32af

def lynx2HLLHHHLHHLBox : Block 7 := Tree.lower lynx2HLLHHHLHHBox 3 0xc350
def lynx2HLLHHHLHHLTree : Tree 7 :=
  (Bits.readTree 6 0x584602e3a0000000000000000000000000000000697830d4030d401f618000000000000000ff9e80000000000000000f640c3500c35006958034780000000000000000000000000000000d2f061a8061a8028c20000000000000000edad00000000000000002f6c186a0186a0000da0030d449dd0000000000000000000000000000000000000d2f061a8061a8026cc0000000000000001646700000000000000002eb0186a0186a0000da0030d4401e000624a703eb00927c596620000000000000004b87600000000000000003d0030d4030d4017d60000000000000000000000000000000000001a5e0c3500c35004a930000000000000001247500000000000000002963186a0186a0000db0030d44c180000000000000000410620000000000000000475030d4030d40001b600c494e05d00124f8a07de0027f6c121800c3509ab1011be00000000000000000000000000000004796186a0186a008ff00000000000000006fcb80000000000000000d2f061a8061a802ab80113200000000000000000000000000000004078186a0186a00ef08000000000000000168f00000000000000000e99461a8061a800036800c3513bea0000000000000000000000000000000000004079186a0186a00f2980000000000000002b1480000000000000000dd3c61a8061a800036800c35100780018929c0fb00249f1685b0000000000000000da2b000000000000000014b90c3500c350056540000000000000000fc12000000000000000034bc186a0186a0000db00927c501e20013fb607000061a840805010c8e3)
theorem lynx2HLLHHHLHHLRun : lynx2HLLHHHLHHLTree.run (check lynx2Rule) lynx2HLLHHHLHHLBox = true :=
  by
    decide +kernel

def lynx2HLLHHHLHHHBox : Block 7 := Tree.upper lynx2HLLHHHLHHBox 3 0xc350
def lynx2HLLHHHLHHHTree : Tree 7 :=
  (.leaf 3)
theorem lynx2HLLHHHLHHHRun : lynx2HLLHHHLHHHTree.run (check lynx2Rule) lynx2HLLHHHLHHHBox = true :=
  by
    decide +kernel
def lynx2HLLHHHLHHTree : Tree 7 :=
  .fork 3 0xc350 lynx2HLLHHHLHHLTree lynx2HLLHHHLHHHTree
theorem lynx2HLLHHHLHHRun : lynx2HLLHHHLHHTree.run (check lynx2Rule) lynx2HLLHHHLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHLHHLRun,lynx2HLLHHHLHHHRun⟩
def lynx2HLLHHHLHTree : Tree 7 :=
  .fork 1 0x32af lynx2HLLHHHLHLTree lynx2HLLHHHLHHTree
theorem lynx2HLLHHHLHRun : lynx2HLLHHHLHTree.run (check lynx2Rule) lynx2HLLHHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHLHLRun,lynx2HLLHHHLHHRun⟩
def lynx2HLLHHHLTree : Tree 7 :=
  .fork 6 0x4187 lynx2HLLHHHLLTree lynx2HLLHHHLHTree
theorem lynx2HLLHHHLRun : lynx2HLLHHHLTree.run (check lynx2Rule) lynx2HLLHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHLLRun,lynx2HLLHHHLHRun⟩

def lynx2HLLHHHHBox : Block 7 := Tree.upper lynx2HLLHHHBox 6 0x830e

def lynx2HLLHHHHLBox : Block 7 := Tree.lower lynx2HLLHHHHBox 6 0xc495

def lynx2HLLHHHHLLBox : Block 7 := Tree.lower lynx2HLLHHHHLBox 3 0xc350

def lynx2HLLHHHHLLLBox : Block 7 := Tree.lower lynx2HLLHHHHLLBox 1 0x32af
def lynx2HLLHHHHLLLTree : Tree 7 :=
  (Bits.readTree 1 0xd5100000000000000000000000000000002ff5186a0186a00f484000000000000000025fd186a0186a00008c0061a84)
theorem lynx2HLLHHHHLLLRun : lynx2HLLHHHHLLLTree.run (check lynx2Rule) lynx2HLLHHHHLLLBox = true :=
  by
    decide +kernel

def lynx2HLLHHHHLLHBox : Block 7 := Tree.upper lynx2HLLHHHHLLBox 1 0x32af
def lynx2HLLHHHHLLHTree : Tree 7 :=
  (Bits.readTree 6 0x86800000000000000000000000000000000697830d4030d40150b0239c00000000002234400000000000000002349186a0186a00ba540000000000000000000000000000000d2f061a8061a80365401fca00000000001ec480000000000000000619030d4030d40001b20061a8803960147a2e03ee0124f8bc668000000000000000b05e000000000000000011a48c3500c3500419c01dbc0000000000000000000000000000000697830d4030d40158b000000000000000067ad800000000000000018640c3500c3500006d00186a200f00051e8b810600493e281890009fdb031d0030d4258de00000000000000000000000000000008f2c30d4030d401b98040ca00000000003564a0000000000000000697830d4030d4011064000000000000000000000000000000101e061a8061a802ce404fae00000000000d27a0000000000000000770a30d4030d40001b20061a8803980147a2e03f00124f8b728800000000000000083e000000000000000001a5e0c3500c350045e8002d90000000000079f600000000000000003708186a0186a0000db00a3d17010700927c5020d0013fb605350061a840627010c8e3)
theorem lynx2HLLHHHHLLHRun : lynx2HLLHHHHLLHTree.run (check lynx2Rule) lynx2HLLHHHHLLHBox = true :=
  by
    decide +kernel
def lynx2HLLHHHHLLTree : Tree 7 :=
  .fork 1 0x32af lynx2HLLHHHHLLLTree lynx2HLLHHHHLLHTree
theorem lynx2HLLHHHHLLRun : lynx2HLLHHHHLLTree.run (check lynx2Rule) lynx2HLLHHHHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHHLLLRun,lynx2HLLHHHHLLHRun⟩

def lynx2HLLHHHHLHBox : Block 7 := Tree.upper lynx2HLLHHHHLBox 3 0xc350
def lynx2HLLHHHHLHTree : Tree 7 :=
  (.leaf 0x381a000000000000000000000000000000034bc186a0186a0)
theorem lynx2HLLHHHHLHRun : lynx2HLLHHHHLHTree.run (check lynx2Rule) lynx2HLLHHHHLHBox = true :=
  by
    decide +kernel
def lynx2HLLHHHHLTree : Tree 7 :=
  .fork 3 0xc350 lynx2HLLHHHHLLTree lynx2HLLHHHHLHTree
theorem lynx2HLLHHHHLRun : lynx2HLLHHHHLTree.run (check lynx2Rule) lynx2HLLHHHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHHLLRun,lynx2HLLHHHHLHRun⟩

def lynx2HLLHHHHHBox : Block 7 := Tree.upper lynx2HLLHHHHBox 6 0xc495
def lynx2HLLHHHHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx2HLLHHHHHRun : lynx2HLLHHHHHTree.run (check lynx2Rule) lynx2HLLHHHHHBox = true :=
  by
    decide +kernel
def lynx2HLLHHHHTree : Tree 7 :=
  .fork 6 0xc495 lynx2HLLHHHHLTree lynx2HLLHHHHHTree
theorem lynx2HLLHHHHRun : lynx2HLLHHHHTree.run (check lynx2Rule) lynx2HLLHHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHHLRun,lynx2HLLHHHHHRun⟩
def lynx2HLLHHHTree : Tree 7 :=
  .fork 6 0x830e lynx2HLLHHHLTree lynx2HLLHHHHTree
theorem lynx2HLLHHHRun : lynx2HLLHHHTree.run (check lynx2Rule) lynx2HLLHHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHHLRun,lynx2HLLHHHHRun⟩
def lynx2HLLHHTree : Tree 7 :=
  .fork 4 0x61a8 lynx2HLLHHLTree lynx2HLLHHHTree
theorem lynx2HLLHHRun : lynx2HLLHHTree.run (check lynx2Rule) lynx2HLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHHLRun,lynx2HLLHHHRun⟩
def lynx2HLLHTree : Tree 7 :=
  .fork 1 0x21ca lynx2HLLHLTree lynx2HLLHHTree
theorem lynx2HLLHRun : lynx2HLLHTree.run (check lynx2Rule) lynx2HLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLHLRun,lynx2HLLHHRun⟩
def lynx2HLLTree : Tree 7 :=
  .fork 2 0xf424 lynx2HLLLTree lynx2HLLHTree
theorem lynx2HLLRun : lynx2HLLTree.run (check lynx2Rule) lynx2HLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLLRun,lynx2HLLHRun⟩

def lynx2HLHBox : Block 7 := Tree.upper lynx2HLBox 4 0xc350

def lynx2HLHLBox : Block 7 := Tree.lower lynx2HLHBox 1 0x21ca
def lynx2HLHLTree : Tree 7 :=
  (Bits.readTree 5 0x9c38000000000000000000000000000000069c061a8061a80265430d4030d40000720186a09864186a0186a00a848e00000000000000001c6630d4030d401eb0080000000000000000b830c3500c35000047007a12180a48061a8200d70041873e3960000000000520200000003c5c000000000030d4030d401e05e000000000000000004ae30d4030d40001180186a0900e42000000000000000009b630d4030d400012001061cf62300000000002228e8000000fdb00000003e80c3500c350040600000000000800680000004ca800000036b030d4030d400018c0249f0bae9800000000000000000a660c3500c350000470061a82681cf00000000000000000969186a0186a00008f00830e7032d00f424305930010e52)
theorem lynx2HLHLRun : lynx2HLHLTree.run (check lynx2Rule) lynx2HLHLBox = true :=
  by
    decide +kernel

def lynx2HLHHBox : Block 7 := Tree.upper lynx2HLHBox 1 0x21ca

def lynx2HLHHLBox : Block 7 := Tree.lower lynx2HLHHBox 2 0xf424
def lynx2HLHHLTree : Tree 7 :=
  (Bits.readTree 5 0x1df100000000000000000000000000000001a5e0c3500c3500435e2000000000000000036b030d4030d401a0200000000000000000000000000000003670186a0186a00f550000000000000000982c000000000000000034bc186a0186a0000d80061a8401c900c495701f50124f8502af00c35049e390000000000034bc186a0186a00829c0000000000000000036b030d4030d401061c00000000000600c61a8061a802479e894b8000000000000a308c3500c350000478030d4200990020c3bf6e030d4030d40170d000000000000000131a100000000000000002e03186a0186a0000d90061a84d71d800000000000ab7461a8061a80242f000000000000000238bb083450000000000029ec186a0186a0000da0061a840180004187702eb0124f85050400c350405a800830e7)
theorem lynx2HLHHLRun : lynx2HLHHLTree.run (check lynx2Rule) lynx2HLHHLBox = true :=
  by
    decide +kernel

def lynx2HLHHHBox : Block 7 := Tree.upper lynx2HLHHBox 2 0xf424
def lynx2HLHHHTree : Tree 7 :=
  (Bits.readTree 5 0xd4000000000000000000000000000000000878861a8061a802ee090000000000000000092f186a0186a00c0980000000000000000000000000000000dac0c3500c35007bac000000000000000605b000000000000000006d6061a8061a80003640186a100728031255c07d80493e140ac0030d4121e2186a0186a00a3dd000000000000000000fa030d4030d401130a000000000000fa030d4030d4014c000000000000000b0e5c1e868000000000000fa030d4030d40001a800c350802f000830ef0ff0c3500c350063bc0000000000000004acaa00000000000000002c3030d4030d40001b400c3509f3a40000000000067ec61a8061a80394d000000000000000336630113100000000000125e186a0186a0000da0061a84017d004187702e90124f85054800c350405ae00830e7)
theorem lynx2HLHHHRun : lynx2HLHHHTree.run (check lynx2Rule) lynx2HLHHHBox = true :=
  by
    decide +kernel
def lynx2HLHHTree : Tree 7 :=
  .fork 2 0xf424 lynx2HLHHLTree lynx2HLHHHTree
theorem lynx2HLHHRun : lynx2HLHHTree.run (check lynx2Rule) lynx2HLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLHHLRun,lynx2HLHHHRun⟩
def lynx2HLHTree : Tree 7 :=
  .fork 1 0x21ca lynx2HLHLTree lynx2HLHHTree
theorem lynx2HLHRun : lynx2HLHTree.run (check lynx2Rule) lynx2HLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLHLRun,lynx2HLHHRun⟩
def lynx2HLTree : Tree 7 :=
  .fork 4 0xc350 lynx2HLLTree lynx2HLHTree
theorem lynx2HLRun : lynx2HLTree.run (check lynx2Rule) lynx2HLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLLRun,lynx2HLHRun⟩

def lynx2HHBox : Block 7 := Tree.upper lynx2HBox 2 0x124f8

def lynx2HHLBox : Block 7 := Tree.lower lynx2HHBox 4 0xc350

def lynx2HHLLBox : Block 7 := Tree.lower lynx2HHLBox 1 0x21ca
def lynx2HHLLTree : Tree 7 :=
  (Bits.readTree 5 0x759400000000000000000000000000000001fb630d4030d401e800000000000000000000000000000007678c3500c3500005f0061a82479c61a8061a80266ea000000000000000004698c3500c35005163a00000000000000000f55186a0186a00f8644000000000000000051f061a8061a80002380186a140524055730c0810030d41009a4020c39e04800000000000000000000020710000000000186a0186a00e83f000000000000000005e7186a0186a00008c00c3504017e0010e52)
theorem lynx2HHLLRun : lynx2HHLLTree.run (check lynx2Rule) lynx2HHLLBox = true :=
  by
    decide +kernel

def lynx2HHLHBox : Block 7 := Tree.upper lynx2HHLBox 1 0x21ca

def lynx2HHLHLBox : Block 7 := Tree.lower lynx2HHLHBox 2 0x155cc

def lynx2HHLHLLBox : Block 7 := Tree.lower lynx2HHLHLBox 4 0x61a8

def lynx2HHLHLLLBox : Block 7 := Tree.lower lynx2HHLHLLBox 2 0x13d62

def lynx2HHLHLLLLBox : Block 7 := Tree.lower lynx2HHLHLLLBox 6 0x830e

def lynx2HHLHLLLLLBox : Block 7 := Tree.lower lynx2HHLHLLLLBox 3 0xc350

def lynx2HHLHLLLLLLBox : Block 7 := Tree.lower lynx2HHLHLLLLLBox 6 0x4187
def lynx2HHLHLLLLLLTree : Tree 7 :=
  (Bits.readTree 6 0x16433c0000000000078cc61a8061a802a1780000000000000000000000000000000000013340c3500c350059900000000000000001bccd0000000000000000205c186a0186a0000db0030d44ac98000000000000000516de00000000000000003ff030d4030d40001b6004186f06f800000000000000071f800000000000000000d2f061a8061a800036c00c3516b5c80000000000000009a4480000000000000000836c61a8061a8000370004feda3800000000000000002907502ddb000000000001fca186a0186a0000da0032af205fe0061a84)
theorem lynx2HHLHLLLLLLRun : lynx2HHLHLLLLLLTree.run (check lynx2Rule) lynx2HHLHLLLLLLBox = true :=
  by
    decide +kernel

def lynx2HHLHLLLLLHBox : Block 7 := Tree.upper lynx2HHLHLLLLLBox 6 0x4187
def lynx2HHLHLLLLLHTree : Tree 7 :=
  (Bits.readTree 6 0x1a640000000000000000000000000000000834430d4030d40138e00bc400000000000000000000000000000003467186a0186a00a94000000000000000030f6c0000000000000000af5861a8061a800036800c3513e9a00000000000000000000000000000000000067d430d4030d40142d0000000000000000a636000000000000000015b30c3500c3500006d00186a200ef8031253cdcc026d20000000000000000000000000000000717630d4030d401d780016c80000000000449380000000000000001a5e0c3500c3500006d00186a2491100000000000000000000000000000000000034bc186a0186a00f65c000000000000000435e40000000000000000d2f061a8061a800036800c35100784018929c0fb400c3516fde80000000000000000000000000000000000013c38c3500c3500611000000000000000011c0f00000000000000002152186a0186a0000db0030d44bb960000000000000003e792000000000000000041ea30d4030d40001b600c494f0234000000000000000407c00000000000000000d2f061a8061a800036c00c35140fc0004feda49900000000000000013d320000000000000000210f186a0186a0000da0032af20d250061a84)
theorem lynx2HHLHLLLLLHRun : lynx2HHLHLLLLLHTree.run (check lynx2Rule) lynx2HHLHLLLLLHBox = true :=
  by
    decide +kernel
def lynx2HHLHLLLLLTree : Tree 7 :=
  .fork 6 0x4187 lynx2HHLHLLLLLLTree lynx2HHLHLLLLLHTree
theorem lynx2HHLHLLLLLRun : lynx2HHLHLLLLLTree.run (check lynx2Rule) lynx2HHLHLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLLLLLRun,lynx2HHLHLLLLLHRun⟩

def lynx2HHLHLLLLHBox : Block 7 := Tree.upper lynx2HHLHLLLLBox 3 0xc350
def lynx2HHLHLLLLHTree : Tree 7 :=
  (.leaf 0x22df0000000000002854186a0186a0)
theorem lynx2HHLHLLLLHRun : lynx2HHLHLLLLHTree.run (check lynx2Rule) lynx2HHLHLLLLHBox = true :=
  by
    decide +kernel
def lynx2HHLHLLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx2HHLHLLLLLTree lynx2HHLHLLLLHTree
theorem lynx2HHLHLLLLRun : lynx2HHLHLLLLTree.run (check lynx2Rule) lynx2HHLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLLLLRun,lynx2HHLHLLLLHRun⟩

def lynx2HHLHLLLHBox : Block 7 := Tree.upper lynx2HHLHLLLBox 6 0x830e

def lynx2HHLHLLLHLBox : Block 7 := Tree.lower lynx2HHLHLLLHBox 6 0xc495
def lynx2HHLHLLLHLTree : Tree 7 :=
  (Bits.readTree 7 0x525e00000000000000000000000000000002854186a0186a00d8f00000000000000000000000000000000d2f061a8061a8023bf00000000000000000000000000000003467186a0186a00d298092f8000000000068ee800000000000000016488c3500c3500006c80186a200e58051e8b80fb8030d426844000000000000000000000000000000085fe30d4030d401fb280000000000000000000000000000001c5d8c3500c350060cc09fd800000000002249c0000000000000000d2f061a8061a800036400c3510072c028f45c07dc0186a100ba400c351744b02f71000000000000000000000000000000034bc186a0186a00a490075100000000000000000000000000000001a5e0c3500c350059340004c0000000000119220000000000000000592230d4030d40001b40061a8803be0147a2fbef00ce600000000000000000000000000000001a5e0c3500c35007a080075a0000000000096400000000000000000697830d4030d40001b40061a8803c00147a2e04180061a8a088600c35080a920027f6d22d000000000000000000000000000000030c7186a0186a00bf5e0000000000000000221f186a0186a00008c0061a84017d0032af20d1c00c3504)
theorem lynx2HHLHLLLHLRun : lynx2HHLHLLLHLTree.run (check lynx2Rule) lynx2HHLHLLLHLBox = true :=
  by
    decide +kernel

def lynx2HHLHLLLHHBox : Block 7 := Tree.upper lynx2HHLHLLLHBox 6 0xc495
def lynx2HHLHLLLHHTree : Tree 7 :=
  (.leaf 0)
theorem lynx2HHLHLLLHHRun : lynx2HHLHLLLHHTree.run (check lynx2Rule) lynx2HHLHLLLHHBox = true :=
  by
    decide +kernel
def lynx2HHLHLLLHTree : Tree 7 :=
  .fork 6 0xc495 lynx2HHLHLLLHLTree lynx2HHLHLLLHHTree
theorem lynx2HHLHLLLHRun : lynx2HHLHLLLHTree.run (check lynx2Rule) lynx2HHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLLHLRun,lynx2HHLHLLLHHRun⟩
def lynx2HHLHLLLTree : Tree 7 :=
  .fork 6 0x830e lynx2HHLHLLLLTree lynx2HHLHLLLHTree
theorem lynx2HHLHLLLRun : lynx2HHLHLLLTree.run (check lynx2Rule) lynx2HHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLLLRun,lynx2HHLHLLLHRun⟩

def lynx2HHLHLLHBox : Block 7 := Tree.upper lynx2HHLHLLBox 2 0x13d62

def lynx2HHLHLLHLBox : Block 7 := Tree.lower lynx2HHLHLLHBox 6 0x830e
def lynx2HHLHLLHLTree : Tree 7 :=
  (Bits.readTree 8 0x4d6a8000000000011e40c3500c350065a030d4030d4010294000cc00000000006ddc000000000000000006d6061a8061a8020a401a520000000000000000000000000000000619a30d4030d40179380000000000000004abf800000000000000013418c3500c3500006d00186a279b200000000000000032a0e0000000000000000460630d4030d40001b400c494e05ca0061a8b07a4000000000000000812e400000000000000006d6061a8061a8026af8000000000000000b620000000000000000010580c3500c3500006d80186a280f10009fdb4d740000000000000008f4ec00000000000000006d6061a8061a800036400cabc81bfc0186a1306d0000000000001a14186a0186a009828000000000000000426f0000000000000000036b030d4030d4017f300000000000000035a57050f20000000000018e6186a0186a0000d90032af201e00061a84028600418770a1700c3504)
theorem lynx2HHLHLLHLRun : lynx2HHLHLLHLTree.run (check lynx2Rule) lynx2HHLHLLHLBox = true :=
  by
    decide +kernel

def lynx2HHLHLLHHBox : Block 7 := Tree.upper lynx2HHLHLLHBox 6 0x830e
def lynx2HHLHLLHHTree : Tree 7 :=
  (Bits.readTree 8 0x21aa000000000000000000000000000000011e40c3500c35004ba800000000000000000000000000000004c6a30d4030d4017af808cb00000000000b37a80000000000000000dac0c3500c3500006d0051e8bc3680000000000000000000000000000000619a30d4030d401cd0014c900000000000a61e000000000000000026da186a0186a0000d90030d4401cb00a3d1701f70030d45f8e400f1c00000000006424000000000000000006d6061a8061a8000368028f45fe0201ad00000000000000000000000000000000249f186a0186a008ba800f7800000000000e1260000000000000000416030d4030d40001b60061a8803c20147a2e041a0061a8a067e0027f6d4a9900000000000000001c2f186a0186a00008d0032af2074d0061a84083f00c4957086b00c3504)
theorem lynx2HHLHLLHHRun : lynx2HHLHLLHHTree.run (check lynx2Rule) lynx2HHLHLLHHBox = true :=
  by
    decide +kernel
def lynx2HHLHLLHTree : Tree 7 :=
  .fork 6 0x830e lynx2HHLHLLHLTree lynx2HHLHLLHHTree
theorem lynx2HHLHLLHRun : lynx2HHLHLLHTree.run (check lynx2Rule) lynx2HHLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLHLRun,lynx2HHLHLLHHRun⟩
def lynx2HHLHLLTree : Tree 7 :=
  .fork 2 0x13d62 lynx2HHLHLLLTree lynx2HHLHLLHTree
theorem lynx2HHLHLLRun : lynx2HHLHLLTree.run (check lynx2Rule) lynx2HHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLLRun,lynx2HHLHLLHRun⟩

def lynx2HHLHLHBox : Block 7 := Tree.upper lynx2HHLHLBox 4 0x61a8
def lynx2HHLHLHTree : Tree 7 :=
  (Bits.readTree 10 0x1d0e80000000000000000000000000000000dac0c3500c350043320000000000000000000000000000000360c30d4030d40170c8000000000000000a29500000000000000000c050c3500c35005ce20314800000000002d30400000000000000003ad230d4030d40001b4027ac471fb680000000000000000cc18c3500c350000470019579014d0030d4201c600624ab81dc0061a826d6061a8061a80289e000000000000000000000000000000036b030d4030d401ae200000000000000013ab500000000000000000ba10c3500c3500565e000000000000000553c80000000000000000351e30d4030d4014a08094980000000000000000000000000000000dac0c3500c35006c060000000000000002b3cc000000000000000041c630d4030d40001b40061a891098000000000000000956c00000000000000000759461a8061a800036c018929c0b9c0249f1640c8000000000000001184500000000000000000e878c3500c3500006d8009fdb027a009eb11c2d8000000000000000cbb1c00000000000000005b5861a8061a800036400cabc81bfc0186a12d7400000000000031a430d4030d4011868000000000000000b4a48000000000000000063f861a8061a803d4b0000000000000003566000115000000000001066186a0186a0000da0032af201e10061a84028600418770aa200c35040b0700830e7)
theorem lynx2HHLHLHRun : lynx2HHLHLHTree.run (check lynx2Rule) lynx2HHLHLHBox = true :=
  by
    decide +kernel
def lynx2HHLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx2HHLHLLTree lynx2HHLHLHTree
theorem lynx2HHLHLRun : lynx2HHLHLTree.run (check lynx2Rule) lynx2HHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLLRun,lynx2HHLHLHRun⟩

def lynx2HHLHHBox : Block 7 := Tree.upper lynx2HHLHBox 2 0x155cc
def lynx2HHLHHTree : Tree 7 :=
  (Bits.readTree 5 0x1ea480000000000000000000000000000000dac0c3500c350043580000000000000000000000000000000000061a8061a802f820000000000000004fc160000000000000000000030d4030d40001b200c3508039401892af11080000000000000000000000000000000b0b0c3500c35005a74002f400000000000ff5e00000000000000001f2430d4030d40001b400c3508039801892ae03f000c350a08340186a09b58186a0186a00c3500c35005658000000000000000e20f00000000000000000000061a8061a80003640186a13691800000000000000061a8061a802d3a00000000000000090bec1050c00000000000000030d4030d40001b200c350802fa00830ef51c000000000000000000000000000000036b030d4030d4018d48000000000000000d72c800000000000000006858c3500c3500006d0030d4240d6400000000000561461a8061a802d870000000000000002c6e90096b000000000000c12186a0186a0000da0061a84017f004187703750061a85067800c350406dd00830e7)
theorem lynx2HHLHHRun : lynx2HHLHHTree.run (check lynx2Rule) lynx2HHLHHBox = true :=
  by
    decide +kernel
def lynx2HHLHTree : Tree 7 :=
  .fork 2 0x155cc lynx2HHLHLTree lynx2HHLHHTree
theorem lynx2HHLHRun : lynx2HHLHTree.run (check lynx2Rule) lynx2HHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLHLRun,lynx2HHLHHRun⟩
def lynx2HHLTree : Tree 7 :=
  .fork 1 0x21ca lynx2HHLLTree lynx2HHLHTree
theorem lynx2HHLRun : lynx2HHLTree.run (check lynx2Rule) lynx2HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLLRun,lynx2HHLHRun⟩

def lynx2HHHBox : Block 7 := Tree.upper lynx2HHBox 4 0xc350
def lynx2HHHTree : Tree 7 :=
  (Bits.readTree 7 0x4a740000000000673e60000005560000000000030d4030d401dcc3800000000000000000000c3500c350041db700000000000000000000186a0186a00881000000000000000000000000000000003e80c3500c35006f20000000000000000b3c6400000000000000001f4061a8061a80003640186a100728031255c07d80493e140ac4055730ec1ff000000000000000001a2186a0186a00008e0021ca2042500c3504d05dc0000000000000000000061a8061a80314a58654c8000000000000000c3500c35006c5970d3cb000000000000000186a0186a00d8830d4030d4019370000000000000003e90d000000000000000007d0186a0186a0000d90061a84db06000000000000000186a0186a00ed480000000000000026a59835520000000000000000c3500c3500006c8030d4200be8020c3b817280927c281d000aae61e41f205ad7000000000000000186a0186a00008f0021ca2051600c350405d000830e7)
theorem lynx2HHHRun : lynx2HHHTree.run (check lynx2Rule) lynx2HHHBox = true :=
  by
    decide +kernel
def lynx2HHTree : Tree 7 :=
  .fork 4 0xc350 lynx2HHLTree lynx2HHHTree
theorem lynx2HHRun : lynx2HHTree.run (check lynx2Rule) lynx2HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HHLRun,lynx2HHHRun⟩
def lynx2HTree : Tree 7 :=
  .fork 2 0x124f8 lynx2HLTree lynx2HHTree
theorem lynx2HRun : lynx2HTree.run (check lynx2Rule) lynx2HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2HLRun,lynx2HHRun⟩
def lynx2Tree : Tree 7 :=
  .fork 2 0xc350 lynx2LTree lynx2HTree
theorem lynx2Run : lynx2Tree.run (check lynx2Rule) lynx2Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx2LRun,lynx2HRun⟩

end
end Wren.Lynx
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section

def lynx3Rule : Rule := ⟨0x16378,0x3d54,0,0xa73c8,0x8ca0,0,0x3e80,0x186a0⟩

def lynx3Box : Block 7 := ![(0,0x186a0),(0,0x4ee8),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]

def lynx3LBox : Block 7 := Tree.lower lynx3Box 2 0xc350

def lynx3LLBox : Block 7 := Tree.lower lynx3LBox 2 0x61a8

def lynx3LLLBox : Block 7 := Tree.lower lynx3LLBox 2 0x30d4

def lynx3LLLLBox : Block 7 := Tree.lower lynx3LLLBox 1 0x2774

def lynx3LLLLLBox : Block 7 := Tree.lower lynx3LLLLBox 2 0x186a

def lynx3LLLLLLBox : Block 7 := Tree.lower lynx3LLLLLBox 1 0x13ba

def lynx3LLLLLLLBox : Block 7 := Tree.lower lynx3LLLLLLBox 2 0xc35

def lynx3LLLLLLLLBox : Block 7 := Tree.lower lynx3LLLLLLLBox 4 0xc350
def lynx3LLLLLLLLTree : Tree 7 :=
  (Bits.readTree 5 0x2c09000000000003a2200def67b310000000000013ae101d0186a0007540adfa000000000004c9c000009a8f6000000000004434203a030d40065e2157400000000000dcf2000009b5b4000000000001d40203a030d4008ce8001d80186a09584000000000000000100d84464061a8016c740026c020c39eb8f000000000000000017f2b68ef000000000001b93101d0186a00031d000ee00061a3ea800000000001aabc00001546b6000000000004414203a030d4000b92148a600daf6372c00000000000901821f0630d4000a680016801061cff6800076556a3200000000000d6c023a5030d40003280016800c3503bdef00000c3118000000000007bb611d28186a000b4e000b500c3504038c00c350107a00009dd2)
theorem lynx3LLLLLLLLRun : lynx3LLLLLLLLTree.run (check lynx3Rule) lynx3LLLLLLLLBox = true :=
  by
    decide +kernel

def lynx3LLLLLLLHBox : Block 7 := Tree.upper lynx3LLLLLLLBox 4 0xc350
def lynx3LLLLLLLHTree : Tree 7 :=
  (Bits.readTree 7 0x17d7a0387f86230000000000030d4015d4e30d4000000181c4016197560600000008da30d401c13830d40000001602800000000001d08806f8b3d9d00000000000c350080e80c350003a9856fb00000000000264e000004d4750000000000186a0101d0186a0032f10ab5000000000006e7d000004dad00000000000186a0101d0186a004673000ec00c3504ac400000000000000030d402232630d400b6360013601061cf5c580000000000000000bf9db48e80000000000c350080e80c3500018e8007700030d1f5100000000000d56100000aa35e0000000000186a0101d0186a0005c90a44f006d8b1b8e00000000001869f10f83186a000533000b400830e7fb3e003b2ab51f0000000000186a011d28186a000194000b40061a81f1fd00df3c31180000000000186a011d28186a000b4e000b400c3504038b00c3501079f0009dd208b900f424509990124f85)
theorem lynx3LLLLLLLHRun : lynx3LLLLLLLHTree.run (check lynx3Rule) lynx3LLLLLLLHBox = true :=
  by
    decide +kernel
def lynx3LLLLLLLTree : Tree 7 :=
  .fork 4 0xc350 lynx3LLLLLLLLTree lynx3LLLLLLLHTree
theorem lynx3LLLLLLLRun : lynx3LLLLLLLTree.run (check lynx3Rule) lynx3LLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLLLRun,lynx3LLLLLLLHRun⟩

def lynx3LLLLLLHBox : Block 7 := Tree.upper lynx3LLLLLLBox 2 0xc35

def lynx3LLLLLLHLBox : Block 7 := Tree.lower lynx3LLLLLLHBox 4 0xc350
def lynx3LLLLLLHLTree : Tree 7 :=
  (Bits.readTree 9 0x18b4400000000000000000000000000000000000000004350461a801d07834db8000000000000b0000000000000000000000000004534c61a802d430003c0030d41217d830d40119260007a01061cfabd8000000000000000000000000000000000000a6d44074061a80217b4246d00000000000a60f0000000000000000000004ce2101d0186a008c22000ee00927c1f2000000000001a5320000000000000000000004186203a030d400ea78001d60027f6d7b5600000000000000000000021e2101d0186a006ea4000b50124f84c1eb0000000000000000000002bf6101d0186a007998000b400c4957c1100000000000ad8500000000000000000000000001368c186a007607000ec0061a85bc0c800000000000000018f782e5e44074061a802c0c0002d80186a070c46189a3f0c4600000000000000004074061a8061a80002e0030d41246a0063580000000000000001cf7880e80c350044db05e6b8049fcaabd00000000000236a084188c350017420005a0030d40d652dc3118000000000000000101d0186a0186a0000a300c3504026200830e70a4d00c3501)
theorem lynx3LLLLLLHLRun : lynx3LLLLLLHLTree.run (check lynx3Rule) lynx3LLLLLLHLBox = true :=
  by
    decide +kernel

def lynx3LLLLLLHHBox : Block 7 := Tree.upper lynx3LLLLLLHBox 4 0xc350
def lynx3LLLLLLHHTree : Tree 7 :=
  (Bits.readTree 9 0x88ee0000000000000000000000000000000000030d40203a030d40104241185e00000988ba0000000000186a00e09c186a002f0b0d5ea0000000000000000000000000000000000030d40203a030d4010bdc1236000000000005307800000000000000000000c350080e80c350046110007700493e0f8f00000000000d29900000000000000000000186a0101d0186a00753d000eb0013fb6bdad000000000000000000000c350080e80c350037520005a80927c260f5800000000000000000000c350080e80c35003ccc8005a00624ab827080927c2dbff60000000000000000c0de30d401e4e030d4015d4c0016c00c350386230777e186230000000000030d4016b4830d401d4b4001700186a09234c031ac00000000000000061a804074061a80226dc2f358024fe55644000000000061a80420c461a800ba08002d00186a071041c31180000000000186a00b5a4186a00dda4000a200c3504026100830e70a1500c3501)
theorem lynx3LLLLLLHHRun : lynx3LLLLLLHHTree.run (check lynx3Rule) lynx3LLLLLLHHBox = true :=
  by
    decide +kernel
def lynx3LLLLLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx3LLLLLLHLTree lynx3LLLLLLHHTree
theorem lynx3LLLLLLHRun : lynx3LLLLLLHTree.run (check lynx3Rule) lynx3LLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLHLRun,lynx3LLLLLLHHRun⟩
def lynx3LLLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx3LLLLLLLTree lynx3LLLLLLHTree
theorem lynx3LLLLLLRun : lynx3LLLLLLTree.run (check lynx3Rule) lynx3LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLLRun,lynx3LLLLLLHRun⟩

def lynx3LLLLLHBox : Block 7 := Tree.upper lynx3LLLLLBox 1 0x13ba
def lynx3LLLLLHTree : Tree 7 :=
  (Bits.readTree 3 0x2a8b8000000000000000077d0000000000000000c350080e80c3500292f0714c00000000000000000cdd00000000000000000000115f0186a0055f1000ef00c3505c2b4000000000000000094b041a1861a800872000278030d407a9f00000000000000000d428ee3e00000000000330f11d28186a0005e1000ee000c353)
theorem lynx3LLLLLHRun : lynx3LLLLLHTree.run (check lynx3Rule) lynx3LLLLLHBox = true :=
  by
    decide +kernel
def lynx3LLLLLTree : Tree 7 :=
  .fork 1 0x13ba lynx3LLLLLLTree lynx3LLLLLHTree
theorem lynx3LLLLLRun : lynx3LLLLLTree.run (check lynx3Rule) lynx3LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLRun,lynx3LLLLLHRun⟩

def lynx3LLLLHBox : Block 7 := Tree.upper lynx3LLLLBox 2 0x186a

def lynx3LLLLHLBox : Block 7 := Tree.lower lynx3LLLLHBox 4 0xc350
def lynx3LLLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x3bae800000000000000000000000000000000000000008e940c3500525e84f71000000000000000000000000000000000000000011d2813bea0dc3e000ef00c3504ba980000000000000000000000fcb101d0186a00d8630990c200000000000000018f9e30d40203a030d402a1820016e00c35038623057def862300000000000000001c13830d4030d40001700186a092fd0085280000000000000001a8a880e80c35007f8207d94059500000000000000000ea1e203a030d400bf9817c840123d20fa000000000001216a203a030d400d6b00016800277451db007c14000000000000000000004da3022788226fc2e2ec026728da080000000000000004da301955419348002d0004ee88064c0186a140d440186a06835dc31180000000000000000e09c186a0186a0000a200c350404fd00830e707a400c3501)
theorem lynx3LLLLHLRun : lynx3LLLLHLTree.run (check lynx3Rule) lynx3LLLLHLBox = true :=
  by
    decide +kernel

def lynx3LLLLHHBox : Block 7 := Tree.upper lynx3LLLLHBox 4 0xc350
def lynx3LLLLHHTree : Tree 7 :=
  (Bits.readTree 6 0x450c000000000000000000000000000000000001869f0e09c186a00a8780c67300000000000000001540000000000000000186a00e09c186a00c007000f000c3504b84000000c35006f160c35005b18061d400000000000000061a7c37de461a802dae400274030d41004f8020c39f12340000000000000000000061a803557461a80331f82f1a10000037ef2000000642b186a00b5a4186a00e8dc000b60061a81c311823945c31180000000000186a007ef4186a011bed000b800c3504b3e80f9280000000000c35005ad20c3500746e0412f000000182100000186a00b5a4186a0000000b4d0009f5b0cf90000000000186a00b5a4186a0011b8000b40013ba2fb240b2a000000000000000061a804074061a8017f302f9080247a41f64000000000061a804074061a801ad5c002d0004ee8806480493e140cf40186a0608e7c311800000000001869f07ef4186a011084000a200c350404d400830e7077a00c3501)
theorem lynx3LLLLHHRun : lynx3LLLLHHTree.run (check lynx3Rule) lynx3LLLLHHBox = true :=
  by
    decide +kernel
def lynx3LLLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx3LLLLHLTree lynx3LLLLHHTree
theorem lynx3LLLLHRun : lynx3LLLLHTree.run (check lynx3Rule) lynx3LLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLHLRun,lynx3LLLLHHRun⟩
def lynx3LLLLTree : Tree 7 :=
  .fork 2 0x186a lynx3LLLLLTree lynx3LLLLHTree
theorem lynx3LLLLRun : lynx3LLLLTree.run (check lynx3Rule) lynx3LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLRun,lynx3LLLLHRun⟩

def lynx3LLLHBox : Block 7 := Tree.upper lynx3LLLBox 1 0x2774
def lynx3LLLHTree : Tree 7 :=
  (Bits.readTree 3 0x25d8c0000000000000000000000000000000000061a7c4074061a802844026160000000000000000000000000006a34000000000023a502441a11e1a001e20186a0b30b0000000000000000061f000000000000000000696101d0186a00436c000f100c3501ff9a00000000000000000db538bd700000000000000011d28166300377b000f000186a3)
theorem lynx3LLLHRun : lynx3LLLHTree.run (check lynx3Rule) lynx3LLLHBox = true :=
  by
    decide +kernel
def lynx3LLLTree : Tree 7 :=
  .fork 1 0x2774 lynx3LLLLTree lynx3LLLHTree
theorem lynx3LLLRun : lynx3LLLTree.run (check lynx3Rule) lynx3LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLRun,lynx3LLLHRun⟩

def lynx3LLHBox : Block 7 := Tree.upper lynx3LLBox 2 0x30d4
def lynx3LLHTree : Tree 7 :=
  (Bits.readTree 4 0x23d9400000000000000000e82000000e7980000030d3e1c13830d40204e01e08800000000000000003df400000000000000061a803827061a8039d942f8c00000000000000030d32135a62f7922f74c1aaec00e1cd4a2c000000000030d4016f30277aa23fa0001680186a0202fa00277440530004ee8530b0000000fb390000000000000007c7370000000000101d013a0a139a0098580000000fad80000000000000000000000000000008e9408eda88eda800788061a824c2c000000000000000000000000000000000000000003db2c61a8051ff02dee00000000001e88430d402859e000ea01061ce0324004ee8530b000000000000000002502000000000000000159510e09c186a0137240df080063444f40000000000002e5c0d7d2186a00eb5f000b4002774201d100c350105c900c3505)
theorem lynx3LLHRun : lynx3LLHTree.run (check lynx3Rule) lynx3LLHBox = true :=
  by
    decide +kernel
def lynx3LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx3LLLTree lynx3LLHTree
theorem lynx3LLRun : lynx3LLTree.run (check lynx3Rule) lynx3LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLRun,lynx3LLHRun⟩

def lynx3LHBox : Block 7 := Tree.upper lynx3LBox 2 0x61a8

def lynx3LHLBox : Block 7 := Tree.lower lynx3LHBox 4 0xc350
def lynx3LHLTree : Tree 7 :=
  (Bits.readTree 2 0x9858000000000000000004b00000008ff20000000000043018c3500c35004c2c000000181fc00000058c4000010bcf0000000000035f4861a8061a80003c40249f0e830000000000000000142300000000000000000000087a4186a0186a00d666006f966aa40000000000000000943c186a0186a0000b400c350101ca0027742)
theorem lynx3LHLRun : lynx3LHLTree.run (check lynx3Rule) lynx3LHLBox = true :=
  by
    decide +kernel

def lynx3LHHBox : Block 7 := Tree.upper lynx3LHBox 4 0xc350
def lynx3LHHTree : Tree 7 :=
  (Bits.readTree 5 0x9858000000345580000000000000009e9b800000c350032498c3500b5d684c2c000000278a40000005884000000000000000000001482061a8061a802800038061a8080920061a824c2c0000000bbdc000000000000000b6a380000061a6c18c705a9945a994285400000063ec00000000000a0fc30d4030d401ea8400000000000000003da20000032e7600000000000fde830d4030d40001e00124f8740001c030d40407b0030d4100c24020c39e4e800000000000000000000000000000000000000002fa90c3500c350056300000000000000000000012b4c61a8061a8030c4630c460000019c8540000061a800c5985c6545c57c002e0030d4040604030d41204800000000000000001a8a0000000000000000000003e8a186a0186a00cee800000000000000000000192c0c3500c3500004e8041873d30c076e800000000000000061a4c091e45f1485f0b4002c4030d406b390000044fe50000000000000000110d8c3500c35006ec4026571bdd20000000000000000393c30d4030d40001640186a0907a4000006100d0000000000186930247917c5217c2d0b0d4009e86c9bf0000000000186a002436179611794d000b400830e7019500c350103520009dd206120013ba208d60027742)
theorem lynx3LHHRun : lynx3LHHTree.run (check lynx3Rule) lynx3LHHBox = true :=
  by
    decide +kernel
def lynx3LHTree : Tree 7 :=
  .fork 4 0xc350 lynx3LHLTree lynx3LHHTree
theorem lynx3LHRun : lynx3LHTree.run (check lynx3Rule) lynx3LHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LHLRun,lynx3LHHRun⟩
def lynx3LTree : Tree 7 :=
  .fork 2 0x61a8 lynx3LLTree lynx3LHTree
theorem lynx3LRun : lynx3LTree.run (check lynx3Rule) lynx3LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLRun,lynx3LHRun⟩

def lynx3HBox : Block 7 := Tree.upper lynx3Box 2 0xc350

def lynx3HLBox : Block 7 := Tree.lower lynx3HBox 0 0xc350

def lynx3HLLBox : Block 7 := Tree.lower lynx3HLBox 0 0x61a8
def lynx3HLLTree : Tree 7 :=
  (Bits.readTree 8 0x130b00000029f20000006fdde00000c3118c311800000002f7186a0186a00a891000004c414800000060200000000000c3500c35006fd00e070000000000000000000000000061a8061a802ea30025ce74bb80000000000000000000061a8061a80002d0004ee8b79e07044000000000000000000000000030d4030d4017588012dd38dd60000000000000000000030d4030d4000168002774403220249f0bbbc037300000000000000000000000000186a0186a00bb6d0095f9a2ce00000000000000000000186a0186a0000b40013ba2dc701b9b80000000000000000000000000c3500c35005dd9804accc9f7000000000000000000000c3500c3500005a0009dd100c880927c281a700aae61d0000700c350406fb00830e707dc002774298580000014f650000037fba000006188c6188c00000007800c3500c35006473804164dafb000000000000000002180c3500c3500005a0013ba100e88061a82cc2c000000a746400001bf450000030c4630c46061a800ac9c5e8b45e84c32d1c01fda48624000000000000000016a461a8061a80002d0009dd0a61600000053afe00000df8c4000018623186230000000646a30d4030d4015086000008ac510000000be300000007d0186a0186a00bb980095b999a300000000000000002bb3186a0186a0000b400830e70195002774202b200c350504af0124f83)
theorem lynx3HLLRun : lynx3HLLTree.run (check lynx3Rule) lynx3HLLBox = true :=
  by
    decide +kernel

def lynx3HLHBox : Block 7 := Tree.upper lynx3HLBox 0 0x61a8
def lynx3HLHTree : Tree 7 :=
  (Bits.readTree 4 0x2060000000000066ed8000021fe3000000000000000000000c3500c35004c2c0000000000000000198b800000000000000000000018a861a8061a802254e00000da31c0000000000000000000030d4030d400016a004ee8530b0000000000000000065600000000000000000000000ab4186a0186a00888e80000331ef800000000000000000000c3500c3500005a8013ba100e90061a82cc2c0000000000000000192a00000000000000000000009e0461a8061a802173c000009b7920000000000000000000030d4030d400016a004ee850bfc0000044672000000000000000007d0186a0186a0000b500c350502b30124f8306af0013fb6)
theorem lynx3HLHRun : lynx3HLHTree.run (check lynx3Rule) lynx3HLHBox = true :=
  by
    decide +kernel
def lynx3HLTree : Tree 7 :=
  .fork 0 0x61a8 lynx3HLLTree lynx3HLHTree
theorem lynx3HLRun : lynx3HLTree.run (check lynx3Rule) lynx3HLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HLLRun,lynx3HLHRun⟩

def lynx3HHBox : Block 7 := Tree.upper lynx3HBox 0 0xc350

def lynx3HHLBox : Block 7 := Tree.lower lynx3HHBox 2 0x124f8

def lynx3HHLLBox : Block 7 := Tree.lower lynx3HHLBox 4 0xc350

def lynx3HHLLLBox : Block 7 := Tree.lower lynx3HHLLBox 2 0xf424
def lynx3HHLLLTree : Tree 7 :=
  (Bits.readTree 2 0x130b00000002460000000092a1bed600000000000000005208186a0186a00cd5c000000000000000012207133c000000000000000189e061a8061a80003b8020c39eeae00000000000000000000567ba000000000000000045a3186a0186a00b82a008a209b5d00000000000000003e82186a0186a0000b400c350401ce0027742)
theorem lynx3HHLLLRun : lynx3HHLLLTree.run (check lynx3Rule) lynx3HHLLLBox = true :=
  by
    decide +kernel

def lynx3HHLLHBox : Block 7 := Tree.upper lynx3HHLLBox 2 0xf424

def lynx3HHLLHLBox : Block 7 := Tree.lower lynx3HHLLHBox 1 0x2774
def lynx3HHLLHLTree : Tree 7 :=
  (Bits.readTree 3 0xff8200000000000748a0000000000000000000000000036b030d4030d4019dfc000000000000000049a0e33d400000000000000008a6061a8061a80003bc030d4123c485a50000000000000000044e030d4030d400013a01061cf485c0000000000065f4000025cc5800000000000000005b2461a8061a8039bf0000000000006c70177d57d71000000000000000015fc186a0186a00d4810055d57fc3000000000000000011d8186a0186a0000b40124f8101ce00c350402e90013ba2)
theorem lynx3HHLLHLRun : lynx3HHLLHLTree.run (check lynx3Rule) lynx3HHLLHLBox = true :=
  by
    decide +kernel

def lynx3HHLLHHBox : Block 7 := Tree.upper lynx3HHLLHBox 1 0x2774
def lynx3HHLLHHTree : Tree 7 :=
  (Bits.readTree 11 0x130b0000000071e0000000000000000f41c0000000000034bc186a0186a00ff2d0000000000000000000000000000000000000000034bc186a0186a009858000000000000000007bb991e1800000000000000016360c3500c35004c2c0000000000000000015e1163a00000000000000000bce861a8061a80226c1e4a00000000000000000113518e5c0000000000000000d2f061a8061a800040001061dfea0800000000000000001049f6c6800000000000000022d80c3500c350000778086471ee2e00000000000000001cba7f29400000000000000005b8630d4030d40001dc00765c408a401061cf30b00000000000000000000047349000000000000000041aa186a0186a00e3681eed4000000000000000000011469000000000000000010fa461a8061a8020c7c21d18000000000000000000011f3880000000000000000f19061a8061a80376902183c000000000000000000013142c0000000000000001482061a8061a800041000c351408d0004fed80d8801061dc11fc020c39fc0400000000000000000224a34a500000000000000001a920c3500c35000077801d97177b980000000000000000082a1c46000000000000000029040c3500c35000078008647183710030d42da6180000000000000002d3500000000000000000000017368c3500c3500007800aae60d000070124f810dcc0061a840ee800c3504)
theorem lynx3HHLLHHRun : lynx3HHLLHHTree.run (check lynx3Rule) lynx3HHLLHHBox = true :=
  by
    decide +kernel
def lynx3HHLLHTree : Tree 7 :=
  .fork 1 0x2774 lynx3HHLLHLTree lynx3HHLLHHTree
theorem lynx3HHLLHRun : lynx3HHLLHTree.run (check lynx3Rule) lynx3HHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLLHLRun,lynx3HHLLHHRun⟩
def lynx3HHLLTree : Tree 7 :=
  .fork 2 0xf424 lynx3HHLLLTree lynx3HHLLHTree
theorem lynx3HHLLRun : lynx3HHLLTree.run (check lynx3Rule) lynx3HHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLLLRun,lynx3HHLLHRun⟩

def lynx3HHLHBox : Block 7 := Tree.upper lynx3HHLBox 4 0xc350
def lynx3HHLHTree : Tree 7 :=
  (Bits.readTree 6 0x579c8000000000000000000000000000000000000000010918c3500c35004c2c0000000000000000023b9015c000000000000000006d6061a8061a80003c4030d412123186a0186a00edb800000000000000002576638fc0000000000000000368630d4030d40138fc000000000000000000000588c61a8061a800027c0493e0406e8030d4100880020c39e616000000000000000001fbc3160c000000000000000059e030d4030d4012f1800000000000000005f98e92d0000000000000000189e0c3500c3500007700418738105807a121fb780000000000000000152233b3c00000000000000000f8f186a0186a009f4211c3800000000000000008c10c3500c3500004e8041873c54a00000000000000002eda25206000000000000000038d230d4030d40001dc01e8487776c00000000000000000000af240000000000000000002ec61a8061a802eff0000000000035808000023726800000000000000000000c3500c3500007780927c0f09000000000000000001b562db0500000000000000000801186a0186a00a8a6000000000000000036c043074000000000000000024d630d4030d40001de01e8487a482b88400000000000000000aa5186a0186a00009d00830e7e0e8000000000015e280413df43b800000000000000001f4061a8061a802c37000000000004e42011237e85c00000000000000000d05186a0186a0000ee00f424302080009dd2050700c3504073d0013ba20a3b0027742)
theorem lynx3HHLHRun : lynx3HHLHTree.run (check lynx3Rule) lynx3HHLHBox = true :=
  by
    decide +kernel
def lynx3HHLTree : Tree 7 :=
  .fork 4 0xc350 lynx3HHLLTree lynx3HHLHTree
theorem lynx3HHLRun : lynx3HHLTree.run (check lynx3Rule) lynx3HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLLRun,lynx3HHLHRun⟩

def lynx3HHHBox : Block 7 := Tree.upper lynx3HHBox 2 0x124f8

def lynx3HHHLBox : Block 7 := Tree.lower lynx3HHHBox 4 0xc350

def lynx3HHHLLBox : Block 7 := Tree.lower lynx3HHHLBox 1 0x2774
def lynx3HHHLLTree : Tree 7 :=
  (Bits.readTree 6 0x1002200000000000000002768ae8780000000000000000109c30d4030d40101a20000000000095a600000000000000000000000000136430d4030d40110b000000000000000002d3e8d08000000000000000001ef030d4030d401adf400000000000000006bf0000000000000000000000100430d4030d40001e00249f0204180186a091485663f0000000000000000129c186a0186a00009d00830e7834c000000000004874000000000000000000000000000c9c186a0186a00e33200000000000000002c788be2c0000000000000000347430d4030d401a702000000000000000070700000000000000000000001f1830d4030d40001e00249f0204160186a090ae563a60000000000000000199c186a0186a00009d00830e703f00061a85080d0155cc3e186000000000003e5e00001145360000000000000000000030d4030d401691800000000000391805e69219880000000000000000226861a8061a803e1700000000000645e00f2b84577000000000000000006e4186a0186a0000ee0009dd2020900c350403240013ba2)
theorem lynx3HHHLLRun : lynx3HHHLLTree.run (check lynx3Rule) lynx3HHHLLBox = true :=
  by
    decide +kernel

def lynx3HHHLHBox : Block 7 := Tree.upper lynx3HHHLBox 1 0x2774

def lynx3HHHLHLBox : Block 7 := Tree.lower lynx3HHHLHBox 3 0xc350

def lynx3HHHLHLLBox : Block 7 := Tree.lower lynx3HHHLHLBox 0 0x124f8
def lynx3HHHLHLLTree : Tree 7 :=
  (.leaf 0x11af3000000000000000061050000000000000000000000e95186a0186a0)
theorem lynx3HHHLHLLRun : lynx3HHHLHLLTree.run (check lynx3Rule) lynx3HHHLHLLBox = true :=
  by
    decide +kernel

def lynx3HHHLHLHBox : Block 7 := Tree.upper lynx3HHHLHLBox 0 0x124f8

def lynx3HHHLHLHLBox : Block 7 := Tree.lower lynx3HHHLHLHBox 3 0x61a8

def lynx3HHHLHLHLLBox : Block 7 := Tree.lower lynx3HHHLHLHLBox 2 0x155cc

def lynx3HHHLHLHLLLBox : Block 7 := Tree.lower lynx3HHHLHLHLLBox 0 0x155cc
def lynx3HHHLHLHLLLTree : Tree 7 :=
  (.leaf 0xc4860000000000000000640900000000000000000000018b5186a0186a0)
theorem lynx3HHHLHLHLLLRun : lynx3HHHLHLHLLLTree.run (check lynx3Rule) lynx3HHHLHLHLLLBox = true :=
  by
    decide +kernel

def lynx3HHHLHLHLLHBox : Block 7 := Tree.upper lynx3HHHLHLHLLBox 0 0x155cc

def lynx3HHHLHLHLLHLBox : Block 7 := Tree.lower lynx3HHHLHLHLLHBox 3 0x30d4

def lynx3HHHLHLHLLHLLBox : Block 7 := Tree.lower lynx3HHHLHLHLLHLBox 4 0x61a8
def lynx3HHHLHLHLLHLLTree : Tree 7 :=
  (Bits.readTree 9 0x318cc4c2c000000000000000000001750340000000000000000a29c61a8061a80261601175000000000000000000000b451e00000000000000004f4a30d4030d400020a00830ef22e000000000000000000000b58c80000000000000000493630d4030d40001e0008a16530b0130b0000000000000000000005a6c4000000000000000034bc186a0186a00985804382000000000000000000002af06000000000000000016e78c3500c35006d8489858000000000000000000002c0aa0000000000000000173f8c3500c35004c2c01bb9c000000000000000000014c5340000000000000000b9fc61a8061a800041400830dc08d4004feda61600fac200000000000000000000ac0bc0000000000000000697830d4030d40130b0092cb000000000000000000004f680000000000000000036db186a0186a00010501312d302360030d4505c80041877985800000000000000000158b040d000000000000000019ca0c3500c3500686d000000000000000000005befd0000000000000000343a186a0186a0000ef0041877020c00450b20931013d623cde70000000000000000821b0000000000000000000002953186a0186a0000f0016e3610dca00830e798580000000000000000079fa67bd000000000000000010530c3500c35004390800000000000000007632a0c900000000000000000f1e0c3500c35006e1600000000000000000ae65638800000000000000002d0b186a0186a0000ef013d623020b00830e70328003b2e2)
theorem lynx3HHHLHLHLLHLLRun : lynx3HHHLHLHLLHLLTree.run (check lynx3Rule) lynx3HHHLHLHLLHLLBox = true :=
  by
    decide +kernel

def lynx3HHHLHLHLLHLHBox : Block 7 := Tree.upper lynx3HHHLHLHLLHLBox 4 0x61a8
def lynx3HHHLHLHLLHLHTree : Tree 7 :=
  (Bits.readTree 4 0x15bd600000000000000001bb89af980000000000000000213630d4030d40130b00000000000000000041a519f200000000000000002336186a0186a008af707fa7000000000000000006064d84700000000000000002336186a0186a0001040041877022100830e7a53a00000000000000000ee95638500000000000000001ad9186a0186a0000f0003b2e20369013d623)
theorem lynx3HHHLHLHLLHLHRun : lynx3HHHLHLHLLHLHTree.run (check lynx3Rule) lynx3HHHLHLHLLHLHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx3HHHLHLHLLHLLTree lynx3HHHLHLHLLHLHTree
theorem lynx3HHHLHLHLLHLRun : lynx3HHHLHLHLLHLTree.run (check lynx3Rule) lynx3HHHLHLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLHLLRun,lynx3HHHLHLHLLHLHRun⟩

def lynx3HHHLHLHLLHHBox : Block 7 := Tree.upper lynx3HHHLHLHLLHBox 3 0x30d4
def lynx3HHHLHLHLLHHTree : Tree 7 :=
  (.leaf 0xe5a0000000000000000000000000000000000000000001a55186a0186a0)
theorem lynx3HHHLHLHLLHHRun : lynx3HHHLHLHLLHHTree.run (check lynx3Rule) lynx3HHHLHLHLLHHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLLHTree : Tree 7 :=
  .fork 3 0x30d4 lynx3HHHLHLHLLHLTree lynx3HHHLHLHLLHHTree
theorem lynx3HHHLHLHLLHRun : lynx3HHHLHLHLLHTree.run (check lynx3Rule) lynx3HHHLHLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLHLRun,lynx3HHHLHLHLLHHRun⟩
def lynx3HHHLHLHLLTree : Tree 7 :=
  .fork 0 0x155cc lynx3HHHLHLHLLLTree lynx3HHHLHLHLLHTree
theorem lynx3HHHLHLHLLRun : lynx3HHHLHLHLLTree.run (check lynx3Rule) lynx3HHHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLLRun,lynx3HHHLHLHLLHRun⟩

def lynx3HHHLHLHLHBox : Block 7 := Tree.upper lynx3HHHLHLHLBox 2 0x155cc
def lynx3HHHLHLHLHTree : Tree 7 :=
  (Bits.readTree 3 0x4c2c000000000000000003f355d7d400000000000000003ee861a8061a80337d800000000000000006b22a822800000000000000000000c3500c3500478009243000000000000000007165630700000000000000001afb186a0186a0081cd00000000000000000ee25ad7600000000000000001383186a0186a0000f0003b2e2021f0061a85033a00830e7)
theorem lynx3HHHLHLHLHRun : lynx3HHHLHLHLHTree.run (check lynx3Rule) lynx3HHHLHLHLHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLTree : Tree 7 :=
  .fork 2 0x155cc lynx3HHHLHLHLLTree lynx3HHHLHLHLHTree
theorem lynx3HHHLHLHLRun : lynx3HHHLHLHLTree.run (check lynx3Rule) lynx3HHHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLRun,lynx3HHHLHLHLHRun⟩

def lynx3HHHLHLHHBox : Block 7 := Tree.upper lynx3HHHLHLHBox 3 0x61a8
def lynx3HHHLHLHHTree : Tree 7 :=
  (.leaf 0xfe420000000000000000000000000000000000000000011f7186a0186a0)
theorem lynx3HHHLHLHHRun : lynx3HHHLHLHHTree.run (check lynx3Rule) lynx3HHHLHLHHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHTree : Tree 7 :=
  .fork 3 0x61a8 lynx3HHHLHLHLTree lynx3HHHLHLHHTree
theorem lynx3HHHLHLHRun : lynx3HHHLHLHTree.run (check lynx3Rule) lynx3HHHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLRun,lynx3HHHLHLHHRun⟩
def lynx3HHHLHLTree : Tree 7 :=
  .fork 0 0x124f8 lynx3HHHLHLLTree lynx3HHHLHLHTree
theorem lynx3HHHLHLRun : lynx3HHHLHLTree.run (check lynx3Rule) lynx3HHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLLRun,lynx3HHHLHLHRun⟩

def lynx3HHHLHHBox : Block 7 := Tree.upper lynx3HHHLHBox 3 0xc350
def lynx3HHHLHHTree : Tree 7 :=
  (.leaf 0xc3bc0000000000000000000000000000000000000000019c6186a0186a0)
theorem lynx3HHHLHHRun : lynx3HHHLHHTree.run (check lynx3Rule) lynx3HHHLHHBox = true :=
  by
    decide +kernel
def lynx3HHHLHTree : Tree 7 :=
  .fork 3 0xc350 lynx3HHHLHLTree lynx3HHHLHHTree
theorem lynx3HHHLHRun : lynx3HHHLHTree.run (check lynx3Rule) lynx3HHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLRun,lynx3HHHLHHRun⟩
def lynx3HHHLTree : Tree 7 :=
  .fork 1 0x2774 lynx3HHHLLTree lynx3HHHLHTree
theorem lynx3HHHLRun : lynx3HHHLTree.run (check lynx3Rule) lynx3HHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLLRun,lynx3HHHLHRun⟩

def lynx3HHHHBox : Block 7 := Tree.upper lynx3HHHBox 4 0xc350
def lynx3HHHHTree : Tree 7 :=
  (Bits.readTree 3 0x1e3d4000000000000000019f1128f400000000000000001f4061a8061a80214e0000000000059868000018088000000000000000000000c3500c35005eb30000000000021150152743cb000000000000000000000186a0186a00a70000000000107db000004f06000000000000000000000186a0186a0000e80124f81020300c3504031e0027742)
theorem lynx3HHHHRun : lynx3HHHHTree.run (check lynx3Rule) lynx3HHHHBox = true :=
  by
    decide +kernel
def lynx3HHHTree : Tree 7 :=
  .fork 4 0xc350 lynx3HHHLTree lynx3HHHHTree
theorem lynx3HHHRun : lynx3HHHTree.run (check lynx3Rule) lynx3HHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLRun,lynx3HHHHRun⟩
def lynx3HHTree : Tree 7 :=
  .fork 2 0x124f8 lynx3HHLTree lynx3HHHTree
theorem lynx3HHRun : lynx3HHTree.run (check lynx3Rule) lynx3HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLRun,lynx3HHHRun⟩
def lynx3HTree : Tree 7 :=
  .fork 0 0xc350 lynx3HLTree lynx3HHTree
theorem lynx3HRun : lynx3HTree.run (check lynx3Rule) lynx3HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HLRun,lynx3HHRun⟩
def lynx3Tree : Tree 7 :=
  .fork 2 0xc350 lynx3LTree lynx3HTree
theorem lynx3Run : lynx3Tree.run (check lynx3Rule) lynx3Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LRun,lynx3HRun⟩

end
end Wren.Lynx
end Packet617

/- Rational certificates for normalized tail masses at most 1.12. -/

namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section

def lynx4Rule : Rule := ⟨0x1449c,0x2ee0,0,0xa73c8,0x8ca0,0,0x3e80,0x186a0⟩

def lynx4Box : Block 7 := ![(0x186a0,0x1b580),(0,0x4ee8),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]

def lynx4LBox : Block 7 := Tree.lower lynx4Box 2 0xc350

def lynx4LLBox : Block 7 := Tree.lower lynx4LBox 2 0x61a8

def lynx4LLLBox : Block 7 := Tree.lower lynx4LLBox 2 0x30d4

def lynx4LLLLBox : Block 7 := Tree.lower lynx4LLLBox 4 0xc350

def lynx4LLLLLBox : Block 7 := Tree.lower lynx4LLLLBox 2 0x186a

def lynx4LLLLLLBox : Block 7 := Tree.lower lynx4LLLLLBox 3 0xc350

def lynx4LLLLLLLBox : Block 7 := Tree.lower lynx4LLLLLLBox 1 0x2774

def lynx4LLLLLLLLBox : Block 7 := Tree.lower lynx4LLLLLLLBox 2 0xc35

def lynx4LLLLLLLLLBox : Block 7 := Tree.lower lynx4LLLLLLLLBox 4 0x61a8
def lynx4LLLLLLLLLTree : Tree 7 :=
  (Bits.readTree 2 0xc5bc0000000000000000000081cd40000000000000001368c11d2802977095ee00000000000000000000c31180000000000000001368c0e9fe0167c000f00013ba2b4974000000000000000153d8186a00189b0009000830e7)
theorem lynx4LLLLLLLLLRun : lynx4LLLLLLLLLTree.run (check lynx4Rule) lynx4LLLLLLLLLBox = true :=
  by
    decide +kernel

def lynx4LLLLLLLLHBox : Block 7 := Tree.upper lynx4LLLLLLLLBox 4 0x61a8
def lynx4LLLLLLLLHTree : Tree 7 :=
  (Bits.readTree 14 0x2b0d4000000000000000000000000000000000000000045fcc61a800a09028d500000000000000000000a0d44000000000000000117f8186a001445000ee0013ba2bb1dd00000000000000011d28186a0014a50009000830e7fa60000000000000000000012ccae00000000000000023a502ee000630a11c1200000000000000000000c36440000000000000002473823bd8092d01271c000000000000000000030c46000000000000039c474a0521d8090c03b4200000000000000000000c31180000000000000001070a186a000b840e084000000000000000000030c460000000000000000418dc61a8002dbc22f9800000000000000000006188c000000000000000085298c350005d9844f600000000000000000000c311800000000000000010d76186a00150f080000e0009dc59d78000000000000000000030c460000000000000000474a061a8002d08003bc02ab99408f406784040d600049edb0c4600000000000000004192861a8002d9000240039561ee2f000000000000000000006188c00000000000000008e94084d0004f98007780493e283248009fdb6188c00000000000163188e940c350006310004800624abe188c000000000001c4808e940c35000631000480041873c000070030d44090e0009dd20a2900061a30b450013ba20c600061a84)
theorem lynx4LLLLLLLLHRun : lynx4LLLLLLLLHTree.run (check lynx4Rule) lynx4LLLLLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLLLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx4LLLLLLLLLTree lynx4LLLLLLLLHTree
theorem lynx4LLLLLLLLRun : lynx4LLLLLLLLTree.run (check lynx4Rule) lynx4LLLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLLLLRun,lynx4LLLLLLLLHRun⟩

def lynx4LLLLLLLHBox : Block 7 := Tree.upper lynx4LLLLLLLBox 2 0xc35
def lynx4LLLLLLLHTree : Tree 7 :=
  (Bits.readTree 2 0x4c2c000000000000000000000000000000000000000004cb98520801fe4c26160000000104200000000000000000000000000000026fd414f680b122001e200c350b368c10f0306eb80003d00830e7)
theorem lynx4LLLLLLLHRun : lynx4LLLLLLLHTree.run (check lynx4Rule) lynx4LLLLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx4LLLLLLLLTree lynx4LLLLLLLHTree
theorem lynx4LLLLLLLRun : lynx4LLLLLLLTree.run (check lynx4Rule) lynx4LLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLLLRun,lynx4LLLLLLLHRun⟩

def lynx4LLLLLLHBox : Block 7 := Tree.upper lynx4LLLLLLBox 1 0x2774
def lynx4LLLLLLHTree : Tree 7 :=
  (Bits.readTree 1 0x22694000000000000000000000000000000000000000026d180d4c8081a010c9d000000000000000000005855800000000000000013dac0753001ae0000f1000c353)
theorem lynx4LLLLLLHRun : lynx4LLLLLLHTree.run (check lynx4Rule) lynx4LLLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLLTree : Tree 7 :=
  .fork 1 0x2774 lynx4LLLLLLLTree lynx4LLLLLLHTree
theorem lynx4LLLLLLRun : lynx4LLLLLLTree.run (check lynx4Rule) lynx4LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLLRun,lynx4LLLLLLHRun⟩

def lynx4LLLLLHBox : Block 7 := Tree.upper lynx4LLLLLBox 3 0xc350
def lynx4LLLLLHTree : Tree 7 :=
  (.leaf 0x2c9800000000000000000000341c1000000000000000108af186a001d36)
theorem lynx4LLLLLHRun : lynx4LLLLLHTree.run (check lynx4Rule) lynx4LLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx4LLLLLLTree lynx4LLLLLHTree
theorem lynx4LLLLLRun : lynx4LLLLLTree.run (check lynx4Rule) lynx4LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLRun,lynx4LLLLLHRun⟩

def lynx4LLLLHBox : Block 7 := Tree.upper lynx4LLLLBox 2 0x186a
def lynx4LLLLHTree : Tree 7 :=
  (Bits.readTree 4 0x9858000000000000000000000000000ec700000000000898282b3f81dba84c2c0000002ca3c000000000000000000000000000000426002c2841ccec26160000000000000000000000000003d7c000000000023a500ac220a6dc001e201061cf30b000000009bf00000000000000000000000000000011d2809ba209b8c09858000000067900000000000000000000000000000009f3783e3803e38000788030d4281070030d4202240061a824c2c00000001d140000000000000000000000000000004c27854d5025b80261600000000ece00000000000000000000000000000024150170ae16fae001e20186a091d281114e0991e0003d00830e702770027742)
theorem lynx4LLLLHRun : lynx4LLLLHTree.run (check lynx4Rule) lynx4LLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLTree : Tree 7 :=
  .fork 2 0x186a lynx4LLLLLTree lynx4LLLLHTree
theorem lynx4LLLLRun : lynx4LLLLTree.run (check lynx4Rule) lynx4LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLRun,lynx4LLLLHRun⟩

def lynx4LLLHBox : Block 7 := Tree.upper lynx4LLLBox 4 0xc350

def lynx4LLLHLBox : Block 7 := Tree.lower lynx4LLLHBox 2 0x186a

def lynx4LLLHLLBox : Block 7 := Tree.lower lynx4LLLHLBox 1 0x2774

def lynx4LLLHLLLBox : Block 7 := Tree.lower lynx4LLLHLLBox 3 0xc350

def lynx4LLLHLLLLBox : Block 7 := Tree.lower lynx4LLLHLLLBox 2 0xc35

def lynx4LLLHLLLLLBox : Block 7 := Tree.lower lynx4LLLHLLLLBox 4 0x124f8
def lynx4LLLHLLLLLTree : Tree 7 :=
  (Bits.readTree 14 0x76b20000000000000000000087b520000000000186a011d28186a003aca09a17d0000000000186a011592186a0014180c31180000000000186a0101d014a20025540c31180000000000186a011d2810e19023640995f000000000000000000003fc870000000000186a011d28186a0063b5093820000000000000000000186230000000000030d4023a50290ec048601969000000000000000000006188c00000000000c350080e80c350005a4861fe0000000000000000000186230000000000030d40203a030d400167c1d53800000000000000000006188c00000000000c350080e80c350005be063ec0000000000000000000186230000000000030d40203a030d400284c100001c0013b880484067840408ec0049edb0c460000000000061a804074061a8002cf830c460000000000061a80408b861a800332830c460000000000061a80474a061a80059282000038002771006180cf08080bf80093db011d8072ac382de0009fdb6188c00000000000c35008e940c350006310004800624abe188c00000000000c35008e940c35000631000480041873c000070030d4408810009dd2099c00061a30ab800dbba50b7400f42450c300061a840cec0013ba2)
theorem lynx4LLLHLLLLLRun : lynx4LLLHLLLLLTree.run (check lynx4Rule) lynx4LLLHLLLLLBox = true :=
  by
    decide +kernel

def lynx4LLLHLLLLHBox : Block 7 := Tree.upper lynx4LLLHLLLLBox 4 0x124f8
def lynx4LLLHLLLLHTree : Tree 7 :=
  (.leaf 0xc31180000000000186a00e09c163780357a)
theorem lynx4LLLHLLLLHRun : lynx4LLLHLLLLHTree.run (check lynx4Rule) lynx4LLLHLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLLLLTree : Tree 7 :=
  .fork 4 0x124f8 lynx4LLLHLLLLLTree lynx4LLLHLLLLHTree
theorem lynx4LLLHLLLLRun : lynx4LLLHLLLLTree.run (check lynx4Rule) lynx4LLLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLLLLRun,lynx4LLLHLLLLHRun⟩

def lynx4LLLHLLLHBox : Block 7 := Tree.upper lynx4LLLHLLLBox 2 0xc35
def lynx4LLLHLLLHTree : Tree 7 :=
  (.leaf 0x785f00000000000000000000000000000000000186a0101d0186a0096b1)
theorem lynx4LLLHLLLHRun : lynx4LLLHLLLHTree.run (check lynx4Rule) lynx4LLLHLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx4LLLHLLLLTree lynx4LLLHLLLHTree
theorem lynx4LLLHLLLRun : lynx4LLLHLLLTree.run (check lynx4Rule) lynx4LLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLLLRun,lynx4LLLHLLLHRun⟩

def lynx4LLLHLLHBox : Block 7 := Tree.upper lynx4LLLHLLBox 3 0xc350
def lynx4LLLHLLHTree : Tree 7 :=
  (.leaf 0x844b40000000000186a0101d0186a001bff)
theorem lynx4LLLHLLHRun : lynx4LLLHLLHTree.run (check lynx4Rule) lynx4LLLHLLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLLTree : Tree 7 :=
  .fork 3 0xc350 lynx4LLLHLLLTree lynx4LLLHLLHTree
theorem lynx4LLLHLLRun : lynx4LLLHLLTree.run (check lynx4Rule) lynx4LLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLLRun,lynx4LLLHLLHRun⟩

def lynx4LLLHLHBox : Block 7 := Tree.upper lynx4LLLHLBox 1 0x2774
def lynx4LLLHLHTree : Tree 7 :=
  (.leaf 0x8fdc00000000000000000000000000000000000186a0101d0186a0075e6)
theorem lynx4LLLHLHRun : lynx4LLLHLHTree.run (check lynx4Rule) lynx4LLLHLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLTree : Tree 7 :=
  .fork 1 0x2774 lynx4LLLHLLTree lynx4LLLHLHTree
theorem lynx4LLLHLRun : lynx4LLLHLTree.run (check lynx4Rule) lynx4LLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLRun,lynx4LLLHLHRun⟩

def lynx4LLLHHBox : Block 7 := Tree.upper lynx4LLLHBox 2 0x186a
def lynx4LLLHHTree : Tree 7 :=
  (Bits.readTree 1 0x4daf800000000000000000000000000000000000c350080e80c35005ea787b0400000000000000000000000000000000000186a00f9ef186a00bb22000ef0027742)
theorem lynx4LLLHHRun : lynx4LLLHHTree.run (check lynx4Rule) lynx4LLLHHBox = true :=
  by
    decide +kernel
def lynx4LLLHTree : Tree 7 :=
  .fork 2 0x186a lynx4LLLHLTree lynx4LLLHHTree
theorem lynx4LLLHRun : lynx4LLLHTree.run (check lynx4Rule) lynx4LLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLRun,lynx4LLLHHRun⟩
def lynx4LLLTree : Tree 7 :=
  .fork 4 0xc350 lynx4LLLLTree lynx4LLLHTree
theorem lynx4LLLRun : lynx4LLLTree.run (check lynx4Rule) lynx4LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLRun,lynx4LLLHRun⟩

def lynx4LLHBox : Block 7 := Tree.upper lynx4LLBox 2 0x30d4
def lynx4LLHTree : Tree 7 :=
  (Bits.readTree 7 0x261600000011e060000000000000003d4400000030d3c1c13830d40285e2130b00000004bb10000000000000005863000000186a00b5a4186a016e5e000f100830e7c350056f68c35008554800288013ba14c2c00000075a1800000000000000195738000000000040740500705007026160000002aa0c0000000000000017c3900000000000203a02803828038001e201061cf30b00000029f1e0000000000000000000000000000001066c15a1c15a1c09858098580000003e55000000000000000278ca8000000000080e80bb800bb8004b0909858000000531c8000000000000002ffc60000000000080e809b2c09b2c04c2c04c2c000000257980000000000000012ebb40000000000474a0405d8405d8004140186a1661600000000000000000000000000182be000000000023a501cf321cf32001e200765c406a400927c6090601061ce0b400186a0930b00000000000000000000000000000000000000000101d0133cc12b94000f1002774208f700c3505)
theorem lynx4LLHRun : lynx4LLHTree.run (check lynx4Rule) lynx4LLHBox = true :=
  by
    decide +kernel
def lynx4LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx4LLLTree lynx4LLHTree
theorem lynx4LLRun : lynx4LLTree.run (check lynx4Rule) lynx4LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLRun,lynx4LLHRun⟩

def lynx4LHBox : Block 7 := Tree.upper lynx4LBox 2 0x61a8
def lynx4LHTree : Tree 7 :=
  (Bits.readTree 4 0x3f4c0000000000000000000000d8500000000000000004cce186a0186a009858000000060e8000000000000000ff59800000c34f03f7a0c3500b6a58007880493e1fe5f80000000000000000480a30d4030d401f0c8c3500c3500001d00493e1807a0013ba17f80800000000000000000000000004f09000000000004a098c3500c35004c2c00000089df40000000000000000000000000000002d69061a8061a80261600000006034000000000000000638f400000000001b33430d4030d40001e201061ce041c0124f870b3f00000000000000007ef4186a0186a00008d002774203e300c3505)
theorem lynx4LHRun : lynx4LHTree.run (check lynx4Rule) lynx4LHBox = true :=
  by
    decide +kernel
def lynx4LTree : Tree 7 :=
  .fork 2 0x61a8 lynx4LLTree lynx4LHTree
theorem lynx4LRun : lynx4LTree.run (check lynx4Rule) lynx4LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLRun,lynx4LHRun⟩

def lynx4HBox : Block 7 := Tree.upper lynx4Box 2 0xc350

def lynx4HLBox : Block 7 := Tree.lower lynx4HBox 2 0x124f8

def lynx4HLLBox : Block 7 := Tree.lower lynx4HLBox 4 0xc350

def lynx4HLLLBox : Block 7 := Tree.lower lynx4HLLBox 1 0x2774
def lynx4HLLLTree : Tree 7 :=
  (.leaf 0xb1c00000000000000000000634ab00000000000000002d74186a0186a0)
theorem lynx4HLLLRun : lynx4HLLLTree.run (check lynx4Rule) lynx4HLLLBox = true :=
  by
    decide +kernel

def lynx4HLLHBox : Block 7 := Tree.upper lynx4HLLBox 1 0x2774
def lynx4HLLHTree : Tree 7 :=
  (Bits.readTree 12 0x98580000002e488000000000000001ec2b8000000000029040c3500c35004c2c000000000000000000000000001c32800000000000e4c061a8061a802f85c00000000000000000000000000000000000000001022461a8061a80261600fe7000000000000000000000c64d000000000000000006f1c30d4030d401c9e8000000000000000000019a6940000000000000000cc5861a8061a80003bc01142ca08e8000000000000000000015dfa40000000000000001292c61a8061a80003c0043238f0a1000000000000000000006ec46000000000000000034bc186a0186a0000ee003b2e29858000000116f00000000002785900000000000000001a5e0c3500c35004c2c000000000000000000001438f4000000000000000116f461a8061a802d748182b00000000000000000000176f400000000000000000ee4861a8061a8035f1019cdc0000000000000000000177fb8000000000000000108bc61a8061a80004100124f97325c15fc8000000000000000000016ec2c00000000000000013ab461a8061a800041004630ce5c309858000000000000000000002ed5b800000000000000029040c3500c35004bd84157d80000000000000000000150900000000000000000128e061a8061a800041400830dc08d000c3514171001061de2c7000000000000000000003a49c80000000000000001c338c3500c35000077801d97103fe0041873d8898531a00000000000000000000235ec00000000000000002bbc0c3500c35000082008647185248030d42876580186a207f38030d424a790688800000000000000000000213b7000000000000000053af186a0186a00f6d206a5300000000000000000000239ea00000000000000007ef4186a0186a0001040061a85023300f4243136300c3504)
theorem lynx4HLLHRun : lynx4HLLHTree.run (check lynx4Rule) lynx4HLLHBox = true :=
  by
    decide +kernel
def lynx4HLLTree : Tree 7 :=
  .fork 1 0x2774 lynx4HLLLTree lynx4HLLHTree
theorem lynx4HLLRun : lynx4HLLTree.run (check lynx4Rule) lynx4HLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HLLLRun,lynx4HLLHRun⟩

def lynx4HLHBox : Block 7 := Tree.upper lynx4HLBox 4 0xc350
def lynx4HLHTree : Tree 7 :=
  (Bits.readTree 2 0xc884000000000000000000008676000000000000000003df230d4030d40155bc000000000000000000009a6400000000000000000ca0c61a8061a80003bc03d090e9e90000000000000000000045cb0800000000000000003f88c3500c35006c01e000000000000000017cb186a0186a00008f00f424301aa0027742)
theorem lynx4HLHRun : lynx4HLHTree.run (check lynx4Rule) lynx4HLHBox = true :=
  by
    decide +kernel
def lynx4HLTree : Tree 7 :=
  .fork 4 0xc350 lynx4HLLTree lynx4HLHTree
theorem lynx4HLRun : lynx4HLTree.run (check lynx4Rule) lynx4HLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HLLRun,lynx4HLHRun⟩

def lynx4HHBox : Block 7 := Tree.upper lynx4HBox 2 0x124f8

def lynx4HHLBox : Block 7 := Tree.lower lynx4HHBox 4 0xc350

def lynx4HHLLBox : Block 7 := Tree.lower lynx4HHLBox 3 0xc350

def lynx4HHLLLBox : Block 7 := Tree.lower lynx4HHLLBox 3 0x61a8

def lynx4HHLLLLBox : Block 7 := Tree.lower lynx4HHLLLBox 1 0x2774
def lynx4HHLLLLTree : Tree 7 :=
  (.leaf 0x2d06000000000000000000009caa500000000000000001049186a0186a0)
theorem lynx4HHLLLLRun : lynx4HHLLLLTree.run (check lynx4Rule) lynx4HHLLLLBox = true :=
  by
    decide +kernel

def lynx4HHLLLHBox : Block 7 := Tree.upper lynx4HHLLLBox 1 0x2774

def lynx4HHLLLHLBox : Block 7 := Tree.lower lynx4HHLLLHBox 2 0x155cc
def lynx4HHLLLHLTree : Tree 7 :=
  (Bits.readTree 13 0x2bad0000000000000000000000000000000000000000008af861a8061a802616000000059a80000000000c3c54000000000000000030ec30d4030d40130b0074be000000000000000000006b34a0000000000000000268d186a0186a00b98200000000000000000000d66540000000000000000472e30d4030d40001de008a16527380000000000000000000000000000000000000000068ee30d4030d40130b007b1800000000000000000000702e8000000000000000029c9186a0186a00e54600000000000000000000e740a000000000000000050e630d4030d40001de008a16530b0130b0000000000000000000006e65b000000000000000034bc186a0186a0098580525f800000000000000000003a8740254b800000000001a5e0c3500c35004c2c0377b800000000000000000001eba3c2624800000000000d2f061a8061a80261600f92600000000000000000000bcc520000000000000000736830d4030d40130b006b620000000000000000000072c780000000000000000309a186a0186a00985803702800000000000000000003796080000000000000001c150c3500c350000828098969cc2c01def800000000000000000001ad4980000000000000000d2f061a8061a80261600f4cc00000000000000000000dc96a0000000000000000813c30d4030d400020a02625a6046c0061a8a0930033c2020b920024f6c0df40027f6c105600830efb22400000000000000000001c96640000000000000000d2f061a8061a80003bc01142c829dc04f588c330c0061a90377c0186a16795000000000000000000003bcc280000000000000000dac0c3500c350043dc000000000000000000007625900000000000000002949186a0186a0000ef0061a85020a003b2e2126100830e7137e0030d44)
theorem lynx4HHLLLHLRun : lynx4HHLLLHLTree.run (check lynx4Rule) lynx4HHLLLHLBox = true :=
  by
    decide +kernel

def lynx4HHLLLHHBox : Block 7 := Tree.upper lynx4HHLLLHBox 2 0x155cc
def lynx4HHLLLHHTree : Tree 7 :=
  (.leaf 0x49e60925c0000000000000000000072a9200000000000000000ece186a0186a0)
theorem lynx4HHLLLHHRun : lynx4HHLLLHHTree.run (check lynx4Rule) lynx4HHLLLHHBox = true :=
  by
    decide +kernel
def lynx4HHLLLHTree : Tree 7 :=
  .fork 2 0x155cc lynx4HHLLLHLTree lynx4HHLLLHHTree
theorem lynx4HHLLLHRun : lynx4HHLLLHTree.run (check lynx4Rule) lynx4HHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLLHLRun,lynx4HHLLLHHRun⟩
def lynx4HHLLLTree : Tree 7 :=
  .fork 1 0x2774 lynx4HHLLLLTree lynx4HHLLLHTree
theorem lynx4HHLLLRun : lynx4HHLLLTree.run (check lynx4Rule) lynx4HHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLLLRun,lynx4HHLLLHRun⟩

def lynx4HHLLHBox : Block 7 := Tree.upper lynx4HHLLBox 3 0x61a8
def lynx4HHLLHTree : Tree 7 :=
  (.leaf 0xc7db000000000000000000000000000000000000000000000186a0186a0)
theorem lynx4HHLLHRun : lynx4HHLLHTree.run (check lynx4Rule) lynx4HHLLHBox = true :=
  by
    decide +kernel
def lynx4HHLLTree : Tree 7 :=
  .fork 3 0x61a8 lynx4HHLLLTree lynx4HHLLHTree
theorem lynx4HHLLRun : lynx4HHLLTree.run (check lynx4Rule) lynx4HHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLLRun,lynx4HHLLHRun⟩

def lynx4HHLHBox : Block 7 := Tree.upper lynx4HHLBox 3 0xc350
def lynx4HHLHTree : Tree 7 :=
  (.leaf 0x3986000000000000000000000000000000000000000000000186a0186a0)
theorem lynx4HHLHRun : lynx4HHLHTree.run (check lynx4Rule) lynx4HHLHBox = true :=
  by
    decide +kernel
def lynx4HHLTree : Tree 7 :=
  .fork 3 0xc350 lynx4HHLLTree lynx4HHLHTree
theorem lynx4HHLRun : lynx4HHLTree.run (check lynx4Rule) lynx4HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLRun,lynx4HHLHRun⟩

def lynx4HHHBox : Block 7 := Tree.upper lynx4HHBox 4 0xc350
def lynx4HHHTree : Tree 7 :=
  (.leaf 0x7603000000000000000000005b67d00000000000000000088186a0186a0)
theorem lynx4HHHRun : lynx4HHHTree.run (check lynx4Rule) lynx4HHHBox = true :=
  by
    decide +kernel
def lynx4HHTree : Tree 7 :=
  .fork 4 0xc350 lynx4HHLTree lynx4HHHTree
theorem lynx4HHRun : lynx4HHTree.run (check lynx4Rule) lynx4HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLRun,lynx4HHHRun⟩
def lynx4HTree : Tree 7 :=
  .fork 2 0x124f8 lynx4HLTree lynx4HHTree
theorem lynx4HRun : lynx4HTree.run (check lynx4Rule) lynx4HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HLRun,lynx4HHRun⟩
def lynx4Tree : Tree 7 :=
  .fork 2 0xc350 lynx4LTree lynx4HTree
theorem lynx4Run : lynx4Tree.run (check lynx4Rule) lynx4Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LRun,lynx4HRun⟩

end
end Wren.Lynx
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

namespace Ivy
open Arcs Soft Infer Track Forest
variable {a Q T z m H γ ν β c k E e P J N r F L : ℝ}

lemma system (h : Survey G X Y w l t δ c k (1+e) T) :
    System G (part Y t) (main w t) l δ 1 := by
  have p := h.pos.mono h.sub
  have u := main_pos p t
  have s := (part_sub Y t).trans h.sub
  refine ⟨u,fun _ hi => h.len _ (s hi),?_,?_⟩
  · intro I i n
    rw [card_le_one]
    intro x hx y hy
    by_contra ne
    exact n _ hx _ hy ne (h.cl _ (i hx) _ (i hy))
  intro v nv
  apply (h.pal.subset s v nv).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h.hi)) le_rfl
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) (u _ hi)
    (main_le h.cut p.nn (part_sub _ _ hi))

lemma bill (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) :
    δ+z-k ≤ E ∧ z-k ≤ δ*(2+1.04*δ+E)*E := by
  have h := p.survey
  have s := system h
  have lo := ir.lower h.sub h.cl (part_sub Y t) p.wc.nn fun _ hi =>
    main_le h.cut p.pos.nn (part_sub _ _ hi)
  have hi := Sharp.last s (gap.mono ((part_sub Y t).trans h.sub)) v.pd.le
    (by linarith only [v.ud]) p.len
  rw [h.mass] at hi lo
  rw [p.len] at lo
  constructor <;> linarith only [lo,hi,p.edge]

lemma small (v : Board δ H m T z Q 3) : z ≤ 0.173 := by
  by_contra! b
  have t : T ≤ 0.332 := by linarith only [v.top,v.base,b]
  have u := v.inc
  norm_num at u
  have l := v.slope (c:=0.111) (by linarith only [t,v.floor])
  linarith only [l,v.ud,b,mul_le_mul_of_nonneg_left
    (show m-1+(2+0.111)*T ≤ 2.819 by linarith only [u,t]) v.pd.le]


def factor (b : ℕ) (δ z T : ℝ) :=
  2+1.04*δ+T+(if b=3 then 3.6 else 6.85)*z
def base (b : ℕ) (z T : ℝ) :=
  if b=3 then 0.305+0.71*T else if b=4 then 0.36+1.72*z else 0.36+0.16*z
def limit (b : ℕ) : ℝ := if b=3 then 1.1 else 1.12

lemma positive (v : Board δ H m T z Q b) :
    2+1.04*δ+T+2*z ≤ factor b δ z T ∧ 0 < factor b δ z T ∧
    0.94*(2+2*z+T) ≤ (1-δ)*factor b δ z T ∧ 0 < base b z T := by
  have q : 2+1.04*δ+T+2*z ≤ factor b δ z T := by
    unfold factor
    split <;> linarith only [v.pz]
  have n : 0 < factor b δ z T := by linarith only [q,v.nt,v.pd,v.pz]
  refine ⟨q,n,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right v.ud n.le,n,q,v.pd]
  unfold base
  split
  · linarith only [v.nt]
  split <;> linarith only [v.pz]

structure Input (a z r δ T N : ℝ) : Prop where
  na : 0 ≤ a
  nr : 0 ≤ r
  ur : 0.24999*a+r ≤ 1
  maxCost : z*r ≤ δ*N*T
  minCost : δ*N*(δ+(1-a)*z) ≤ z*r
  line : N*(1-a) ≤ r*(1.04*δ+2+T)
  tilted : δ*N*N*(1-a) ≤ r*(δ*N*(1.04*δ+2)+z)

def Valid := ∀ {b : ℕ} {δ H m T z Q a r : ℝ}, Board δ H m T z Q b →
  Input a z r δ T (factor b δ z T) → a ≤ limit b →
  ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T)

lemma normalize (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z (δ*N) ν β c k e T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (pn : 0 < N) (ak : a*z=k) (zr : z*r=δ*N*E) :
    Input a z r δ T N := by
  have na := nonneg_of_mul_nonneg_left (ak.trans_ge p.nk) v.pz
  have nr := nonneg_of_mul_nonneg_right (zr.trans_ge (mul_nonneg p.nγ p.nE)) v.pz
  have ur : 0.24999*a+r ≤ 1 := by
    apply le_of_mul_le_mul_right _ v.pz
    linarith only [ak,zr,p.budget,p.nP,mul_nonneg p.nν p.nJ]
  obtain ⟨lo,hi⟩ := bill v p gap ir
  have sharp : N*(1-a) ≤ r*(1.04*δ+2+E) := by
    apply le_of_mul_le_mul_left _ v.pz
    linarith only [mul_le_mul_of_nonneg_left hi pn.le,congrArg (N*·) ak,
      congrArg (· * (1.04*δ+2+E)) zr]
  refine ⟨na,nr,ur,?_,?_,?_,?_⟩
  · rw [zr]
    exact mul_le_mul_of_nonneg_left p.et p.nγ
  · rw [zr]
    exact mul_le_mul_of_nonneg_left (by linarith only [ak,lo]) p.nγ
  · exact sharp.trans (mul_le_mul_of_nonneg_left (by linarith only [p.et]) nr)
  have cost : δ*N*E ≤ z := by linarith only [zr,mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith only [ur,na]) v.pz.le]
  linarith only [mul_le_mul_of_nonneg_left sharp p.nγ,
    mul_le_mul_of_nonneg_left cost nr]


lemma limit_le (b : ℕ) : limit b ≤ 1.12 := by unfold limit; split <;> norm_num

lemma capacity (v : Board δ H m T z Q b) (ak : a ≤ limit b)
    (eq : c+a*z=1+z) (fv : F ≤ δ^2/2) :
    0 < c ∧ a*z ≤ c ∧ 1-δ+F ≤ c := by
  have u := mul_le_mul_of_nonneg_right (ak.trans (limit_le b)) v.pz.le
  have f : F ≤ 0.002 := by
    linarith only [fv,mul_self_le_mul_self v.pd.le v.ud]
  refine ⟨?_,?_,?_⟩ <;> linarith only [eq,u,v.uz,f,v.ld]

theorem low (cert : Valid) (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z (δ*factor b δ z T) ν β c k e T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (fv : variance Y w t ≤ δ^2/2) (ak : a*z=k) (sm : a ≤ limit b) :
    z ≤ D.total+D.margin Y w (price G X Y w l z (δ*factor b δ z T) ν β t)+δ*z*base b z T := by
  let N := factor b δ z T
  have h := positive v
  have pk : 0 < k := by
    obtain ⟨_,hi⟩ := bill v p gap ir
    have c₀ : δ*(2+1.04*δ+E)*E ≤ δ*N*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold N; linarith only [p.et,h.1,v.pz]) v.pd.le) p.nE
    unfold N at c₀
    linarith only [hi,c₀,p.budget,p.nP,mul_nonneg p.nν p.nJ]
  let r := δ*N*E/z
  have zr : z*r=δ*N*E := mul_div_cancel₀ _ v.pz.ne'
  have y := normalize v p gap ir h.2.1 ak zr
  obtain ⟨s,m,tab⟩ := cert v y sm
  obtain ⟨pc,kc,top⟩ := capacity v sm (by rw [ak];exact p.edge) fv
  rw [ak] at kc
  exact Shell.apply_claim p pk (tab.claim v.pd (by linarith only [v.ud]) h.2.1 h.2.2.1
    v.pz.le v.nt pc pk kc top (add_nonneg p.nP (mul_nonneg p.nν p.nJ)) p.nE
    ak (by linarith only [p.edge,ak]) zr)

end Ivy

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

namespace Oriole
open Bits (Tree Block Inside)
open Forest Ivy Wren.Lynx
variable {a z r m H Q T N L L₀ : ℝ}

def switch (b : ℕ) : ℝ := if b=3 then 0 else 1

def start (b : ℕ) (z T : ℝ) : ℝ := if b=3 then 0.305+0.71*T else 0.36+0.16*z

lemma charges (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T)) :
    Dues a z r δ T (factor b δ z T) (switch b) (start b z T) (base b z T) := by
  refine ⟨by linarith only [h.ur],sub_nonneg.mpr h.maxCost,sub_nonneg.mpr h.minCost,
    sub_nonneg.mpr h.line,sub_nonneg.mpr h.tilted,?_,?_,?_⟩
  · have s : 3+switch b ≤ (b:ℝ) := by
      have t := v.three
      unfold switch
      split
      · norm_cast
      norm_cast
      omega
    linarith only [mul_le_mul_of_nonneg_right s v.pz.le,v.top,v.az]
  · by_cases y : b=3
    · subst b
      have h := v.roof
      norm_num [switch] at h ⊢
      linarith only [h,v.base]
    simp [switch,y]
  intro i j ni nj ij
  by_cases y : b=3
  · simp [switch,base,start,y]
  let R := (1-δ)*factor b δ z T*δ
  have pr : 0 ≤ R := mul_nonneg (mul_nonneg
    (by linarith only [v.ud]) (Ivy.positive v).2.1.le) v.pd.le
  have normal : 0 ≤ (base b z T-start b z T)+i*(1.026-5*z-1.53*T)+j*(1.026-5*z-2.53*δ) := by
    obtain y₀|y₀ := eq_or_ne b 4
    · subst b
      have a := v.az
      norm_num [base,start] at a ⊢
      linarith only [mul_le_mul_of_nonneg_left (show 4*z+1.53*T ≤ 1.026 by linarith only [a,v.top]) ni,
        mul_le_mul_of_nonneg_left (show 4*z+2.53*δ ≤ 1.026 by linarith only [a,v.start]) nj,
        mul_le_mul_of_nonneg_right ij v.pz.le]
    have up : 5*z ≤ Q :=
      (mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ b by exact_mod_cast
        (show 5 ≤ b by have := v.three;omega)) v.pz.le).trans v.az
    simp only [base,start,ite_eq_right y,ite_eq_right y₀,sub_self,zero_add]
    exact add_nonneg (mul_nonneg ni (by linarith only [up,v.top]))
      (mul_nonneg nj (by linarith only [up,v.start]))
  simp only [switch,ite_eq_right y,one_mul]
  unfold R at pr
  linarith only [mul_nonneg pr normal]

lemma supply (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T))
    (u : a ≤ limit b) (p : Rule) (B : Block 7) (tree : Tree 7)
    (ok : tree.run (check p) B = true)
    (hs : p.S0 ≤ 94000) (hg : p.factor z δ T = factor b δ z T)
    (hr : real p.Reg = switch b) (hb : p.base z T = start b z T)
    (cover : ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,r,w,δ,T]) :
    ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  rw [← hg]
  refine ⟨_,_,use_tree p B tree ok hs h.nr cover ?_ (mul_nonneg h.na v.pz.le) ?_⟩
  · rw [hg,hr,hb]
    exact charges v h
  linarith only [mul_le_mul_of_nonneg_right (u.trans (limit_le _)) v.pz.le,v.uz,v.pz]


def layer0Rule : Rule := ⟨87800,10500,35000,360000,30500,71000,0,0⟩
def layer0Box : Block 7 := ![(0,98000),(0,17300),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer1Rule : Rule := ⟨87000,2800,114500,360000,30500,71000,0,0⟩
def layer1Box : Block 7 := ![(98000,104000),(0,17300),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer2Rule : Rule := ⟨90500,13900,95000,360000,30500,71000,0,0⟩
def layer2Box : Block 7 := ![(104000,110000),(0,17300),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer3Rule : Rule := ⟨91000,15700,0,685000,36000,0,16000,100000⟩
def layer3Box : Block 7 := ![(0,100000),(0,20200),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer4Rule : Rule := ⟨83100,12000,0,685000,36000,0,16000,100000⟩
def layer4Box : Block 7 := ![(100000,112000),(0,20200),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]

def Check (p : Rule) (B : Block 7) := ∃ t : Tree 7, t.run (check p) B = true

lemma land0 (ok : Check layer0Rule layer0Box)
    (v : Board δ H m T z Q 3) (h : Input a z r δ T (factor 3 δ z T))
    (la : 0 ≤ a) (ua : a ≤ 0.98) :
    ∃ s m, Wren.Table a z r δ T s m (factor 3 δ z T) (base 3 z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit];linarith only [ua]) layer0Rule layer0Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer0Rule,Rule.factor,factor,real]
  · norm_num [layer0Rule,switch,real]
  · norm_num [layer0Rule,Rule.base,start,real]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer0Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,Ivy.small v]

lemma land1 (ok : Check layer1Rule layer1Box)
    (v : Board δ H m T z Q 3) (h : Input a z r δ T (factor 3 δ z T))
    (la : 0.98 ≤ a) (ua : a ≤ 1.04) :
    ∃ s m, Wren.Table a z r δ T s m (factor 3 δ z T) (base 3 z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit];linarith only [ua]) layer1Rule layer1Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer1Rule,Rule.factor,factor,real]
  · norm_num [layer1Rule,switch,real]
  · norm_num [layer1Rule,Rule.base,start,real]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer1Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,Ivy.small v]

lemma land2 (ok : Check layer2Rule layer2Box)
    (v : Board δ H m T z Q 3) (h : Input a z r δ T (factor 3 δ z T))
    (la : 1.04 ≤ a) (ua : a ≤ 1.1) :
    ∃ s m, Wren.Table a z r δ T s m (factor 3 δ z T) (base 3 z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit];linarith only [ua]) layer2Rule layer2Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer2Rule,Rule.factor,factor,real]
  · norm_num [layer2Rule,switch,real]
  · norm_num [layer2Rule,Rule.base,start,real]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer2Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,Ivy.small v]

lemma land3 (ok : Check layer3Rule layer3Box)
    (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T))
    (hb : b ≠ 3) (la : 0 ≤ a) (ua : a ≤ 1) :
    ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit,hb];linarith only [ua]) layer3Rule layer3Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer3Rule,Rule.factor,factor,real,hb]
  · norm_num [layer3Rule,switch,real,hb]
  · norm_num [layer3Rule,Rule.base,start,real,hb]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer3Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,v.uz]

lemma land4 (ok : Check layer4Rule layer4Box)
    (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T))
    (hb : b ≠ 3) (la : 1 ≤ a) (ua : a ≤ 1.12) :
    ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit,hb];linarith only [ua]) layer4Rule layer4Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer4Rule,Rule.factor,factor,real,hb]
  · norm_num [layer4Rule,switch,real,hb]
  · norm_num [layer4Rule,Rule.base,start,real,hb]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer4Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,v.uz]

theorem verified (t0 : Check layer0Rule layer0Box)
    (t1 : Check layer1Rule layer1Box)
    (t2 : Check layer2Rule layer2Box)
    (t3 : Check layer3Rule layer3Box)
    (t4 : Check layer4Rule layer4Box) :
    Ivy.Valid := by
  intro b δ H m T z Q a r v h u
  by_cases g : b=3
  · subst b
    norm_num [limit] at u
    rcases le_total a 0.98 with i|i
    · exact land0 t0 v h h.na i
    rcases le_total a 1.04 with j|j
    · exact land1 t1 v h i j
    exact land2 t2 v h j (by linarith only [u])
  rcases le_total a 1 with i|i
  · exact land3 t3 v h g h.na i
  exact land4 t4 v h g i (u.trans (limit_le b))

end Oriole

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

open Wren.Lynx
theorem Oriole.low : Ivy.Valid :=
  Oriole.verified
    ⟨lynx0Tree,lynx0Run⟩
    ⟨lynx1Tree,lynx1Run⟩
    ⟨lynx2Tree,lynx2Run⟩
    ⟨lynx3Tree,lynx3Run⟩
    ⟨lynx4Tree,lynx4Run⟩

end
end Packet617

/- A short interval certificate independent of the ambient rank. -/

namespace Packet617
namespace Wren.Piper
open Bits (Inside Proves Block Tree QR Grid IntWord)
open Lynx (real nn)
noncomputable section

def chip (Gz q0 S0 l0 Pval o0 : ℕ) (B : Block 7) : Bool :=
  let b := 273
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 3
  let a4 := a3.minus a1
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a1
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 3
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 3
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := IntWord.aff b 144 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a15.times (IntWord.const 4000)
  let a22 := a21.bump b 144
  let a23 := a20.bump b 3
  let a24 := a23.bump b 1
  let a25 := a22.plus a24
  let a26 := a4.times a25
  let a27 := IntWord.aff b 48 (B 2).1 (B 2).2
  let a28 := IntWord.const q0
  let a29 := a28.times a17
  let a30 := IntWord.aff b 576 (B 0).1 (B 0).2
  let a31 := a30.times a19
  let a32 := a29.times a31
  let a33 := a2.bump b 48
  let a34 := a33.minus a27
  let a35 := a32.times a34
  let a36 := a27.times (IntWord.const 1000000000000000)
  let a37 := a36.bump b 576
  let a38 := a37.bump b 144
  let a39 := a38.plus a35
  let a40 := a2.bump b 576
  let a41 := a30.minus a40
  let a42 := IntWord.const S0
  let a43 := a42.times a17
  let a44 := a40.minus a30
  let a45 := a44.times a19
  let a46 := a0.times (IntWord.const 10000000000)
  let a47 := a46.bump b 576
  let a48 := a47.bump b 144
  let a49 := a48.plus a45
  let a50 := a43.times a49
  let a51 := a0.times (IntWord.const 1000000000000000)
  let a52 := a51.bump b 576
  let a53 := a52.bump b 144
  let a54 := a53.minus a50
  let a55 := a41.times a54
  let a56 := IntWord.const 3
  let a57 := a1.times a56
  let a58 := a55.bump b 3
  let a59 := a57.times (IntWord.const 100000000000000)
  let a60 := a59.bump b 576
  let a61 := a60.bump b 576
  let a62 := a61.bump b 144
  let a63 := a58.plus a62
  let a64 := IntWord.const 2499
  let a65 := a64.times a30
  let a66 := a0.times (IntWord.const 1000000000)
  let a67 := a66.bump b 576
  let a68 := a67.minus a65
  let a69 := IntWord.aff b 24 (B 3).1 (B 3).2
  let a70 := a68.times a69
  let a71 := a63.bump b 24
  let a72 := a70.times (IntWord.const 1000000)
  let a73 := a72.bump b 576
  let a74 := a73.bump b 144
  let a75 := a74.bump b 3
  let a76 := a71.plus a75
  let a77 := IntWord.const l0
  let a78 := a77.times a17
  let a79 := a43.times a78
  let a80 := a5.times a49
  let a81 := a78.times (IntWord.const 100000)
  let a82 := a81.bump b 576
  let a83 := a82.bump b 144
  let a84 := a80.minus a83
  let a85 := a79.times a84
  let a86 := IntWord.const Pval
  let a87 := a86.times a17
  let a88 := a2.minus a87
  let a89 := IntWord.const 75001
  let a90 := IntWord.const 1
  let a91 := IntWord.aff b 12 (B 4).1 (B 4).2
  let a92 := a90.times a91
  let a93 := a89.times (IntWord.const 2)
  let a94 := a93.bump b 12
  let a95 := a94.minus a92
  let a96 := IntWord.const o0
  let a97 := a96.times a17
  let a98 := IntWord.const 24999
  let a99 := a98.times (IntWord.const 2)
  let a100 := a99.bump b 12
  let a101 := a100.minus a92
  let a102 := a97.times a101
  let a103 := a95.times (IntWord.const 100000)
  let a104 := a103.plus a102
  let a105 := a88.times a104
  let a106 := a85.bump b 12
  let a107 := a105.times (IntWord.const 50000)
  let a108 := a107.bump b 576
  let a109 := a108.bump b 144
  let a110 := a106.minus a109
  let a111 := a30.times a110
  let a112 := a76.times (IntWord.const 100000)
  let a113 := a112.bump b 12
  let a114 := a111.bump b 24
  let a115 := a114.bump b 3
  let a116 := a113.plus a115
  let a117 := a39.times a116
  let a118 := a30.times a87
  let a119 := a118.times a35
  let a120 := a2.bump b 12
  let a121 := a120.minus a91
  let a122 := a119.times a121
  let a123 := a122.times (IntWord.const 10000000000)
  let a124 := a123.bump b 576
  let a125 := a124.bump b 144
  let a126 := a125.bump b 24
  let a127 := a126.bump b 3
  let a128 := a117.minus a127
  let a129 := a87.times a31
  let a130 := a129.times a70
  let a131 := a130.times (IntWord.const 10000000000000000)
  let a132 := a131.bump b 576
  let a133 := a132.bump b 144
  let a134 := a133.bump b 48
  let a135 := a134.bump b 12
  let a136 := a135.bump b 3
  let a137 := a128.minus a136
  let a138 := a26.times a137
  let a139 := a80.bump b 1
  let a140 := a11.times (IntWord.const 100000)
  let a141 := a140.bump b 576
  let a142 := a141.bump b 144
  let a143 := a139.plus a142
  let a144 := a5.times a31
  let a145 := a144.times a78
  let a146 := a143.times (IntWord.const 100000)
  let a147 := a145.bump b 1
  let a148 := a146.plus a147
  let a149 := a70.times a148
  let a150 := a30.times a78
  let a151 := a5.times a27
  let a152 := a31.bump b 1
  let a153 := a152.plus a142
  let a154 := a1.times a153
  let a155 := a154.times a78
  let a156 := a151.times (IntWord.const 1000000000000000)
  let a157 := a156.bump b 576
  let a158 := a157.bump b 144
  let a159 := a158.bump b 3
  let a160 := a159.bump b 1
  let a161 := a155.bump b 48
  let a162 := a160.plus a161
  let a163 := a25.times a162
  let a164 := a153.times a78
  let a165 := a80.times (IntWord.const 100000)
  let a166 := a165.bump b 1
  let a167 := a166.plus a164
  let a168 := a167.times a91
  let a169 := a163.bump b 12
  let a170 := a168.times (IntWord.const 10000000000)
  let a171 := a170.bump b 144
  let a172 := a171.bump b 48
  let a173 := a172.bump b 3
  let a174 := a173.bump b 3
  let a175 := a174.bump b 1
  let a176 := a169.plus a175
  let a177 := a150.times a176
  let a178 := a149.times (IntWord.const 100000000000)
  let a179 := a178.bump b 144
  let a180 := a179.bump b 48
  let a181 := a180.bump b 12
  let a182 := a181.bump b 3
  let a183 := a182.bump b 3
  let a184 := a183.bump b 1
  let a185 := a177.bump b 24
  let a186 := a184.plus a185
  let a187 := a43.times a186
  let a188 := a39.times a187
  let a189 := a138.times (IntWord.const 100000)
  let a190 := a189.bump b 48
  let a191 := a190.bump b 1
  let a192 := a188.bump b 3
  let a193 := a191.minus a192
  IntWord.pass b 2304 a193

lemma chip_ok (Gz q0 S0 l0 Pval o0 : ℕ) : Proves 7 100000 (chip Gz q0 S0 l0 Pval o0) (fun u => 0 ≤ (1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*((u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*((u 0-1)*(1-↑(S0)*0.00001*(1+(1-u 0)*u 1))+u 5*0.3+(1-0.2499*u 0)*u 3+u 0*(↑(S0)*0.00001*(↑(l0)*0.00001)*(2*(1+(1-u 0)*u 1)-↑(l0)*0.00001)-(1-↑(Pval)*0.00001)*(0.75001-0.5*u 4+↑(o0)*0.00001*(0.24999-0.5*u 4))))-u 0*(↑(Pval)*0.00001)*(↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(1-u 4)-↑(Pval)*0.00001*(u 0*u 1)*((1-0.2499*u 0)*u 3))-(u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(↑(S0)*0.00001*((1-0.2499*u 0)*u 3*(2*(1+(1-u 0)*u 1)+u 6+2*(u 0*u 1)*(↑(l0)*0.00001))+u 0*(↑(l0)*0.00001)*((2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2*u 2+u 5*(u 0*u 1+u 6)*(↑(l0)*0.00001))+(2*(1+(1-u 0)*u 1)+(u 0*u 1+u 6)*(↑(l0)*0.00001))*u 4)))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![576,144,48,24,12,3,1]
  let b := 273
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 5
  have p2 := p0.scale 100000
  have p3 := p2.lift 5
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p1
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p15.scale 4000
  have p22 := p21.lift 1
  have p23 := p20.lift 5
  have p24 := p23.lift 6
  have p25 := p22.add p24 (by decide +kernel)
  have p26 := p4.mul p25
  have p27 := hr 2
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) q0 1 (↑q0) (by simp)
  have p29 := p28.mul p17
  have p30 := hr 0
  have p31 := p30.mul p19
  have p32 := p29.mul p31
  have p33 := p2.lift 2
  have p34 := p33.sub p27 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := p27.scale 1000000000000000
  have p37 := p36.lift 0
  have p38 := p37.lift 1
  have p39 := p38.add p35 (by decide +kernel)
  have p40 := p2.lift 0
  have p41 := p30.sub p40 (by decide +kernel)
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) S0 1 (↑S0) (by simp)
  have p43 := p42.mul p17
  have p44 := p40.sub p30 (by decide +kernel)
  have p45 := p44.mul p19
  have p46 := p0.scale 10000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p48.add p45 (by decide +kernel)
  have p50 := p43.mul p49
  have p51 := p0.scale 1000000000000000
  have p52 := p51.lift 0
  have p53 := p52.lift 1
  have p54 := p53.sub p50 (by decide +kernel)
  have p55 := p41.mul p54
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) 3 10 0.3 (by norm_num)
  have p57 := p1.mul p56
  have p58 := p55.lift 5
  have p59 := p57.scale 100000000000000
  have p60 := p59.lift 0
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p58.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 2499 10000 0.2499 (by norm_num)
  have p65 := p64.mul p30
  have p66 := p0.scale 1000000000
  have p67 := p66.lift 0
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := hr 3
  have p70 := p68.mul p69
  have p71 := p63.lift 3
  have p72 := p70.scale 1000000
  have p73 := p72.lift 0
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p71.add p75 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p78 := p77.mul p17
  have p79 := p43.mul p78
  have p80 := p5.mul p49
  have p81 := p78.scale 100000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p80.sub p83 (by decide +kernel)
  have p85 := p79.mul p84
  have p86 := QR.atom (x:=t) (s:=s) (b:=b) Pval 1 (↑Pval) (by simp)
  have p87 := p86.mul p17
  have p88 := p2.sub p87 (by decide +kernel)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p90 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p91 := hr 4
  have p92 := p90.mul p91
  have p93 := p89.scale 2
  have p94 := p93.lift 4
  have p95 := p94.sub p92 (by decide +kernel)
  have p96 := QR.atom (x:=t) (s:=s) (b:=b) o0 1 (↑o0) (by simp)
  have p97 := p96.mul p17
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p99 := p98.scale 2
  have p100 := p99.lift 4
  have p101 := p100.sub p92 (by decide +kernel)
  have p102 := p97.mul p101
  have p103 := p95.scale 100000
  have p104 := p103.add p102 (by decide +kernel)
  have p105 := p88.mul p104
  have p106 := p85.lift 4
  have p107 := p105.scale 50000
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p106.sub p109 (by decide +kernel)
  have p111 := p30.mul p110
  have p112 := p76.scale 100000
  have p113 := p112.lift 4
  have p114 := p111.lift 3
  have p115 := p114.lift 5
  have p116 := p113.add p115 (by decide +kernel)
  have p117 := p39.mul p116
  have p118 := p30.mul p87
  have p119 := p118.mul p35
  have p120 := p2.lift 4
  have p121 := p120.sub p91 (by decide +kernel)
  have p122 := p119.mul p121
  have p123 := p122.scale 10000000000
  have p124 := p123.lift 0
  have p125 := p124.lift 1
  have p126 := p125.lift 3
  have p127 := p126.lift 5
  have p128 := p117.sub p127 (by decide +kernel)
  have p129 := p87.mul p31
  have p130 := p129.mul p70
  have p131 := p130.scale 10000000000000000
  have p132 := p131.lift 0
  have p133 := p132.lift 1
  have p134 := p133.lift 2
  have p135 := p134.lift 4
  have p136 := p135.lift 5
  have p137 := p128.sub p136 (by decide +kernel)
  have p138 := p26.mul p137
  have p139 := p80.lift 6
  have p140 := p11.scale 100000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p139.add p142 (by decide +kernel)
  have p144 := p5.mul p31
  have p145 := p144.mul p78
  have p146 := p143.scale 100000
  have p147 := p145.lift 6
  have p148 := p146.add p147 (by decide +kernel)
  have p149 := p70.mul p148
  have p150 := p30.mul p78
  have p151 := p5.mul p27
  have p152 := p31.lift 6
  have p153 := p152.add p142 (by decide +kernel)
  have p154 := p1.mul p153
  have p155 := p154.mul p78
  have p156 := p151.scale 1000000000000000
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 5
  have p160 := p159.lift 6
  have p161 := p155.lift 2
  have p162 := p160.add p161 (by decide +kernel)
  have p163 := p25.mul p162
  have p164 := p153.mul p78
  have p165 := p80.scale 100000
  have p166 := p165.lift 6
  have p167 := p166.add p164 (by decide +kernel)
  have p168 := p167.mul p91
  have p169 := p163.lift 4
  have p170 := p168.scale 10000000000
  have p171 := p170.lift 1
  have p172 := p171.lift 2
  have p173 := p172.lift 5
  have p174 := p173.lift 5
  have p175 := p174.lift 6
  have p176 := p169.add p175 (by decide +kernel)
  have p177 := p150.mul p176
  have p178 := p149.scale 100000000000
  have p179 := p178.lift 1
  have p180 := p179.lift 2
  have p181 := p180.lift 4
  have p182 := p181.lift 5
  have p183 := p182.lift 5
  have p184 := p183.lift 6
  have p185 := p177.lift 3
  have p186 := p184.add p185 (by decide +kernel)
  have p187 := p43.mul p186
  have p188 := p39.mul p187
  have p189 := p138.scale 100000
  have p190 := p189.lift 2
  have p191 := p190.lift 6
  have p192 := p188.lift 5
  have p193 := p191.sub p192 (by decide +kernel)
  refine p193.yes (m:=2304) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=576) rfl ?_
  refine Grid.next (n:=144) rfl ?_
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def digit (n i : ℕ) := (n >>> (i*17)) &&& 131071
def fits (r n : ℕ) (B : Block 7) :=
  let u := digit n 0
  let v := digit n 1
  let x := digit n 2
  let o := digit n 3
  decide (u ≤ v ∧ 0 < v ∧ v ≤ 100000 ∧ x ≤ 100000 ∧ o ≤ 100000) &&
    chip 360000 v r x u o B && chip 685000 v r x u o B
def approve (r : ℕ) (B : Block 7) (n : ℕ) := fits r n B

def bill (a z t e w d T k c s G x : ℝ) :=
  s*(e*(2*c+T+2*k*x)+a*x*(G*(2*t+d*(k+T)*x)+(2*c+(k+T)*x)*w))

def Act (a z t e w d T k c s G p q x o : ℝ) :=
  0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ o ∧ o ≤ 1 ∧
  0 ≤ (1-d)*G*((t+share q k t)*((a-1)*(1-s*c)+d*0.3+e+
    a*(s*x*(2*c-x)-(1-p)*alt w o))-a*p*share q k t*(1-w)-p*k*e)-
    (t+share q k t)*bill a z t e w d T k c s G x

def Pass (r : ℕ) (b : ℕ) (y : Fin 7 → ℝ) :=
  ∃ p q x o, Act (y 0) (y 1) (y 2) ((1-0.2499*y 0)*y 3) (y 4) (y 5) (y 6)
    (y 0*y 1) (1+(1-y 0)*y 1) (real r)
    (2+1.04*y 5+y 6+real (if b=3 then 360000 else 685000)*y 1) p q x o

lemma proved (r b : ℕ) (y : Fin 7 → ℝ) (B : Block 7) (n : ℕ)
    (h : Inside 100000 B y) (ok : approve r B n = true) : Pass r b y := by
  obtain ⟨s,l⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp s
  obtain ⟨pq,nq,uq,ux,uo⟩ := of_decide_eq_true s
  have top (i : ℕ) (p : i ≤ 100000) : real i ≤ 1 := by
    have z : (i:ℝ) ≤ 100000 := by exact_mod_cast p
    unfold real
    linarith only [z]
  have eq : (digit n 0:ℝ) ≤ digit n 1 := by exact_mod_cast pq
  have pn : (0:ℝ) < digit n 1 := by exact_mod_cast nq
  refine ⟨real (digit n 0),real (digit n 1),real (digit n 2),real (digit n 3),
    nn _,mul_le_mul_of_nonneg_right eq (by norm_num : (0:ℝ) ≤ 0.00001),
    mul_pos pn (by norm_num : (0:ℝ) < 0.00001),top _ uq,nn _,top _ ux,nn _,top _ uo,?_⟩
  split
  · exact chip_ok _ _ _ _ _ _ y B h t
  exact chip_ok _ _ _ _ _ _ y B h l

def Ready (a z d T e s G : ℝ) :=
  0 ≤ s ∧ s ≤ 0.94 ∧ ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
    ∃ p q x o, Act a z t e w d T (a*z) (1+(1-a)*z) s G p q x o

variable {a z e d T : ℝ}

lemma use_grid (b r : ℕ) (B : Block 7) (tr : Tree 7) (ok : tr.run (approve r) B = true)
    (hr : r ≤ 94000) (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) (na : 0 ≤ a)
    (grid : ∀ t v w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,v,w,d,T]) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  have hr' : (r:ℝ) ≤ 94000 := by exact_mod_cast hr
  refine ⟨real r,nn _,by unfold real; linarith only [hr'],?_⟩
  intro t w nt ut nw uw
  have pd : 0 < 1-0.2499*a := by linarith only [ue,na,ne]
  let v := e/(1-0.2499*a)
  have nv : 0 ≤ v := div_nonneg ne pd.le
  have uv : v ≤ 1 := (div_le_one pd).mpr (by linarith only [ue,na])
  have a₁ : (1-0.2499*a)*v=e := mul_div_cancel₀ _ pd.ne'
  have a₂ : 2+1.04*d+T+real (if b=3 then 360000 else 685000)*z = Ivy.factor b d z T := by
    by_cases h : b=3 <;> norm_num [Ivy.factor,h,real]
  have target : Pass r b ![a,z,t,v,w,d,T] :=
    Tree.good (P:=Pass r b) (proved r b) _ (grid t v w nt ut nv uv nw uw) ok
  rw [← a₁,← a₂]
  exact target


def block0 : Block 7 := ![(110000,130000),(0,6000),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def tree0 : Tree 7 :=
  (Bits.readTree 9 0x5f5c35061a8032730d4186a00bd161a830d40000660186a0a01220249f0755e61a830d40148230d4186a00003500c3505a1c2c35061a8030d40e09ca9aad067030d40f393c350219a40012000927cfa5670d4186a00fd29960a9ddd0000d800927cc0260030d4170d4101d0c35016f1c30d4101d0c3501ba9c00120030d4130d410c6bc35012d3430d411d28c3500274030d40e09ca4100954c30d3f2127c3500abec001200493e1402f0030d41004c0001868c06900030d4e03a0bdfb1ecf0407419e8c52590003700c350485a53a980681a13ce474a2c7bc26780004500061a300a8000c353016e00c3505042600186a305d20030d4306340061a8306f500c3503)
theorem ok0 : tree0.run (approve 86000) block0 = true := by decide +kernel

theorem land0 (b : ℕ) (la : 1.1 ≤ a) (ua : a ≤ 1.3) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  apply use_grid b 86000 _ _ ok0 (by decide) ne ue (by linarith only [la])
  intro t v w lt ht nv uv nw uw i
  fin_cases i <;> norm_num [block0] <;> constructor <;>
    linarith only [la,ua,nz,uz,nt,ut,ld,ud,lt,ht,nv,uv,nw,uw]

def block1 : Block 7 := ![(130000,210000),(0,6000),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def tree1 : Tree 7 :=
  (Bits.readTree 7 0x7d3e1a830d40131db0d4186a00b800c35061a8030d40e09cc350293243dfb547407ee10003600c3505c350407430d406ce80c350407430d4011460c350429430d4042a40004800c350400bc000c35380e816198623e101d03e9492710000dc030d4121e1e9c40165a844495adb01f940003700061a3009a000c353016000c350502bc00186a303920030d4303f40061a83045500c3503)
theorem ok1 : tree1.run (approve 83500) block1 = true := by decide +kernel

theorem land1 (b : ℕ) (la : 1.3 ≤ a) (ua : a ≤ 2.1) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  apply use_grid b 83500 _ _ ok1 (by decide) ne ue (by linarith only [la])
  intro t v w lt ht nv uv nw uw i
  fin_cases i <;> norm_num [block1] <;> constructor <;>
    linarith only [la,ua,nz,uz,nt,ut,ld,ud,lt,ht,nv,uv,nw,uw]

def block2 : Block 7 := ![(210000,400100),(0,6000),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def tree2 : Tree 7 :=
  (Bits.readTree 6 0x1494c35061a803148e1a830d401c139450fa28787d62a710138801063a1a7d0d3e821f201e360b860462804e200aa70003700061a3009a000c35300fd00186a3015f0030d4301c10061a83022200c3503)
theorem ok2 : tree2.run (approve 75700) block2 = true := by decide +kernel

theorem land2 (b : ℕ) (la : 2.1 ≤ a) (ua : a ≤ 4.001) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  apply use_grid b 75700 _ _ ok2 (by decide) ne ue (by linarith only [la])
  intro t v w lt ht nv uv nw uw i
  fin_cases i <;> norm_num [block2] <;> constructor <;>
    linarith only [la,ua,nz,uz,nt,ut,ld,ud,lt,ht,nv,uv,nw,uw]

theorem prepared (b : ℕ) (la : 1.1 ≤ a) (ua : a ≤ 4.001) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  rcases le_total a 1.3 with l|l
  · exact land0 b la l nz uz nt ut ld ud ne ue
  rcases le_total a 2.1 with m|m
  · exact land1 b l m nz uz nt ut ld ud ne ue
  exact land2 b m ua nz uz nt ut ld ud ne ue
end
end Wren.Piper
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

namespace Wren.Piper
open Infer Track Forest
variable {a z t e w d T k c s N p q x o W γ E P F J h r u B : ℝ} {ε : ℝ}

def revenue (a z t e w d T k c s N x : ℝ) :=
  (1-d)*N*((a-1)*(1-s*c)+d*0.3+e+a*(s*x*(2*c-x)))-bill a z t e w d T k c s N x

lemma Act.bound (g : Act a z t e w d T k c s N p q x o)
    (uc : c ≤ 1) (pk : 0 < k) (uk : k ≤ 1) (top : 1-d+F ≤ 1)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k ε P B F J u h t r)
    (pw : w = min 1 (γ*u)) (ng : 0 ≤ (1-d)*N)
    (nz : 0 ≤ z) (ak : a*z=k) (ze : z*e=B) :
    (1-d)*N*(k*(r+γ*u-w)-P) ≤ z*revenue a z t e w d T k c s N x := by
  have h₁ : Point d z γ 0 0 1 k ε P B F (t*(1+2*ε-2*z-t-h)) u h (1*t) r := by
    rw [one_mul]
    exact ⟨h₀.zero,h₀.full.trans uc,h₀.length,h₀.extra,le_rfl,h₀.cap,h₀.large,
      fun i j pi uij h f => h₀.test _ _ pi uij (uc.trans h) f⟩
  obtain ⟨n,y,a₀,b₀,_,_,e₀,f₀,win⟩ := g
  have b₁ := blend zero_lt_one pk uk top np nb h₁ pw h₀.zero (h₀.full.trans uc) n y a₀ b₀ e₀ f₀
  apply le_of_mul_le_mul_left _ (Wren.pos zero_lt_one pk h₀.zero (h₀.full.trans uc) a₀)
  have b₂ : denom 1 q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B =
      z*(denom 1 q k t*a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) := by
    rw [← ak,← ze];ring
  rw [b₂] at b₁
  have ch := mul_le_mul_of_nonneg_left b₁ ng
  unfold denom at ch ⊢
  rw [one_mul] at ch ⊢
  unfold revenue
  linarith only [mul_nonneg nz win,ch]

lemma budget (pd : 0 < d) (ud : d < 1) (pg : 0 < N) (ak : a*z=k)
    (cc : 1+(1-a)*z=c) (ze : z*e=d*N*E) :
    (1-d)*N*(d*z*0.3+(k-z)+d*N*E+
      k*Shell.cost d (d*N) c k T E (s/(1-d)) 0 u t x -
      Shell.bound d (d*N) c k T E (s/(1-d)) 0) =
      z*revenue a z t e w d T k c s N x -
      k*(d*N*u-w)*(s*x*(2*c+(k+T)*x)) := by
  have he : E = (z*e)/(d*N) := by
    exact (eq_div_iff (mul_pos pd pg).ne').mpr (by rw [ze,mul_comm])
  have ps := sub_pos.mpr ud
  rw [he,← ak,← cc]
  unfold Shell.cost Shell.rate Shell.bound revenue bill
  field_simp
  ring


lemma Ready.claim (v : Ready a z d T e s N)
    (pd : 0 < d) (ud : d < 1) (pg : 0 < N)
    (wg : 0.94*(2+2*z+T) ≤ (1-d)*N) (nz : 0 ≤ z) (nt : 0 ≤ T)
    (nc : 0 ≤ c) (uc : c ≤ 1) (pk : 0 < k) (uk : k ≤ 1) (top : 1-d+F ≤ 1)
    (np : 0 ≤ P) (ne : 0 ≤ E)
    (ak : a*z=k) (cc : 1+(1-a)*z=c) (ze : z*e=d*N*E) :
    Shell.Claim d z (d*N) c k ε T E P F J (d*z*0.3) (s/(1-d)) 0 := by
  obtain ⟨ns,us,v⟩ := v
  have ps := sub_pos.mpr ud
  have ph := mul_pos ps pg
  refine ⟨div_nonneg ns ps.le,le_rfl,?_⟩
  intro u h f r h₀
  let w := min 1 (d*N*u)
  have nw : 0 ≤ w := le_min zero_le_one (mul_nonneg (mul_pos pd pg).le h₀.length)
  obtain ⟨p,q,x,o,win⟩ := v f w h₀.zero (h₀.full.trans uc) nw (min_le_left _ _)
  rw [ak,cc] at win
  have nx := win.2.2.2.2.1
  have ux := win.2.2.2.2.2.1
  have key := win.bound uc pk uk top np (mul_nonneg (mul_pos pd pg).le ne) h₀ rfl
    ph.le nz ak ze
  have eq := budget (s:=s) (t:=f) (x:=x) (u:=u) (w:=w) (T:=T) pd ud pg ak cc ze
  have ac : c+k=1+z := by linarith only [cc,ak]
  have cap : s*x*(2*c+(k+T)*x) ≤ (1-d)*N := by
    have l : s*x ≤ 0.94 := by linarith only [us,mul_le_mul_of_nonneg_left ux ns]
    have u : 2*c+(k+T)*x ≤ 2+2*z+T := by
      linarith only [ac,pk,mul_le_mul_of_nonneg_left ux (add_nonneg pk.le nt)]
    exact (mul_le_mul l u (by positivity) (by norm_num)).trans wg
  refine ⟨x,nx,ux,?_⟩
  apply le_of_mul_le_mul_left _ ph
  linarith only [key,eq,mul_le_mul_of_nonneg_left cap
    (mul_nonneg pk.le (sub_nonneg.mpr (show w ≤ d*N*u from min_le_right _ _)))]

open Arcs Ivy Soft

theorem small_z {T Q H m ν β E : ℝ} {w l t g : V → ℝ}
    (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z (δ*factor b δ z T) ν β c k ε T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (fv : variance Y w t ≤ δ^2/2) (ak : a*z=k) (a₁ : 1.1 ≤ a) (a₂ : a ≤ 4.001)
    (sz : z ≤ 0.06) :
    z ≤ D.total+D.margin Y w (price G X Y w l z (δ*factor b δ z T) ν β t)+δ*z*0.3 := by
  have h := Ivy.positive v
  let r := δ*factor b δ z T*E/z
  have zr : z*r=δ*factor b δ z T*E := mul_div_cancel₀ _ v.pz.ne'
  have y := Ivy.normalize v p gap ir h.2.1 ak zr
  obtain ⟨_,r₁⟩ := prepared b a₁ a₂ v.pz.le sz v.nt v.ut v.ld v.ud y.nr y.ur
  have pk : 0 < k := ak.symm.trans_gt (mul_pos (by linarith only [a₁]) v.pz)
  have uc : c ≤ 1 := by
    linarith only [p.edge,ak,mul_le_mul_of_nonneg_right a₁ v.pz.le,v.pz]
  have uk : k ≤ 1 := by
    linarith only [ak,mul_le_mul_of_nonneg_right a₂ v.pz.le,sz]
  have f : 1-δ+variance Y w t ≤ 1 := by
    linarith only [fv,mul_self_le_mul_self v.pd.le v.ud,v.ld]
  exact Shell.apply_claim p pk (r₁.claim v.pd (by linarith only [v.ud]) h.2.1 h.2.2.1
    v.pz.le v.nt p.nc uc pk uk f (add_nonneg p.nP (mul_nonneg p.nν p.nJ)) p.nE
    ak (by linarith only [p.edge,ak]) zr)

end Wren.Piper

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

namespace Forest.Silo
open Glacier (mix bridged)

variable {δ z q T E h Q H L G N C U V X Y i j x y u v : ℝ}
  {b : ℕ}

def cut (Q z : ℝ) := (Q-z-0.85*z^2)/2
def left (Q z C q h : ℝ) := Q-z-q-0.85*z^2+C*q^2-2*h
def bill (L G N E h : ℝ) := L+G*E+N*h
def Out (b : ℕ) (δ z T Q L G N C E h : ℝ) : Prop :=
  let v := bill L G N E h
  let r := z-δ*v
  phi (b-1) δ (left Q z C r h) (T+r-E)+v ≤ phi b δ Q T

structure Rate (L G N C : ℝ) : Prop where
  nl : 0 ≤ L
  ul : L ≤ 2
  ng : 0 ≤ G
  ug : G ≤ 4.2
  nn : 0 ≤ N
  un : N ≤ 3.8
  nc : 0 ≤ C
  uc : C ≤ 3.35

structure Ends (b : ℕ) (δ z T Q L G N C : ℝ) : Prop where
  p : Out b δ z T Q L G N C 0 0
  t : Out b δ z T Q L G N C T 0
  h : Out b δ z T Q L G N C 0 (cut Q z)
  u : Out b δ z T Q L G N C T (cut Q z)

lemma kernel (b : ℕ) (x y : ℝ) :
    0 ≤ quad b*x^2+tilt b*x*y+y^2 := by
  by_cases u : b ≤ 3
  · interval_cases b <;> norm_num [quad,tilt]
    all_goals linarith only [sq_nonneg (y+0.4325*x),sq_nonneg x,sq_nonneg y]
  norm_num [quad,tilt,show ¬ b ≤ 2 by omega,show b ≠ 3 by omega]
  linarith only [sq_nonneg (y+0.445*x),sq_nonneg x]

lemma convex (b : ℕ) (δ X Y U V : ℝ) (ni : 0 ≤ i) (ui : i ≤ 1) :
    phi b δ (mix i X Y) (mix i U V) ≤ mix i (phi b δ X U) (phi b δ Y V) := by
  have s := mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (kernel b (X-Y) (U-V))
  unfold phi unit mix at *
  linarith only [s]

lemma p_fare (hb : 2 ≤ b) : 0.8 ≤ fare b := by
  unfold fare
  split_ifs <;> first | omega | norm_num

lemma diff (b : ℕ) (δ X Y U V : ℝ) :
    phi b δ X U - phi b δ Y V =
      (X-Y)*(fare b+quad b*(X+Y)+tilt b*U)+(U-V)*(2+1.04*δ+tilt b*Y+U+V) := by
  unfold phi unit
  ring

lemma increasing (hb : 2 ≤ b) (lx : -0.202 ≤ X) (le : X ≤ Y) (lu : -0.4 ≤ U) :
    phi b δ X U ≤ phi b δ Y U := by
  apply sub_nonneg.mp
  rw [diff,sub_self,zero_mul,add_zero]
  obtain ⟨_,_,nw,uw,nt,ut⟩ := prices b
  apply mul_nonneg (sub_nonneg.mpr le)
  linarith only [p_fare hb,uw,ut,mul_le_mul_of_nonneg_left (by linarith only [lx,le] : -0.404 ≤ Y+X) nw,
    mul_le_mul_of_nonneg_left lu nt]


variable {m e k f r a a' : ℝ} {b : ℕ}
  (d : Board δ H m T z Q b) (s : Rate L G N C)

include d in
lemma bounds : 0 ≤ cut Q z ∧ cut Q z ≤ 0.459 := by
  unfold cut
  constructor <;> linarith only [d.pz,d.base,d.uq,sq_nonneg z,
    mul_le_mul_of_nonneg_left d.uz d.pz.le]

include d s in
lemma bounded (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z) :
    -0.4 ≤ z-δ*bill L G N E h ∧ z-δ*bill L G N E h ≤ z := by
  have n : 0 ≤ bill L G N E h :=
    add_nonneg (add_nonneg s.nl (mul_nonneg s.ng ne)) (mul_nonneg s.nn nh)
  have u : bill L G N E h ≤ 6.58 := by
    unfold bill
    linarith only [s.ul,mul_le_mul s.ug (et.trans d.ut) ne (by norm_num),
      mul_le_mul s.un (uh.trans (bounds d).2) nh (by norm_num)]
  constructor
  · linarith only [mul_le_mul d.ud u n (by norm_num),d.pz]
  exact sub_le_self _ (mul_nonneg d.pd.le n)

include d s in
lemma span_left (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (lq : -0.4 ≤ q) (uq : q ≤ z) :
    -0.202 ≤ left Q z C q h ∧ left Q z C q h ≤ 1.86 := by
  have sq : q^2 ≤ 0.16 := by
    linarith only [mul_nonneg (sub_nonneg.mpr lq)
      (show 0 ≤ 0.4-q by linarith only [uq,d.uz])]
  unfold left
  unfold cut at uh
  exact ⟨by linarith only [uh,uq,d.uz,mul_nonneg s.nc (sq_nonneg q)],
    by linarith only [d.uq,d.pz,lq,sq_nonneg z,nh,mul_le_mul s.uc sq (sq_nonneg q) (by norm_num)]⟩

include d s in
lemma chord (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (ni : 0 ≤ i) (ui : i ≤ 1)
    (p : Out b δ z T Q L G N C e a)
    (p' : Out b δ z T Q L G N C f a')
    (ce : E=mix i e f) (ch : h=mix i a a') :
    Out b δ z T Q L G N C E h := by
  let u := bill L G N e a
  let v := bill L G N f a'
  let r := z-δ*u
  let t := z-δ*v
  let X := left Q z C r a
  let Y := left Q z C t a'
  let q := z-δ*bill L G N E h
  have a1 : bill L G N E h = mix i u v := by rw [ce,ch];unfold u v bill mix;ring
  have a2 : q = mix i r t := by unfold q r t;rw [a1];unfold mix;ring
  have a3 : T+q-E = mix i (T+r-e) (T+t-f) := by rw [ce,a2];unfold mix;ring
  have a4 : left Q z C q h ≤ mix i X Y := by
    rw [ch,a2]
    unfold X Y left mix
    linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui))
      (mul_nonneg s.nc (sq_nonneg (r-t)))]
  obtain ⟨lq,uq⟩ := bounded d s ne et nh uh
  have p1 := increasing (δ:=δ) (by have := d.three;omega : 2 ≤ b-1)
    (span_left d s nh uh lq uq).1 a4 (show -0.4 ≤ T+q-E by unfold q;linarith only [lq,et])
  have p2 := convex (b-1) δ X Y (T+r-e) (T+t-f) ni ui
  rw [← a3] at p2
  change phi (b-1) δ X (T+r-e)+u ≤ phi b δ Q T at p
  change phi (b-1) δ Y (T+t-f)+v ≤ phi b δ Q T at p'
  change phi (b-1) δ (left Q z C q h) (T+q-E) + _ ≤ _
  rw [a1]
  unfold mix at *
  linarith only [p1,p2,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr ui),
    mul_le_mul_of_nonneg_left p' ni]

include d s in
lemma fill (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (p : Ends b δ z T Q L G N C) :
    Out b δ z T Q L G N C E h := by
  obtain ⟨i,ni,ui,ie⟩ := bridged d.nt ne et
  obtain ⟨j,nj,uj,jh⟩ := bridged (bounds d).1 nh uh
  have e : E = mix i 0 T := by unfold mix;linarith only [ie]
  have u : h = mix j 0 (cut Q z) := by unfold mix;linarith only [jh]
  have h0 := chord d s ne et le_rfl (bounds d).1 ni ui p.p p.t e (by unfold mix;ring)
  have h1 := chord d s ne et (bounds d).1 le_rfl ni ui p.h p.u e (by unfold mix;ring)
  exact chord d s ne et nh uh nj uj h0 h1 (by unfold mix;ring) u


include d s in
lemma slope (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (lr : -0.4 ≤ r) (rq : r ≤ q) (uq : q ≤ z) :
    δ*(phi (b-1) δ (left Q z C q h) (T+q-E) -
      phi (b-1) δ (left Q z C r h) (T+r-E)) ≤ q-r := by
  let X := left Q z C q h
  let Y := left Q z C r h
  let A := fare (b-1)+quad (b-1)*(X+Y)+tilt (b-1)*(T+q-E)
  let B := 2+1.04*δ+tilt (b-1)*Y+(T+q-E)+(T+r-E)
  have n := sub_nonneg.mpr rq
  have b2 : 2 ≤ b-1 := by have := d.three;omega
  obtain ⟨_,uf,nw,uw,nt,ut⟩ := prices (b-1)
  obtain ⟨xl,xu⟩ := span_left d s nh uh (lr.trans rq) uq
  obtain ⟨yl,yu⟩ := span_left d s nh uh lr (rq.trans uq)
  have lx : -0.404 ≤ X+Y := by unfold X Y;linarith only [xl,yl]
  have ux : X+Y ≤ 3.72 := by unfold X Y;linarith only [xu,yu]
  have lt : -0.4 ≤ T+q-E := by linarith only [lr,rq,et]
  have u : T+q-E ≤ 0.873 := by linarith only [d.ut,uq,d.uz,ne]
  have na : 0 ≤ A := by
    unfold A
    linarith only [p_fare b2,uw,ut,mul_le_mul_of_nonneg_left lx nw,mul_le_mul_of_nonneg_left lt nt]
  have ua : A ≤ 4 := by
    unfold A
    linarith only [uf,uw,ut,mul_le_mul_of_nonneg_left ux nw,mul_le_mul_of_nonneg_left u nt]
  have ub : B ≤ 6 := by
    unfold B Y
    linarith only [d.ud,mul_le_mul_of_nonneg_left yu nt,ut,u,rq]
  have ab : (C*(q+r)-1)*A+B ≤ 8 := by
    have h : C*(q+r)-1 ≤ 0.36 := by
      linarith only [s.uc,mul_le_mul_of_nonneg_left
        (show q+r ≤ 0.404 by linarith only [d.uz,uq,rq]) s.nc]
    linarith only [mul_le_mul_of_nonneg_right h na,ua,ub]
  rw [diff]
  change δ*((X-Y)*A+((T+q-E)-(T+r-E))*B) ≤ _
  have xy : X-Y=(q-r)*(C*(q+r)-1) := by unfold X Y left;ring
  rw [xy]
  linarith only [mul_le_mul_of_nonneg_left
    (show δ*((C*(q+r)-1)*A+B) ≤ 1 by linarith only [d.ud,mul_le_mul_of_nonneg_left ab d.pd.le]) n]

include d s in
theorem move (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (uq : q ≤ z) (cash : z ≤ q+δ*bill L G N E h)
    (p : Ends b δ z T Q L G N C) :
    z-q ≤ δ*(phi b δ Q T-phi (b-1) δ (left Q z C q h) (T+q-E)) := by
  have k := slope d s ne et nh uh (bounded d s ne et nh uh).1 (sub_le_iff_le_add.mpr cash) uq
  have f := fill d s ne et nh uh p
  unfold Out at f
  dsimp only at f
  linarith only [k,mul_le_mul_of_nonneg_left f d.pd.le]


include d s in
lemma block (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h)
    (nq : 0 ≤ q) (uq : q ≤ z) (cash : z ≤ q+δ*bill L G N E h)
    (p : Ends b δ z T Q L G N C)
    (nk : 0 ≤ left Q z C q h)
    (ret : m-(b:ℝ)+q-z ≤ δ*phi (b-1) δ (left Q z C q h) (T+q-E)) :
    False := by
  have small : C*q ≤ 1 := by
    linarith only [mul_le_mul s.uc (uq.trans d.uz) nq (by norm_num)]
  have uh : h ≤ cut Q z := by
    unfold cut
    unfold left at nk
    linarith only [nk,mul_le_mul_of_nonneg_right small nq]
  linarith only [d.fail,ret,move d s ne et nh uh uq cash p]

include d s in
theorem close (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h)
    (nq : 0 ≤ q) (uq : q ≤ z) (cash : z ≤ q+δ*bill L G N E h)
    (p : Ends b δ z T Q L G N C)
    (lower : m-(b:ℝ)+q-z ≤ left Q z C q h)
    (cont : 0 ≤ m-(b:ℝ)+q-z →
       m-(b:ℝ)+q-z ≤ δ*phi (b-1) δ (left Q z C q h) (T+q-E)) :
    False := by
  rcases le_total 0 (m-(b:ℝ)+q-z) with a|a
  · exact block d s ne et nh nq uq cash p (a.trans lower) (cont a)
  let r := z-(m-(b:ℝ))
  let v := max 0 (h-(r-q))
  have nv : 0 ≤ v := le_max_left _ _
  have qr : q ≤ r := by unfold r;linarith only [a]
  have nr := nq.trans qr
  have ur : r ≤ z := sub_le_self _ (sub_nonneg.mpr d.bm)
  have pay : z ≤ r+δ*bill L G N E v := by
    have k : δ*N ≤ 1 := by linarith only [mul_le_mul d.ud s.un s.nn (by norm_num)]
    have hv : h-(r-q) ≤ v := le_max_right _ _
    unfold bill at *
    linarith only [cash,mul_le_mul_of_nonneg_left hv (mul_nonneg d.pd.le s.nn),
      mul_le_mul_of_nonneg_right k (sub_nonneg.mpr qr)]
  have nn : 0 ≤ left Q z C r v := by
    unfold left at *
    rcases le_total (h-(r-q)) 0 with y|y
    · rw [show v=0 from max_eq_left y]
      linarith only [d.base,ur,d.pz,mul_le_mul_of_nonneg_left d.uz d.pz.le,
        mul_nonneg s.nc (sq_nonneg r)]
    rw [show v=h-(r-q) from max_eq_right y]
    have pr : m-(b:ℝ)+r-z=0 := by unfold r;ring
    linarith only [pr,lower,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nq qr 2) s.nc]
  apply block d s ne et nv nr ur pay p nn
  rw [show m-(b:ℝ)+r-z=0 by unfold r;ring]
  have nt : 0 ≤ T+r-E := by linarith only [et,nr]
  exact mul_nonneg d.pd.le (add_nonneg (mul_nonneg (unit_nn _ nn nt) nn)
    (mul_nonneg (by linarith only [d.pd,nt]) nt))

end Forest.Silo

end
end Packet617

/- Four endpoint tests for the quadratic descent estimate. -/

namespace Packet617
namespace Forest.Silo.Ferry
open Bits
noncomputable section
structure Card where
  cnt : ℕ
  pri : ℕ
  quad0 : ℕ
  tilt0 : ℕ
  priNext : ℕ
  quadN : ℕ
  tiltN : ℕ
  slopeG : ℕ
  facN : ℕ
  rateN : ℕ
  fixed : ℕ
  linear : ℕ
  turn : ℕ
  addD : ℕ
  offset : ℕ
  u1 : ℕ
  u2 : ℕ
  cube : ℕ

def amount (c : Card) (δ z T W : ℝ) : ℝ :=
  z*(0.001*c.fixed+(0.001*c.linear-2)*z+(0.001*c.turn-1)*T+0.001*c.addD*δ)+
    (0.001*c.offset+0.001*c.u1*z+0.001*c.u2*T)*W

def delta (c : Card) (move deep : ℕ) (δ z T W : ℝ) : ℝ :=
  let Q := (c.cnt:ℝ)*z+W
  let h := (deep:ℝ)*0.5*(Q-z-0.85*z*z)
  let v := amount c δ z T W+
    (2+1.04*δ+T+0.001*c.slopeG*z)*((move:ℝ)*T)+(0.001*c.facN+0.001*c.rateN*z)*h
  let q := z-δ*v
  let R := Q-z-q-0.85*z*z+0.001*c.cube*q*q-2*h
  let U := T+q-(move:ℝ)*T
  (0.001*c.pri+0.001*c.quad0*Q+0.001*c.tilt0*T)*Q+(2+1.04*δ+T)*T-
   ((0.001*c.priNext+0.001*c.quadN*R+0.001*c.tiltN*U)*R+(2+1.04*δ+U)*U)-v

def roof (b : ℕ) (δ z T W : ℝ) :=
  δ*(((b:ℝ)+0.117+T)*((b:ℝ)+0.117+T)-((b:ℝ)+0.117))-((b:ℝ)*z+W)
def top (b : ℕ) (z T W : ℝ) := 1.026-1.53*T-((b:ℝ)*z+W)
def start (b : ℕ) (δ z W : ℝ) := 1.026-2.53*δ-((b:ℝ)*z+W)
def frame (δ z W : ℝ) := W-6.35*δ*z*z
def spare (w0 w1 w2 w3 b : ℕ) (δ z T W : ℝ) :=
  z*(0.00001*w0*roof b δ z T W+0.00001*w1*top b z T W+
    0.00001*w2*start b δ z W+0.00001*w3*frame δ z W)


def ferry (pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW : ℕ) (B : Block 4) : Bool :=
  let b := 629
  let a0 := IntWord.const 1
  let a1 := IntWord.const pri
  let a2 := a0.times a1
  let a3 := IntWord.const quad0
  let a4 := a0.times a3
  let a5 := IntWord.const cnt
  let a6 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a7 := a5.times a6
  let a8 := IntWord.aff b 1053 (B 0).1 (B 0).2
  let a9 := a7.bump b 1053
  let a10 := a8.bump b 1
  let a11 := a9.plus a10
  let a12 := a4.times a11
  let a13 := a2.times (IntWord.const 100000)
  let a14 := a13.bump b 1053
  let a15 := a14.bump b 1
  let a16 := a15.plus a12
  let a17 := IntWord.const tilt0
  let a18 := a0.times a17
  let a19 := IntWord.aff b 13 (B 2).1 (B 2).2
  let a20 := a18.times a19
  let a21 := a16.bump b 13
  let a22 := a20.bump b 1053
  let a23 := a22.bump b 1
  let a24 := a21.plus a23
  let a25 := a24.times a11
  let a26 := IntWord.const 2
  let a27 := IntWord.const 26
  let a28 := IntWord.aff b 117 (B 1).1 (B 1).2
  let a29 := a27.times a28
  let a30 := a26.times (IntWord.const 2500000)
  let a31 := a30.bump b 117
  let a32 := a31.plus a29
  let a33 := a32.bump b 13
  let a34 := a19.times (IntWord.const 25)
  let a35 := a34.bump b 117
  let a36 := a33.plus a35
  let a37 := a36.times a19
  let a38 := a25.bump b 117
  let a39 := a38.bump b 13
  let a40 := a37.times (IntWord.const 40)
  let a41 := a40.bump b 1053
  let a42 := a41.bump b 1053
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.plus a44
  let a46 := IntWord.const priNext
  let a47 := a0.times a46
  let a48 := IntWord.const quadN
  let a49 := a0.times a48
  let a50 := a6.bump b 1053
  let a51 := a11.minus a50
  let a52 := IntWord.const fixed
  let a53 := a0.times a52
  let a54 := IntWord.const linear
  let a55 := a0.times a54
  let a56 := a26.times (IntWord.const 1000)
  let a57 := a55.minus a56
  let a58 := a57.times a6
  let a59 := a53.times (IntWord.const 100000)
  let a60 := a59.bump b 1
  let a61 := a60.plus a58
  let a62 := IntWord.const turn
  let a63 := a0.times a62
  let a64 := IntWord.const 1
  let a65 := a64.times (IntWord.const 1000)
  let a66 := a63.minus a65
  let a67 := a66.times a19
  let a68 := a61.bump b 13
  let a69 := a67.bump b 1
  let a70 := a68.plus a69
  let a71 := IntWord.const addD
  let a72 := a0.times a71
  let a73 := a72.times a28
  let a74 := a70.bump b 117
  let a75 := a73.bump b 13
  let a76 := a75.bump b 1
  let a77 := a74.plus a76
  let a78 := a6.times a77
  let a79 := IntWord.const offset
  let a80 := a0.times a79
  let a81 := IntWord.const u1
  let a82 := a0.times a81
  let a83 := a82.times a6
  let a84 := a80.times (IntWord.const 100000)
  let a85 := a84.bump b 1
  let a86 := a85.plus a83
  let a87 := IntWord.const u2
  let a88 := a0.times a87
  let a89 := a88.times a19
  let a90 := a86.bump b 13
  let a91 := a89.bump b 1
  let a92 := a90.plus a91
  let a93 := a92.times a8
  let a94 := a78.bump b 1053
  let a95 := a93.bump b 117
  let a96 := a95.bump b 1
  let a97 := a94.plus a96
  let a98 := IntWord.const slopeG
  let a99 := a0.times a98
  let a100 := a99.times a6
  let a101 := a36.times (IntWord.const 40)
  let a102 := a101.bump b 1
  let a103 := a100.bump b 117
  let a104 := a103.bump b 13
  let a105 := a102.plus a104
  let a106 := IntWord.const move
  let a107 := a106.times a19
  let a108 := a105.times a107
  let a109 := a97.bump b 13
  let a110 := a108.bump b 1053
  let a111 := a110.bump b 1
  let a112 := a109.plus a111
  let a113 := IntWord.const facN
  let a114 := a0.times a113
  let a115 := IntWord.const rateN
  let a116 := a0.times a115
  let a117 := a116.times a6
  let a118 := a114.times (IntWord.const 100000)
  let a119 := a118.bump b 1
  let a120 := a119.plus a117
  let a121 := IntWord.const deep
  let a122 := IntWord.const 1
  let a123 := a121.times a122
  let a124 := IntWord.const 17
  let a125 := a124.times a6
  let a126 := a125.times a6
  let a127 := a51.times (IntWord.const 2000000)
  let a128 := a127.bump b 1
  let a129 := a126.bump b 1053
  let a130 := a128.minus a129
  let a131 := a123.times a130
  let a132 := a120.times a131
  let a133 := a112.times (IntWord.const 4000000)
  let a134 := a133.bump b 1
  let a135 := a132.bump b 117
  let a136 := a135.bump b 13
  let a137 := a136.bump b 13
  let a138 := a134.plus a137
  let a139 := a28.times a138
  let a140 := a6.times (IntWord.const 40000000000000000000)
  let a141 := a140.bump b 1053
  let a142 := a141.bump b 117
  let a143 := a142.bump b 117
  let a144 := a143.bump b 13
  let a145 := a144.bump b 13
  let a146 := a145.bump b 1
  let a147 := a146.bump b 1
  let a148 := a147.minus a139
  let a149 := a51.times (IntWord.const 40000000000000000000)
  let a150 := a149.bump b 117
  let a151 := a150.bump b 117
  let a152 := a151.bump b 13
  let a153 := a152.bump b 13
  let a154 := a153.bump b 1
  let a155 := a154.bump b 1
  let a156 := a155.minus a148
  let a157 := a126.times (IntWord.const 20000000000000)
  let a158 := a157.bump b 1053
  let a159 := a158.bump b 117
  let a160 := a159.bump b 117
  let a161 := a160.bump b 13
  let a162 := a161.bump b 13
  let a163 := a162.bump b 1
  let a164 := a156.minus a163
  let a165 := IntWord.const cube
  let a166 := a0.times a165
  let a167 := a166.times a148
  let a168 := a167.times a148
  let a169 := a164.times (IntWord.const 4000000000000000000000000000)
  let a170 := a169.bump b 1053
  let a171 := a170.bump b 117
  let a172 := a171.bump b 117
  let a173 := a172.bump b 13
  let a174 := a173.bump b 13
  let a175 := a174.bump b 1
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a177.plus a168
  let a179 := a26.times a131
  let a180 := a179.times (IntWord.const 40000000000000000000000000000000000000000)
  let a181 := a180.bump b 1053
  let a182 := a181.bump b 117
  let a183 := a182.bump b 117
  let a184 := a183.bump b 117
  let a185 := a184.bump b 117
  let a186 := a185.bump b 13
  let a187 := a186.bump b 13
  let a188 := a187.bump b 13
  let a189 := a188.bump b 13
  let a190 := a189.bump b 1
  let a191 := a190.bump b 1
  let a192 := a191.bump b 1
  let a193 := a192.bump b 1
  let a194 := a178.minus a193
  let a195 := a49.times a194
  let a196 := a47.times (IntWord.const 16000000000000000000000000000000000000000000000000000)
  let a197 := a196.bump b 1053
  let a198 := a197.bump b 1053
  let a199 := a198.bump b 117
  let a200 := a199.bump b 117
  let a201 := a200.bump b 117
  let a202 := a201.bump b 117
  let a203 := a202.bump b 13
  let a204 := a203.bump b 13
  let a205 := a204.bump b 13
  let a206 := a205.bump b 13
  let a207 := a206.bump b 1
  let a208 := a207.bump b 1
  let a209 := a208.bump b 1
  let a210 := a209.bump b 1
  let a211 := a210.bump b 1
  let a212 := a211.bump b 1
  let a213 := a212.plus a195
  let a214 := IntWord.const tiltN
  let a215 := a0.times a214
  let a216 := a19.times (IntWord.const 40000000000000000000)
  let a217 := a216.bump b 1053
  let a218 := a217.bump b 117
  let a219 := a218.bump b 117
  let a220 := a219.bump b 13
  let a221 := a220.bump b 1
  let a222 := a221.bump b 1
  let a223 := a222.bump b 1
  let a224 := a223.plus a148
  let a225 := a107.times (IntWord.const 40000000000000000000)
  let a226 := a225.bump b 1053
  let a227 := a226.bump b 117
  let a228 := a227.bump b 117
  let a229 := a228.bump b 13
  let a230 := a229.bump b 1
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a224.minus a232
  let a234 := a215.times a233
  let a235 := a234.times (IntWord.const 4000000000000000000000000000)
  let a236 := a235.bump b 1053
  let a237 := a236.bump b 117
  let a238 := a237.bump b 117
  let a239 := a238.bump b 13
  let a240 := a239.bump b 13
  let a241 := a240.bump b 1
  let a242 := a241.bump b 1
  let a243 := a242.bump b 1
  let a244 := a213.plus a243
  let a245 := a244.times a194
  let a246 := a32.times (IntWord.const 1600000000000000000)
  let a247 := a246.bump b 1053
  let a248 := a247.bump b 117
  let a249 := a248.bump b 13
  let a250 := a249.bump b 13
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a252.bump b 1
  let a254 := a253.plus a233
  let a255 := a254.times a233
  let a256 := a255.times (IntWord.const 16000000000000000000000000000000000000000000000000000000000)
  let a257 := a256.bump b 1053
  let a258 := a257.bump b 1053
  let a259 := a258.bump b 117
  let a260 := a259.bump b 117
  let a261 := a260.bump b 117
  let a262 := a261.bump b 117
  let a263 := a262.bump b 13
  let a264 := a263.bump b 13
  let a265 := a264.bump b 13
  let a266 := a265.bump b 13
  let a267 := a266.bump b 1
  let a268 := a267.bump b 1
  let a269 := a268.bump b 1
  let a270 := a269.bump b 1
  let a271 := a270.bump b 1
  let a272 := a271.bump b 1
  let a273 := a245.plus a272
  let a274 := a45.times (IntWord.const 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a275 := a274.bump b 1053
  let a276 := a275.bump b 1053
  let a277 := a276.bump b 117
  let a278 := a277.bump b 117
  let a279 := a278.bump b 117
  let a280 := a279.bump b 117
  let a281 := a280.bump b 117
  let a282 := a281.bump b 117
  let a283 := a282.bump b 117
  let a284 := a283.bump b 13
  let a285 := a284.bump b 13
  let a286 := a285.bump b 13
  let a287 := a286.bump b 13
  let a288 := a287.bump b 13
  let a289 := a288.bump b 13
  let a290 := a289.bump b 1
  let a291 := a290.bump b 1
  let a292 := a291.bump b 1
  let a293 := a292.bump b 1
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.minus a273
  let a301 := a138.times (IntWord.const 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a302 := a301.bump b 1053
  let a303 := a302.bump b 1053
  let a304 := a303.bump b 1053
  let a305 := a304.bump b 117
  let a306 := a305.bump b 117
  let a307 := a306.bump b 117
  let a308 := a307.bump b 117
  let a309 := a308.bump b 117
  let a310 := a309.bump b 117
  let a311 := a310.bump b 117
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 13
  let a317 := a316.bump b 13
  let a318 := a317.bump b 1
  let a319 := a318.bump b 1
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a321.bump b 1
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a300.minus a326
  let a328 := IntWord.const 1
  let a329 := IntWord.const roofW
  let a330 := a328.times a329
  let a331 := IntWord.const 117
  let a332 := a5.times (IntWord.const 1000)
  let a333 := a332.plus a331
  let a334 := a333.times (IntWord.const 100)
  let a335 := a334.bump b 13
  let a336 := a335.plus a19
  let a337 := a336.times a336
  let a338 := a333.times (IntWord.const 10000000)
  let a339 := a338.bump b 13
  let a340 := a339.bump b 13
  let a341 := a337.minus a340
  let a342 := a28.times a341
  let a343 := a342.bump b 1053
  let a344 := a343.bump b 1
  let a345 := a11.times (IntWord.const 10000000000)
  let a346 := a345.bump b 117
  let a347 := a346.bump b 13
  let a348 := a347.bump b 13
  let a349 := a344.minus a348
  let a350 := a330.times a349
  let a351 := IntWord.const topW
  let a352 := a328.times a351
  let a353 := IntWord.const 513
  let a354 := IntWord.const 153
  let a355 := a354.times a19
  let a356 := a353.times (IntWord.const 20000)
  let a357 := a356.bump b 13
  let a358 := a357.minus a355
  let a359 := a358.bump b 1053
  let a360 := a359.bump b 1
  let a361 := a11.times (IntWord.const 100)
  let a362 := a361.bump b 13
  let a363 := a360.minus a362
  let a364 := a352.times a363
  let a365 := a364.times (IntWord.const 100000000)
  let a366 := a365.bump b 117
  let a367 := a366.bump b 13
  let a368 := a350.plus a367
  let a369 := IntWord.const startW
  let a370 := a328.times a369
  let a371 := IntWord.const 253
  let a372 := a371.times a28
  let a373 := a356.bump b 117
  let a374 := a373.minus a372
  let a375 := a374.bump b 1053
  let a376 := a375.bump b 1
  let a377 := a361.bump b 117
  let a378 := a376.minus a377
  let a379 := a370.times a378
  let a380 := a379.times (IntWord.const 100000000)
  let a381 := a380.bump b 13
  let a382 := a381.bump b 13
  let a383 := a368.plus a382
  let a384 := IntWord.const baseW
  let a385 := a328.times a384
  let a386 := IntWord.const 127
  let a387 := a386.times a28
  let a388 := a387.times a6
  let a389 := a388.times a6
  let a390 := a8.times (IntWord.const 200000000000)
  let a391 := a390.bump b 117
  let a392 := a391.bump b 1
  let a393 := a392.bump b 1
  let a394 := a389.bump b 1053
  let a395 := a393.minus a394
  let a396 := a385.times a395
  let a397 := a383.times (IntWord.const 20)
  let a398 := a397.bump b 1
  let a399 := a396.bump b 13
  let a400 := a399.bump b 13
  let a401 := a398.plus a400
  let a402 := a6.times a401
  let a403 := a402.times (IntWord.const 1280000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a404 := a403.bump b 1053
  let a405 := a404.bump b 1053
  let a406 := a405.bump b 1053
  let a407 := a406.bump b 117
  let a408 := a407.bump b 117
  let a409 := a408.bump b 117
  let a410 := a409.bump b 117
  let a411 := a410.bump b 117
  let a412 := a411.bump b 117
  let a413 := a412.bump b 117
  let a414 := a413.bump b 13
  let a415 := a414.bump b 13
  let a416 := a415.bump b 13
  let a417 := a416.bump b 13
  let a418 := a417.bump b 13
  let a419 := a418.bump b 13
  let a420 := a419.bump b 1
  let a421 := a420.bump b 1
  let a422 := a421.bump b 1
  let a423 := a422.bump b 1
  let a424 := a423.bump b 1
  let a425 := a424.bump b 1
  let a426 := a425.bump b 1
  let a427 := a426.bump b 1
  let a428 := a427.bump b 1
  let a429 := a327.minus a428
  IntWord.pass b 5265 a429

lemma ferry_ok (pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW : ℕ) : Proves 4 100000 (ferry pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW) (fun u => 0 ≤ delta ⟨cnt,pri,quad0,tilt0,priNext,quadN,tiltN,slopeG,facN,rateN,fixed,linear,turn,addD,offset,u1,u2,cube⟩ move deep (u 1) (u 3) (u 2) (u 0) - spare roofW topW startW baseW cnt (u 1) (u 3) (u 2) (u 0)) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![1053,117,13,1]
  let b := 629
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1000 0.001 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) pri 1 (↑pri) (by simp)
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) quad0 1 (↑quad0) (by simp)
  have p4 := p0.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p6 := hr 3
  have p7 := p5.mul p6
  have p8 := hr 0
  have p9 := p7.lift 0
  have p10 := p8.lift 3
  have p11 := p9.add p10 (by decide +kernel)
  have p12 := p4.mul p11
  have p13 := p2.scale 100000
  have p14 := p13.lift 0
  have p15 := p14.lift 3
  have p16 := p15.add p12 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) tilt0 1 (↑tilt0) (by simp)
  have p18 := p0.mul p17
  have p19 := hr 2
  have p20 := p18.mul p19
  have p21 := p16.lift 2
  have p22 := p20.lift 0
  have p23 := p22.lift 3
  have p24 := p21.add p23 (by decide +kernel)
  have p25 := p24.mul p11
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p27 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p28 := hr 1
  have p29 := p27.mul p28
  have p30 := p26.scale 2500000
  have p31 := p30.lift 1
  have p32 := p31.add p29 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 25
  have p35 := p34.lift 1
  have p36 := p33.add p35 (by decide +kernel)
  have p37 := p36.mul p19
  have p38 := p25.lift 1
  have p39 := p38.lift 2
  have p40 := p37.scale 40
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 3
  have p44 := p43.lift 3
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) priNext 1 (↑priNext) (by simp)
  have p47 := p0.mul p46
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) quadN 1 (↑quadN) (by simp)
  have p49 := p0.mul p48
  have p50 := p6.lift 0
  have p51 := p11.sub p50 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) fixed 1 (↑fixed) (by simp)
  have p53 := p0.mul p52
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) linear 1 (↑linear) (by simp)
  have p55 := p0.mul p54
  have p56 := p26.scale 1000
  have p57 := p55.sub p56 (by decide +kernel)
  have p58 := p57.mul p6
  have p59 := p53.scale 100000
  have p60 := p59.lift 3
  have p61 := p60.add p58 (by decide +kernel)
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) turn 1 (↑turn) (by simp)
  have p63 := p0.mul p62
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p65 := p64.scale 1000
  have p66 := p63.sub p65 (by decide +kernel)
  have p67 := p66.mul p19
  have p68 := p61.lift 2
  have p69 := p67.lift 3
  have p70 := p68.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) addD 1 (↑addD) (by simp)
  have p72 := p0.mul p71
  have p73 := p72.mul p28
  have p74 := p70.lift 1
  have p75 := p73.lift 2
  have p76 := p75.lift 3
  have p77 := p74.add p76 (by decide +kernel)
  have p78 := p6.mul p77
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) offset 1 (↑offset) (by simp)
  have p80 := p0.mul p79
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) u1 1 (↑u1) (by simp)
  have p82 := p0.mul p81
  have p83 := p82.mul p6
  have p84 := p80.scale 100000
  have p85 := p84.lift 3
  have p86 := p85.add p83 (by decide +kernel)
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) u2 1 (↑u2) (by simp)
  have p88 := p0.mul p87
  have p89 := p88.mul p19
  have p90 := p86.lift 2
  have p91 := p89.lift 3
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := p92.mul p8
  have p94 := p78.lift 0
  have p95 := p93.lift 1
  have p96 := p95.lift 3
  have p97 := p94.add p96 (by decide +kernel)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) slopeG 1 (↑slopeG) (by simp)
  have p99 := p0.mul p98
  have p100 := p99.mul p6
  have p101 := p36.scale 40
  have p102 := p101.lift 3
  have p103 := p100.lift 1
  have p104 := p103.lift 2
  have p105 := p102.add p104 (by decide +kernel)
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) move 1 (↑move) (by simp)
  have p107 := p106.mul p19
  have p108 := p105.mul p107
  have p109 := p97.lift 2
  have p110 := p108.lift 0
  have p111 := p110.lift 3
  have p112 := p109.add p111 (by decide +kernel)
  have p113 := QR.atom (x:=t) (s:=s) (b:=b) facN 1 (↑facN) (by simp)
  have p114 := p0.mul p113
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) rateN 1 (↑rateN) (by simp)
  have p116 := p0.mul p115
  have p117 := p116.mul p6
  have p118 := p114.scale 100000
  have p119 := p118.lift 3
  have p120 := p119.add p117 (by decide +kernel)
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) deep 1 (↑deep) (by simp)
  have p122 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p123 := p121.mul p122
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p125 := p124.mul p6
  have p126 := p125.mul p6
  have p127 := p51.scale 2000000
  have p128 := p127.lift 3
  have p129 := p126.lift 0
  have p130 := p128.sub p129 (by decide +kernel)
  have p131 := p123.mul p130
  have p132 := p120.mul p131
  have p133 := p112.scale 4000000
  have p134 := p133.lift 3
  have p135 := p132.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p134.add p137 (by decide +kernel)
  have p139 := p28.mul p138
  have p140 := p6.scale 40000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p142.lift 1
  have p144 := p143.lift 2
  have p145 := p144.lift 2
  have p146 := p145.lift 3
  have p147 := p146.lift 3
  have p148 := p147.sub p139 (by decide +kernel)
  have p149 := p51.scale 40000000000000000000
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p148 (by decide +kernel)
  have p157 := p126.scale 20000000000000
  have p158 := p157.lift 0
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 3
  have p164 := p156.sub p163 (by decide +kernel)
  have p165 := QR.atom (x:=t) (s:=s) (b:=b) cube 1 (↑cube) (by simp)
  have p166 := p0.mul p165
  have p167 := p166.mul p148
  have p168 := p167.mul p148
  have p169 := p164.scale 4000000000000000000000000000
  have p170 := p169.lift 0
  have p171 := p170.lift 1
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p173.lift 2
  have p175 := p174.lift 3
  have p176 := p175.lift 3
  have p177 := p176.lift 3
  have p178 := p177.add p168 (by decide +kernel)
  have p179 := p26.mul p131
  have p180 := p179.scale 40000000000000000000000000000000000000000
  have p181 := p180.lift 0
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 1
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 3
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p192.lift 3
  have p194 := p178.sub p193 (by decide +kernel)
  have p195 := p49.mul p194
  have p196 := p47.scale 16000000000000000000000000000000000000000000000000000
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 1
  have p202 := p201.lift 1
  have p203 := p202.lift 2
  have p204 := p203.lift 2
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p206.lift 3
  have p208 := p207.lift 3
  have p209 := p208.lift 3
  have p210 := p209.lift 3
  have p211 := p210.lift 3
  have p212 := p211.lift 3
  have p213 := p212.add p195 (by decide +kernel)
  have p214 := QR.atom (x:=t) (s:=s) (b:=b) tiltN 1 (↑tiltN) (by simp)
  have p215 := p0.mul p214
  have p216 := p19.scale 40000000000000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 1
  have p220 := p219.lift 2
  have p221 := p220.lift 3
  have p222 := p221.lift 3
  have p223 := p222.lift 3
  have p224 := p223.add p148 (by decide +kernel)
  have p225 := p107.scale 40000000000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 2
  have p230 := p229.lift 3
  have p231 := p230.lift 3
  have p232 := p231.lift 3
  have p233 := p224.sub p232 (by decide +kernel)
  have p234 := p215.mul p233
  have p235 := p234.scale 4000000000000000000000000000
  have p236 := p235.lift 0
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 3
  have p242 := p241.lift 3
  have p243 := p242.lift 3
  have p244 := p213.add p243 (by decide +kernel)
  have p245 := p244.mul p194
  have p246 := p32.scale 1600000000000000000
  have p247 := p246.lift 0
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p251.lift 3
  have p253 := p252.lift 3
  have p254 := p253.add p233 (by decide +kernel)
  have p255 := p254.mul p233
  have p256 := p255.scale 16000000000000000000000000000000000000000000000000000000000
  have p257 := p256.lift 0
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 1
  have p261 := p260.lift 1
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.lift 2
  have p266 := p265.lift 2
  have p267 := p266.lift 3
  have p268 := p267.lift 3
  have p269 := p268.lift 3
  have p270 := p269.lift 3
  have p271 := p270.lift 3
  have p272 := p271.lift 3
  have p273 := p245.add p272 (by decide +kernel)
  have p274 := p45.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 1
  have p280 := p279.lift 1
  have p281 := p280.lift 1
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p284.lift 2
  have p286 := p285.lift 2
  have p287 := p286.lift 2
  have p288 := p287.lift 2
  have p289 := p288.lift 2
  have p290 := p289.lift 3
  have p291 := p290.lift 3
  have p292 := p291.lift 3
  have p293 := p292.lift 3
  have p294 := p293.lift 3
  have p295 := p294.lift 3
  have p296 := p295.lift 3
  have p297 := p296.lift 3
  have p298 := p297.lift 3
  have p299 := p298.lift 3
  have p300 := p299.sub p273 (by decide +kernel)
  have p301 := p138.scale 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 1
  have p307 := p306.lift 1
  have p308 := p307.lift 1
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 2
  have p313 := p312.lift 2
  have p314 := p313.lift 2
  have p315 := p314.lift 2
  have p316 := p315.lift 2
  have p317 := p316.lift 2
  have p318 := p317.lift 3
  have p319 := p318.lift 3
  have p320 := p319.lift 3
  have p321 := p320.lift 3
  have p322 := p321.lift 3
  have p323 := p322.lift 3
  have p324 := p323.lift 3
  have p325 := p324.lift 3
  have p326 := p325.lift 3
  have p327 := p300.sub p326 (by decide +kernel)
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) roofW 1 (↑roofW) (by simp)
  have p330 := p328.mul p329
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p332 := p5.scale 1000
  have p333 := p332.add p331 (by decide +kernel)
  have p334 := p333.scale 100
  have p335 := p334.lift 2
  have p336 := p335.add p19 (by decide +kernel)
  have p337 := p336.mul p336
  have p338 := p333.scale 10000000
  have p339 := p338.lift 2
  have p340 := p339.lift 2
  have p341 := p337.sub p340 (by decide +kernel)
  have p342 := p28.mul p341
  have p343 := p342.lift 0
  have p344 := p343.lift 3
  have p345 := p11.scale 10000000000
  have p346 := p345.lift 1
  have p347 := p346.lift 2
  have p348 := p347.lift 2
  have p349 := p344.sub p348 (by decide +kernel)
  have p350 := p330.mul p349
  have p351 := QR.atom (x:=t) (s:=s) (b:=b) topW 1 (↑topW) (by simp)
  have p352 := p328.mul p351
  have p353 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p354 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p355 := p354.mul p19
  have p356 := p353.scale 20000
  have p357 := p356.lift 2
  have p358 := p357.sub p355 (by decide +kernel)
  have p359 := p358.lift 0
  have p360 := p359.lift 3
  have p361 := p11.scale 100
  have p362 := p361.lift 2
  have p363 := p360.sub p362 (by decide +kernel)
  have p364 := p352.mul p363
  have p365 := p364.scale 100000000
  have p366 := p365.lift 1
  have p367 := p366.lift 2
  have p368 := p350.add p367 (by decide +kernel)
  have p369 := QR.atom (x:=t) (s:=s) (b:=b) startW 1 (↑startW) (by simp)
  have p370 := p328.mul p369
  have p371 := QR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p372 := p371.mul p28
  have p373 := p356.lift 1
  have p374 := p373.sub p372 (by decide +kernel)
  have p375 := p374.lift 0
  have p376 := p375.lift 3
  have p377 := p361.lift 1
  have p378 := p376.sub p377 (by decide +kernel)
  have p379 := p370.mul p378
  have p380 := p379.scale 100000000
  have p381 := p380.lift 2
  have p382 := p381.lift 2
  have p383 := p368.add p382 (by decide +kernel)
  have p384 := QR.atom (x:=t) (s:=s) (b:=b) baseW 1 (↑baseW) (by simp)
  have p385 := p328.mul p384
  have p386 := QR.atom (x:=t) (s:=s) (b:=b) 127 20 6.35 (by norm_num)
  have p387 := p386.mul p28
  have p388 := p387.mul p6
  have p389 := p388.mul p6
  have p390 := p8.scale 200000000000
  have p391 := p390.lift 1
  have p392 := p391.lift 3
  have p393 := p392.lift 3
  have p394 := p389.lift 0
  have p395 := p393.sub p394 (by decide +kernel)
  have p396 := p385.mul p395
  have p397 := p383.scale 20
  have p398 := p397.lift 3
  have p399 := p396.lift 2
  have p400 := p399.lift 2
  have p401 := p398.add p400 (by decide +kernel)
  have p402 := p6.mul p401
  have p403 := p402.scale 1280000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p404 := p403.lift 0
  have p405 := p404.lift 0
  have p406 := p405.lift 0
  have p407 := p406.lift 1
  have p408 := p407.lift 1
  have p409 := p408.lift 1
  have p410 := p409.lift 1
  have p411 := p410.lift 1
  have p412 := p411.lift 1
  have p413 := p412.lift 1
  have p414 := p413.lift 2
  have p415 := p414.lift 2
  have p416 := p415.lift 2
  have p417 := p416.lift 2
  have p418 := p417.lift 2
  have p419 := p418.lift 2
  have p420 := p419.lift 3
  have p421 := p420.lift 3
  have p422 := p421.lift 3
  have p423 := p422.lift 3
  have p424 := p423.lift 3
  have p425 := p424.lift 3
  have p426 := p425.lift 3
  have p427 := p426.lift 3
  have p428 := p427.lift 3
  have p429 := p327.sub p428 (by decide +kernel)
  refine p429.yes (m:=5265) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1053) rfl ?_
  refine Grid.next (n:=117) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def width (i k : ℕ) := i / 1000000^k % 1000000

def accept (c : Card) (move deep : ℕ) (B : Block 4) (i : ℕ) :=
  let w0 := if c.cnt=5 then 0 else width i 0
  let w1 := width i 1
  let w2 := width i 2
  let w3 := if c.cnt=5 then width i 3 else 0
  ferry c.pri c.quad0 c.cnt c.tilt0 c.priNext c.quadN c.fixed c.linear c.turn c.addD c.offset c.u1 c.u2 c.slopeG move c.facN c.rateN deep c.cube c.tiltN w0 w1 w2 w3 B

def Room (b : ℕ) (δ z T W : ℝ) :=
  0 ≤ z ∧ (b ≠ 5 → 0 ≤ roof b δ z T W) ∧ 0 ≤ top b z T W ∧
  0 ≤ start b δ z W ∧ (b=5 → 0 ≤ frame δ z W)

variable {δ z T W : ℝ}

lemma cost {b : ℕ} (h : Room b δ z T W) (i : ℕ) :
    0 ≤ spare (if b=5 then 0 else width i 0) (width i 1) (width i 2)
      (if b=5 then width i 3 else 0) b δ z T W := by
  obtain ⟨nz,p,q,r,s⟩ := h
  unfold spare
  by_cases e : b=5
  · have := s e
    rw [if_pos e,if_pos e,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have := p e
  rw [if_neg e,if_neg e,Nat.cast_zero,mul_zero,zero_mul]
  positivity

lemma use_grid (c : Card) (move deep : ℕ) {B : Block 4} (t : Tree 4)
    (ok : t.run (accept c move deep) B = true)
    (ins : Inside 100000 B ![W,δ,T,z]) (cond : Room c.cnt δ z T W) :
    0 ≤ delta c move deep δ z T W := by
  refine Tree.good (P:=fun u => Room c.cnt (u 1) (u 3) (u 2) (u 0) →
    0 ≤ delta c move deep (u 1) (u 3) (u 2) (u 0)) ?_ t ins ok cond
  intro u B i h r p
  let w0 := if c.cnt=5 then 0 else width i 0
  let w1 := width i 1
  let w2 := width i 2
  let w3 := if c.cnt=5 then width i 3 else 0
  have a := ferry_ok c.pri c.quad0 c.cnt c.tilt0 c.priNext c.quadN c.fixed c.linear c.turn c.addD c.offset c.u1 c.u2 c.slopeG move c.facN c.rateN deep c.cube c.tiltN w0 w1 w2 w3 u B h r
  exact (cost p i).trans (sub_nonneg.mp a)

def Good (c : Card) (δ z T W : ℝ) :=
  0 ≤ delta c 0 0 δ z T W ∧ 0 ≤ delta c 1 0 δ z T W ∧
  0 ≤ delta c 0 1 δ z T W ∧ 0 ≤ delta c 1 1 δ z T W

def card30 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,0,2000,1000,0,0,0,0,3350⟩
def box30 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,17300)]
def tree300 : Tree 4 :=
  (.leaf 0)
theorem pass300 : tree300.run (accept card30 0 0) box30 = true := by decide +kernel
def tree301 : Tree 4 :=
  (.leaf 0)
theorem pass301 : tree301.run (accept card30 1 0) box30 = true := by decide +kernel
def tree302 : Tree 4 :=
  (.leaf 0)
theorem pass302 : tree302.run (accept card30 0 1) box30 = true := by decide +kernel
def tree303 : Tree 4 :=
  (.leaf 0)
theorem pass303 : tree303.run (accept card30 1 1) box30 = true := by decide +kernel

theorem result30 (ins : Inside 100000 box30 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card30 δ z T W :=
  ⟨use_grid _ _ _ _ pass300 ins cond,
    use_grid _ _ _ _ pass301 ins cond,
    use_grid _ _ _ _ pass302 ins cond,
    use_grid _ _ _ _ pass303 ins cond⟩

def card31 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,305,2000,1710,0,0,0,0,3018⟩
def box31 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,17300)]
def tree310 : Tree 4 :=
  (.leaf 16572)
theorem pass310 : tree310.run (accept card31 0 0) box31 = true := by decide +kernel
def tree311 : Tree 4 :=
  (.leaf 18819)
theorem pass311 : tree311.run (accept card31 1 0) box31 = true := by decide +kernel
def tree312 : Tree 4 :=
  (.leaf 46566)
theorem pass312 : tree312.run (accept card31 0 1) box31 = true := by decide +kernel
def tree313 : Tree 4 :=
  (Bits.readTree 3 0x1a3e35813861840165a60002800655e800ac01061c600010021ca4)
theorem pass313 : tree313.run (accept card31 1 1) box31 = true := by decide +kernel

theorem result31 (ins : Inside 100000 box31 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card31 δ z T W :=
  ⟨use_grid _ _ _ _ pass310 ins cond,
    use_grid _ _ _ _ pass311 ins cond,
    use_grid _ _ _ _ pass312 ins cond,
    use_grid _ _ _ _ pass313 ins cond⟩

def card32 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,300,2000,1000,0,0,0,0,3222⟩
def box32 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree320 : Tree 4 :=
  (.leaf 0)
theorem pass320 : tree320.run (accept card32 0 0) box32 = true := by decide +kernel
def tree321 : Tree 4 :=
  (.leaf 0)
theorem pass321 : tree321.run (accept card32 1 0) box32 = true := by decide +kernel
def tree322 : Tree 4 :=
  (.leaf 0)
theorem pass322 : tree322.run (accept card32 0 1) box32 = true := by decide +kernel
def tree323 : Tree 4 :=
  (.leaf 0)
theorem pass323 : tree323.run (accept card32 1 1) box32 = true := by decide +kernel

theorem result32 (ins : Inside 100000 box32 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card32 δ z T W :=
  ⟨use_grid _ _ _ _ pass320 ins cond,
    use_grid _ _ _ _ pass321 ins cond,
    use_grid _ _ _ _ pass322 ins cond,
    use_grid _ _ _ _ pass323 ins cond⟩

def card33 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,300,1700,1720,0,235,2180,830,3222⟩
def box33 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,17300)]
def tree330 : Tree 4 :=
  (.leaf 12050)
theorem pass330 : tree330.run (accept card33 0 0) box33 = true := by decide +kernel
def tree331 : Tree 4 :=
  (.leaf 13101)
theorem pass331 : tree331.run (accept card33 1 0) box33 = true := by decide +kernel
def tree332 : Tree 4 :=
  (.leaf 44082)
theorem pass332 : tree332.run (accept card33 0 1) box33 = true := by decide +kernel
def tree333 : Tree 4 :=
  (Bits.readTree 1 0xb5cce10609ec900014002d824)
theorem pass333 : tree333.run (accept card33 1 1) box33 = true := by decide +kernel

theorem result33 (ins : Inside 100000 box33 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card33 δ z T W :=
  ⟨use_grid _ _ _ _ pass330 ins cond,
    use_grid _ _ _ _ pass331 ins cond,
    use_grid _ _ _ _ pass332 ins cond,
    use_grid _ _ _ _ pass333 ins cond⟩

def card40 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,450,2000,1000,0,0,0,0,3350⟩
def box40 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,20200)]
def tree400 : Tree 4 :=
  (.leaf 0)
theorem pass400 : tree400.run (accept card40 0 0) box40 = true := by decide +kernel
def tree401 : Tree 4 :=
  (Bits.readTree 2 0x1a1f0b8b801ada8fb2000000100830e300550027744)
theorem pass401 : tree401.run (accept card40 1 0) box40 = true := by decide +kernel
def tree402 : Tree 4 :=
  (.leaf 0)
theorem pass402 : tree402.run (accept card40 0 1) box40 = true := by decide +kernel
def tree403 : Tree 4 :=
  (Bits.readTree 2 0x58cfd589002b478cbf000000100830e300560027744)
theorem pass403 : tree403.run (accept card40 1 1) box40 = true := by decide +kernel

theorem result40 (ins : Inside 100000 box40 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card40 δ z T W :=
  ⟨use_grid _ _ _ _ pass400 ins cond,
    use_grid _ _ _ _ pass401 ins cond,
    use_grid _ _ _ _ pass402 ins cond,
    use_grid _ _ _ _ pass403 ins cond⟩

def card41 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,360,3720,1000,0,0,0,0,3018⟩
def box41 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,20200)]
def tree410 : Tree 4 :=
  (.leaf 0)
theorem pass410 : tree410.run (accept card41 0 0) box41 = true := by decide +kernel
def tree411 : Tree 4 :=
  (Bits.readTree 2 0x42732a660022ca5d4c000000100830e300560027744)
theorem pass411 : tree411.run (accept card41 1 0) box41 = true := by decide +kernel
def tree412 : Tree 4 :=
  (.leaf 0)
theorem pass412 : tree412.run (accept card41 0 1) box41 = true := by decide +kernel
def tree413 : Tree 4 :=
  (Bits.readTree 6 0x188135c5c0000008041871dfac620c8016ad41050009185613c0000148051e89cedb9dc900000a400765d0034c031254c00020027748000100830e301830027744)
theorem pass413 : tree413.run (accept card41 1 1) box41 = true := by decide +kernel

theorem result41 (ins : Inside 100000 box41 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card41 δ z T W :=
  ⟨use_grid _ _ _ _ pass410 ins cond,
    use_grid _ _ _ _ pass411 ins cond,
    use_grid _ _ _ _ pass412 ins cond,
    use_grid _ _ _ _ pass413 ins cond⟩

def card42 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,300,2000,1000,0,0,0,0,3222⟩
def box42 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree420 : Tree 4 :=
  (.leaf 0)
theorem pass420 : tree420.run (accept card42 0 0) box42 = true := by decide +kernel
def tree421 : Tree 4 :=
  (.leaf 0)
theorem pass421 : tree421.run (accept card42 1 0) box42 = true := by decide +kernel
def tree422 : Tree 4 :=
  (.leaf 0)
theorem pass422 : tree422.run (accept card42 0 1) box42 = true := by decide +kernel
def tree423 : Tree 4 :=
  (.leaf 0)
theorem pass423 : tree423.run (accept card42 1 1) box42 = true := by decide +kernel

theorem result42 (ins : Inside 100000 box42 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card42 δ z T W :=
  ⟨use_grid _ _ _ _ pass420 ins cond,
    use_grid _ _ _ _ pass421 ins cond,
    use_grid _ _ _ _ pass422 ins cond,
    use_grid _ _ _ _ pass423 ins cond⟩

def card43 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,430,3900,240,5000,182,2680,320,3222⟩
def box43 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,20200)]
def tree430 : Tree 4 :=
  (Bits.readTree 8 0x2fad99ca005a959ccb000094020c38ed4cae000044c2ae9f003293adb680105fb257400402cc6860166342003a0027f6400cc0147a260178003cbe8022201892a602cc004a9c900b31a180598d0800e8009fd9402cc68400020027f64009400c494601b8003cbe800010041873013500254e4016100830e3034600332c4)
theorem pass430 : tree430.run (accept card43 0 0) box43 = true := by decide +kernel
def tree431 : Tree 4 :=
  (Bits.readTree 4 0x1c262456c00ec7f22648180c80004c01061ceab195eb607e5c0002400830e600ca008214801ee01061c70103e60000000100830e3005500332c4)
theorem pass431 : tree431.run (accept card43 1 0) box43 = true := by decide +kernel
def tree432 : Tree 4 :=
  (.leaf 0)
theorem pass432 : tree432.run (accept card43 0 1) box43 = true := by decide +kernel
def tree433 : Tree 4 :=
  (Bits.readTree 4 0xe8184b4a0030f56d2100000a0020c38e56ad2f48019e4fd7c000005001892a798a08928000050004a9c8000100830e300fe00332c4)
theorem pass433 : tree433.run (accept card43 1 1) box43 = true := by decide +kernel

theorem result43 (ins : Inside 100000 box43 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card43 δ z T W :=
  ⟨use_grid _ _ _ _ pass430 ins cond,
    use_grid _ _ _ _ pass431 ins cond,
    use_grid _ _ _ _ pass432 ins cond,
    use_grid _ _ _ _ pass433 ins cond⟩

def card50 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,0,2000,1000,0,0,0,0,3350⟩
def box50 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,18400)]
def tree500 : Tree 4 :=
  (.leaf 30636000000)
theorem pass500 : tree500.run (accept card50 0 0) box50 = true := by decide +kernel
def tree501 : Tree 4 :=
  (.leaf 0)
theorem pass501 : tree501.run (accept card50 1 0) box50 = true := by decide +kernel
def tree502 : Tree 4 :=
  (.leaf 0)
theorem pass502 : tree502.run (accept card50 0 1) box50 = true := by decide +kernel
def tree503 : Tree 4 :=
  (.leaf 33948000000)
theorem pass503 : tree503.run (accept card50 1 1) box50 = true := by decide +kernel

theorem result50 (ins : Inside 100000 box50 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card50 δ z T W :=
  ⟨use_grid _ _ _ _ pass500 ins cond,
    use_grid _ _ _ _ pass501 ins cond,
    use_grid _ _ _ _ pass502 ins cond,
    use_grid _ _ _ _ pass503 ins cond⟩

def card51 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,360,2160,1000,0,0,0,0,3018⟩
def box51 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,18400)]
def tree510 : Tree 4 :=
  (Bits.readTree 3 0x2739c5a86f152acc5380136e89520585bba3c340093b2e676665ebbb454000028801af4200670041871d01b0898205a40c17c0025a1c96d497e75c14180000a20023f08000100830e300fb0023f04)
theorem pass510 : tree510.run (accept card51 0 0) box51 = true := by decide +kernel
def tree511 : Tree 4 :=
  (Bits.readTree 2 0x14965ca5800000100830e3a968163f0a6ca1fb11000000100830e300800023f04)
theorem pass511 : tree511.run (accept card51 1 0) box51 = true := by decide +kernel
def tree512 : Tree 4 :=
  (.leaf 0)
theorem pass512 : tree512.run (accept card51 0 1) box51 = true := by decide +kernel
def tree513 : Tree 4 :=
  (.leaf 345233000000071201000000)
theorem pass513 : tree513.run (accept card51 1 1) box51 = true := by decide +kernel

theorem result51 (ins : Inside 100000 box51 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card51 δ z T W :=
  ⟨use_grid _ _ _ _ pass510 ins cond,
    use_grid _ _ _ _ pass511 ins cond,
    use_grid _ _ _ _ pass512 ins cond,
    use_grid _ _ _ _ pass513 ins cond⟩

def card52 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,300,2000,1000,0,0,0,0,3222⟩
def box52 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree520 : Tree 4 :=
  (.leaf 89426000000013123000000)
theorem pass520 : tree520.run (accept card52 0 0) box52 = true := by decide +kernel
def tree521 : Tree 4 :=
  (.leaf 0)
theorem pass521 : tree521.run (accept card52 1 0) box52 = true := by decide +kernel
def tree522 : Tree 4 :=
  (.leaf 0)
theorem pass522 : tree522.run (accept card52 0 1) box52 = true := by decide +kernel
def tree523 : Tree 4 :=
  (.leaf 0)
theorem pass523 : tree523.run (accept card52 1 1) box52 = true := by decide +kernel

theorem result52 (ins : Inside 100000 box52 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card52 δ z T W :=
  ⟨use_grid _ _ _ _ pass520 ins cond,
    use_grid _ _ _ _ pass521 ins cond,
    use_grid _ _ _ _ pass522 ins cond,
    use_grid _ _ _ _ pass523 ins cond⟩

def card53 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,590,400,650,0,0,800,0,3222⟩
def box53 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,18400)]
def tree530 : Tree 4 :=
  (Bits.readTree 2 0x1ab9e5e1003c3db11359510c12d0000130020c38e8b637f90846d1e35000000100830e3007a002fa84)
theorem pass530 : tree530.run (accept card53 0 0) box53 = true := by decide +kernel
def tree531 : Tree 4 :=
  (Bits.readTree 1 0x46c8c7a4ff7c8013befbf51ef5d1594800004d002fa84)
theorem pass531 : tree531.run (accept card53 1 0) box53 = true := by decide +kernel
def tree532 : Tree 4 :=
  (.leaf 0)
theorem pass532 : tree532.run (accept card53 0 1) box53 = true := by decide +kernel
def tree533 : Tree 4 :=
  (.leaf 40279000000)
theorem pass533 : tree533.run (accept card53 1 1) box53 = true := by decide +kernel

theorem result53 (ins : Inside 100000 box53 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card53 δ z T W :=
  ⟨use_grid _ _ _ _ pass530 ins cond,
    use_grid _ _ _ _ pass531 ins cond,
    use_grid _ _ _ _ pass532 ins cond,
    use_grid _ _ _ _ pass533 ins cond⟩


end
end Forest.Silo.Ferry
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Forest.Silo
open Ivy (factor limit base)

variable {δ z q T E h Q H m L C : ℝ} {b : ℕ}

inductive Mode
  | free | near | small | far

def Mode.cost : Mode → ℝ
  | .free => 3.35
  | .near => 3.018
  | _ => 3.222
def Mode.fits (z : ℝ) : Mode → Prop
  | .small => z ≤ 0.06
  | .far => 0.06 ≤ z
  | _ => True

def weight (b : ℕ) (z : ℝ) :=
  if b=3 then 1.6+1.65*z else if b=4 then 2.2+3*z else 2.25+7.55*z

def band (b : ℕ) := min b 5

def grad (b : ℕ) : ℝ := if b=3 then 3.24 else if b=4 then 5.08 else 6.35
def floor (b : ℕ) (δ z T : ℝ) := z*((band b:ℝ)+δ*(grad b*z+2*T))

def fixedFee (b : ℕ) (δ z T : ℝ) :=
  if b=3 then 0.3-0.3*z+0.72*T else if b=4 then 0.43+1.9*z-0.76*T+5*δ
  else 0.59-1.6*z-0.35*T
def coefficient (b : ℕ) (z T : ℝ) :=
  if b=3 then 0.235+2.18*z+0.83*T else if b=4 then 0.182+2.68*z+0.32*T
  else 0.8*z
def high (b : ℕ) (δ z T Q : ℝ) :=
  z*fixedFee b δ z T+coefficient b z T*(Q-(band b:ℝ)*z)
def Mode.fee (b : ℕ) (δ z T Q : ℝ) : Mode → ℝ
  | .free => if b=4 then 0.45*z else 0
  | .near => z*base b z T
  | .small => z*0.3
  | .far => high b δ z T Q

variable (v : Board δ H m T z Q b)
include v

lemma value_bound : (band b:ℝ)*z ≤ Q := by
  have l : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  exact (mul_le_mul_of_nonneg_right l v.pz.le).trans v.az

lemma grad_bound : grad b*z+2*T ≤ phi b δ Q T := by
  have g : grad b*z ≤ fare b*Q := by
    have tr := v.three
    by_cases u : b ≤ 4
    · interval_cases b <;> norm_num [grad,fare] <;>
        have := v.az <;> norm_num at this <;> linarith only [this]
    have l := value_bound v
    simp only [band,min_eq_right (show 5 ≤ b by omega),Nat.cast_ofNat] at l
    norm_num [grad,fare,show b ≠ 3 by omega,show b ≠ 4 by omega,
      show ¬ b ≤ 1 by omega,show b ≠ 2 by omega]
    linarith only [l]
  have q : fare b ≤ unit b Q T := by
    unfold unit
    linarith only [mul_nonneg (prices b).2.2.1 v.nq,mul_nonneg (prices b).2.2.2.2.1 v.nt]
  unfold phi
  linarith only [g,mul_le_mul_of_nonneg_right q v.nq,mul_nonneg v.pd.le v.nt,sq_nonneg T]

lemma bottom : H+((b:ℝ)-band b)*z+floor b δ z T ≤ Q := by
  unfold floor
  linarith only [v.pay,mul_le_mul_of_nonneg_left (grad_bound v) (mul_nonneg v.pd.le v.pz.le)]

lemma floor_le : floor b δ z T ≤ Q := by
  have l : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  linarith only [bottom v,v.nh,mul_nonneg (sub_nonneg.mpr l) v.pz.le]

lemma high_range : 0 ≤ high b δ z T Q ∧ high b δ z T Q ≤ 2 := by
  have n : 0 ≤ fixedFee b δ z T ∧ fixedFee b δ z T ≤ 1.2 := by
    unfold fixedFee
    split_ifs <;> constructor <;> linarith only [v.nt,v.ut,v.pz,v.uz,v.ld,v.ud]
  have c : 0 ≤ coefficient b z T ∧ coefficient b z T ≤ 1.3 := by
    unfold coefficient
    split_ifs <;> constructor <;> linarith only [v.nt,v.ut,v.pz,v.uz]
  have p := sub_nonneg.mpr (value_bound v)
  have u : Q-(band b:ℝ)*z ≤ 0.917 := by
    linarith only [v.uq,mul_nonneg (Nat.cast_nonneg (band b) : (0:ℝ) ≤ _) v.pz.le]
  unfold high
  exact ⟨add_nonneg (mul_nonneg v.pz.le n.1) (mul_nonneg c.1 p),
    by linarith only [mul_le_mul v.uz n.2 n.1 (by norm_num),mul_le_mul c.2 u p (by norm_num)]⟩


lemma gRange : 0 ≤ factor b δ z T ∧ factor b δ z T ≤ 4.2 := by
  refine ⟨(Ivy.positive v).2.1.le,?_⟩
  unfold factor
  split <;> linarith only [v.ut,v.ud,v.uz]

lemma nRange : 0 ≤ weight b z ∧ weight b z ≤ 3.8 := by
  unfold weight
  split_ifs <;> constructor <;> linarith only [v.pz,v.uz]

lemma feeRange (i : Mode) : 0 ≤ i.fee b δ z T Q ∧ i.fee b δ z T Q ≤ 2 := by
  cases i with
  | free =>
    simp only [Mode.fee]
    split <;> constructor <;> linarith only [v.uz,v.pz]
  | near =>
    have u : base b z T ≤ 1 := by
      unfold base
      split_ifs <;> linarith only [v.uz,v.ut]
    exact ⟨mul_nonneg v.pz.le (Ivy.positive v).2.2.2.le,
      by simp only [Mode.fee];linarith only [mul_le_mul_of_nonneg_left u v.pz.le,v.uz]⟩
  | small => simp only [Mode.fee];constructor <;> linarith only [v.pz,v.uz]
  | far => exact high_range v

lemma rate (i : Mode) :
    Rate (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  exact ⟨(feeRange v i).1,(feeRange v i).2,(gRange v).1,(gRange v).2,
    (nRange v).1,(nRange v).2,by cases i <;> norm_num [Mode.cost],
    by cases i <;> norm_num [Mode.cost]⟩

lemma zlarge (hb : 5 ≤ b) : z ≤ 0.184 := by
  have h := value_bound v
  simp only [band,min_eq_right hb,Nat.cast_ofNat] at h
  linarith only [v.uq,h]

lemma four (hz : 0.188 < z) : b=4 := by
  have n : b < 5 := by by_contra! n; linarith only [hz,zlarge v n]
  have l := v.three
  interval_cases b
  · linarith only [hz,Ivy.small v]
  rfl

def maxPay (δ z : ℝ) := if z ≤ 0.188 then z else z-0.45*δ*z

lemma maxPay_range : 0 ≤ maxPay δ z ∧ maxPay δ z ≤ z := by
  unfold maxPay
  split
  · exact ⟨v.pz.le, le_rfl⟩
  constructor <;> linarith only [mul_nonneg v.pd.le v.pz.le,mul_le_mul_of_nonneg_right v.ud v.pz.le,v.pz]

lemma enough (i : Mode) (h : i.fits z) :
    z ≤ maxPay δ z+δ*i.fee b δ z T Q := by
  unfold maxPay
  split
  · exact le_add_of_nonneg_right (mul_nonneg v.pd.le (feeRange v i).1)
  next n =>
    have l := lt_of_not_ge n
    have e : b=4 := four v l
    subst b
    have f : 0.45*z ≤ i.fee 4 δ z T Q := by
      cases i with
      | free => norm_num [Mode.fee]
      | near =>
        norm_num [Mode.fee,base]
        linarith only [mul_le_mul_of_nonneg_left l.le v.pz.le,v.pz]
      | small => exact False.elim (by simp only [Mode.fits] at h;linarith only [h,l])
      | far =>
        have g : 0.45 ≤ fixedFee 4 δ z T := by
          norm_num [fixedFee]
          linarith only [l,v.ut,v.ld]
        have z1 : 0 ≤ coefficient 4 z T := by
          norm_num [coefficient]
          linarith only [v.pz,v.nt]
        simp only [Mode.fee,high]
        linarith only [mul_le_mul_of_nonneg_left g v.pz.le,
          mul_nonneg z1 (sub_nonneg.mpr (value_bound v))]
    linarith only [mul_le_mul_of_nonneg_left f v.pd.le]

lemma safe_budget (nq : 0 ≤ q) (uq : q ≤ maxPay δ z) (i : Mode) :
    1.53*q ≤ z+q+0.85*z^2-i.cost*q^2 := by
  have k : i.cost*q^2 ≤ 3.35*q^2 := mul_le_mul_of_nonneg_right (rate v i).uc (sq_nonneg q)
  unfold maxPay at uq
  split at uq
  next sz => linarith only [k,uq,pow_le_pow_left₀ nq uq 2,mul_le_mul_of_nonneg_left sz v.pz.le]
  have l : q ≤ 0.9805*z := by
    linarith only [uq,v.pz,mul_le_mul_of_nonneg_right v.ld v.pz.le]
  linarith only [k,l,pow_le_pow_left₀ nq l 2,mul_le_mul_of_nonneg_left v.uz v.pz.le,v.pz]

end Forest.Silo

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Forest.Silo.Ferry
open Bits (Inside)
open Ivy (base factor)

variable {b : ℕ} {δ z T W Q H m L G N C : ℝ} {c : Card}

structure Match (c : Card) (b : ℕ) (δ z T W Q L G N C : ℝ) : Prop where
  eq : (c.cnt:ℝ)*z+W=Q
  p : 0.001*c.pri=fare b
  w : 0.001*c.quad0=quad b
  t : 0.001*c.tilt0=tilt b
  p' : 0.001*c.priNext=fare (b-1)
  w' : 0.001*c.quadN=quad (b-1)
  t' : 0.001*c.tiltN=tilt (b-1)
  price : amount c δ z T W=L
  factor : 2+1.04*δ+T+0.001*c.slopeG*z=G
  weight : 0.001*c.facN+0.001*c.rateN*z=N
  cost : 0.001*c.cube=C

lemma Match.read (p : Match c b δ z T W Q L G N C)
    {i j : ℕ} (h : 0 ≤ delta c i j δ z T W) :
    Out b δ z T Q L G N C ((i:ℝ)*T) ((j:ℝ)*cut Q z) := by
  have u : (j:ℝ)*0.5*(Q-z-0.85*z*z)=(j:ℝ)*cut Q z := by unfold cut; ring
  have f (x : ℝ) : x-0.85*z*z=x-0.85*z^2 := by ring
  have g (x : ℝ) : C*x*x=C*x^2 := by ring
  simp only [delta,p.eq,p.p,p.w,p.t,p.p',p.w',p.t',p.price,p.factor,p.weight,p.cost,u,g] at h
  have e (x y : ℝ) : x-y-0.85*z*z=x-y-0.85*z^2 := f _
  simp only [e] at h
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp h)

lemma Match.ends (p : Match c b δ z T W Q L G N C)
    (h : Good c δ z T W) : Ends b δ z T Q L G N C := by
  obtain ⟨u,r,t,s⟩ := h
  exact ⟨by simpa using p.read u,by simpa using p.read r,
    by simpa using p.read t,by simpa using p.read s⟩


def excess (b : ℕ) (Q z : ℝ) := Q-(band b:ℝ)*z

def sheet (a : ℕ) (i : Mode) : Bits.Block 4 :=
  ![(0,91700),(4347,5883),(0,67100),
    (match i with | .far => 6000 | _ => 0,
     match i with | .small => 6000 | _ => if a=3 then 17300 else if a=4 then 20200 else 18400)]

variable (v : Board δ H m T z Q b)
include v

lemma room : Room (band b) δ z T (excess b Q z) := by
  unfold Room roof top start frame excess
  refine ⟨v.pz.le,?_,by linarith only [v.top],by linarith only [v.start],?_⟩
  · intro h
    have g : band b=b := by unfold band at *;omega
    rw [g]
    linarith only [v.roof]
  intro y
  have g : 5 ≤ b := by unfold band at y;omega
  have f := floor_le v
  simp only [Silo.floor,grad,ite_eq_right (show b ≠ 3 by omega),
    ite_eq_right (show b ≠ 4 by omega),y] at f
  rw [y]
  linarith only [f,mul_nonneg (mul_nonneg v.pd.le v.nt) v.pz.le]

lemma inside (i : Mode) (h : i.fits z) :
    Inside 100000 (sheet (band b) i) ![excess b Q z,δ,T,z] := by
  have l : 0 ≤ excess b Q z := sub_nonneg.mpr (value_bound v)
  have r : excess b Q z ≤ 0.917 := by
    unfold excess
    linarith only [v.uq,mul_nonneg (Nat.cast_nonneg (band b) : (0:ℝ) ≤ _) v.pz.le]
  have a : band b=3 → z ≤ 0.173 := by
    intro g
    have q : b=3 := by unfold band at g;omega
    subst b
    exact Ivy.small v
  have u : band b ≠ 3 → band b ≠ 4 → z ≤ 0.184 := by
    intro m n
    apply zlarge v
    have := v.three
    unfold band at m n
    omega
  intro j
  fin_cases j <;> norm_num [sheet]
  · constructor <;> linarith only [l,r]
  · constructor <;> linarith only [v.ld,v.ud]
  · constructor <;> linarith only [v.nt,v.ut]
  have us : band b = 3 ∨ band b = 4 ∨ (band b ≠ 3 ∧ band b ≠ 4) := by omega
  rcases us with e|e|⟨e,f⟩
  · cases i <;> norm_num [Mode.fits,e] at h ⊢ <;>
      constructor <;> linarith only [h,v.pz,a e]
  · cases i <;> norm_num [Mode.fits,e] at h ⊢ <;>
      constructor <;> linarith only [h,v.pz,v.uz]
  cases i <;> norm_num [Mode.fits,e,f] at h ⊢ <;>
    constructor <;> linarith only [h,v.pz,u e f]


omit v in
lemma three (v : Board δ H m T z Q 3) (i : Mode) (h : i.fits z) :
    Ends 3 δ z T Q (i.fee 3 δ z T Q) (factor 3 δ z T) (weight 3 z) i.cost := by
  have a := inside v i h
  have p := room v
  cases i
  · refine Match.ends ?_ (result30 a p)
    constructor <;>
      norm_num [card30,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result31 a p)
    constructor <;>
      norm_num [card31,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result32 a p)
    constructor <;>
      norm_num [card32,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result33 a p)
    constructor <;>
      norm_num [card33,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    left
    ring


omit v in
lemma four (v : Board δ H m T z Q 4) (i : Mode) (h : i.fits z) :
    Ends 4 δ z T Q (i.fee 4 δ z T Q) (factor 4 δ z T) (weight 4 z) i.cost := by
  have a := inside v i h
  have p := room v
  cases i
  · refine Match.ends ?_ (result40 a p)
    constructor <;>
      norm_num [card40,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    ring
  · refine Match.ends ?_ (result41 a p)
    constructor <;>
      norm_num [card41,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result42 a p)
    constructor <;>
      norm_num [card42,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result43 a p)
    constructor <;>
      norm_num [card43,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    left
    ring


omit v in
lemma many (v : Board δ H m T z Q b) (h5 : 5 ≤ b) (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  have a := inside v i h
  have p := room v
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  have h2 : ¬ b ≤ 2 := by omega
  have h1 : ¬ b ≤ 1 := by omega
  have l2 : b ≠ 2 := by omega
  have m2 : b-1 ≠ 2 := by omega
  have k3 : b-1 ≠ 3 := by omega
  have k2 : ¬ b-1 ≤ 2 := by omega
  have k1 : ¬ b-1 ≤ 1 := by omega
  have g : band b=5 := min_eq_right h5
  rw [g] at a p
  cases i
  · refine Match.ends ?_ (result50 a p)
    constructor <;>
      norm_num [card50,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
  · refine Match.ends ?_ (result51 a p)
    constructor <;>
      norm_num [card51,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
  · refine Match.ends ?_ (result52 a p)
    constructor <;>
      norm_num [card52,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
  · refine Match.ends ?_ (result53 a p)
    constructor <;>
      norm_num [card53,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
    left
    ring

theorem ready (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  by_cases q : 5 ≤ b
  · exact many v q i h
  have := v.three
  have m : b=3 ∨ b=4 := by omega
  rcases m with rfl|rfl
  · exact three v i h
  exact four v i h

end Forest.Silo.Ferry

end
end Packet617

end Bounty
