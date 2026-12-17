import Erdos617.Replacement

/-! The range from 1,000 onward and further estimates. -/

namespace Bounty

/- V. The induction and the initial step for r at least one thousand -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Upper
def phi (A T : ℝ) := 1.404*A + 0.294*A^2 + (2.64+0.72*A)*T

namespace Phi

variable {a b m D T A T' A' q z Δ : ℝ}

lemma start (na : 0 ≤ A) (nt : 0 ≤ T) :
    2.64*T ≤ phi A T := by
  unfold phi
  linarith only [na,sq_nonneg A,mul_nonneg na nt]

lemma nonneg (na : 0 ≤ A) (nt : 0 ≤ T) : 0 ≤ phi A T :=
  (by positivity : 0 ≤ 2.64*T).trans (start na nt)

lemma cap (na : 0 ≤ A) (nt : 0 ≤ T) (u : A+1.914*T ≤ 1) :
    phi A T ≤ 1.698 := by
  unfold phi
  have ua : A ≤ 1 := by linarith
  linarith only [u,mul_le_mul_of_nonneg_left u na,nt,mul_le_mul_of_nonneg_right ua nt]

lemma range (na : 0 ≤ A) (u : A + 1.914*T ≤ 1) : T ≤ 0.523 := by linarith

lemma move (nb : 0 ≤ A') (nt : 0 ≤ T) (nq : 0 ≤ q) (nd : 0 ≤ Δ)
    (a : A'+1.914*q ≤ A) (b : T' ≤ T+q-Δ) :
    phi A' T' + (2.64*Δ+Loss.fee A T*q) ≤ phi A T := by
  have u : A' ≤ A := by linarith
  have n := nb.trans u
  unfold phi Loss.fee
  linarith only [a,b,mul_le_mul_of_nonneg_left a (add_nonneg n nb),
    mul_le_mul_of_nonneg_left a nt,mul_le_mul_of_nonneg_left b nb,
    mul_le_mul_of_nonneg_right u nq,nq,mul_nonneg nt nq,mul_nonneg n nq,mul_nonneg nb nd]

lemma mono (nb : 0 ≤ A') (nt : 0 ≤ T) (a : A' ≤ A) (b : T' ≤ T) :
    phi A' T' ≤ phi A T := by
  simpa using move (q:=0) (Δ:=0) nb nt le_rfl le_rfl (by simpa) (by simpa)


lemma zcap (pd : 0 < δ) (ud : δ ≤ 0.001) (bm : 2 ≤ b) (ge : b ≤ m)
    (mu : m ≤ b+2*δ) (up : A ≤ 1) (u : T ≤ 0.523) (nt : 0 ≤ T)
    (pz : 0 < z) (av : m*(1+z) ≤ A+2*m-b)
    (test : m*(1+z) ≤ (1-δ)*m+δ*(m+T)^2) :
    z ≤ 0.032 ∧ z^2 ≤ δ*(A+0.008) := by
  have pm : 0 < m := by linarith
  have h : b*z ≤ A+2*δ := by
    linarith only [av,mu,mul_le_mul_of_nonneg_right ge pz.le]
  have i : z ≤ δ*(b+0.185) := by
    have t : T^2 ≤ 0.137*m := by
      linarith only [bm,ge,pow_le_pow_left₀ nt u 2]
    apply le_of_mul_le_mul_left _ pm
    linarith only [test,mul_le_mul_of_nonneg_left t pd.le,
      mul_le_mul_of_nonneg_left (by linarith only [ud,mu,u] : m+2*T+0.137 ≤ b+1.185)
        (mul_nonneg pd.le pm.le)]
  have k : z^2 ≤ δ*(A+2*δ+0.185*z) := by
    linarith only [mul_le_mul_of_nonneg_left h pd.le,mul_le_mul_of_nonneg_left i pz.le]
  have j : z ≤ 0.032 := by
    by_contra! e
    linarith only [k,pd,ud,mul_le_mul_of_nonneg_left up pd.le,
      mul_le_mul_of_nonneg_right ud pd.le,mul_le_mul_of_nonneg_right ud pz.le,
      mul_le_mul_of_nonneg_right e.le pz.le,e]
  exact ⟨j,k.trans (mul_le_mul_of_nonneg_left (by linarith only [j,ud]) pd.le)⟩

end Phi

variable {q z m : ℝ}

lemma bounded (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (pd : 0 < δ) (ud : δ ≤ 0.001) (ba : 2 ≤ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2*δ)
    (range : energy G X w a+1.914*lengthCost X w l ≤ 1) (pz : 0 < z) :
    z ≤ 0.032 ∧ z^2 ≤ δ*(energy G X w a + 0.008) := by
  have n := len_nonneg h.pos.nn h.len
  exact Phi.zcap pd ud (by exact_mod_cast ba) ge up (by linarith only [n,range])
    (Phi.range (h.energy_nn (by omega)) range) n pz
      (by unfold energy; linarith only [h.avg mi]) ((h.avg mi).trans h.test)


def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a + 1.914*lengthCost X w l ≤ 1

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X, w i) ≤ (a:ℝ) + δ*phi (energy G X w a) (lengthCost X w l)

lemma reduce (h : System G X w l δ a) (pa : 0 < a) (pd : 0 < δ) (ud : δ ≤ 1)
    (ok : Safe G X w l a)
    (bound : ∀ v, System G X v l δ a → Safe G X v l a → (a:ℝ) < ∑ i ∈ X, v i →
       (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X, w i) (a:ℝ) with sm|big
  · exact sm.trans (le_add_of_nonneg_right (mul_nonneg pd.le (Phi.nonneg (h.energy_nn pa) nn)))
  rcases le_or_gt (∑ i ∈ X, w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h ok big sm
  obtain ⟨v,d,e,y,t⟩ := h.trim pa ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d s (by rw [e]; linarith) e.le
  have c := Phi.cap (d.energy_nn pa) (len_nonneg d.pos.nn d.len) s
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]


lemma first (h : System G X w l δ 1) (pd : 0 < δ) (ud : δ ≤ 0.001)
    (ok : Safe G X w l 1) : Target G X w l δ 1 := by
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have up := Phi.range n ok
  have j := mul_le_mul_of_nonneg_left (Phi.start n nt) pd.le
  unfold Target
  rw [Nat.cast_one]
  rcases le_or_gt (∑ i ∈ X, w i) 1 with small|large
  · linarith only [small,j,mul_nonneg pd.le nt]
  have g := h.test
  rw [sq_full h.clique] at g
  have pm : 0 < ∑ i ∈ X, w i := by linarith only [large]
  apply le_of_mul_le_mul_left _ (mul_pos (by linarith only [ud] : 0 < 1-δ) pm)
  have l := mul_nonneg pd.le nt
  linarith only [g,mul_le_mul_of_nonneg_left j
      (mul_nonneg (by linarith only [ud] : 0 ≤ 1-δ) pm.le),
    mul_le_mul_of_nonneg_left up l,mul_le_mul_of_nonneg_left large.le l,l,
    mul_le_mul_of_nonneg_right ud (mul_nonneg l pm.le)]

theorem arranged [Fintype W] (h : System G X w l δ (a+1)) (v : D.Pattern G Y C w δ)
    (sub : Y ⊆ X) (n : (∑ i ∈ Y, w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    ∃ R, Arcs.Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        2*D.total+z^2-11/3*D.total^2 ≤ energy G X w (a+1) := by
  obtain ⟨R,er,s⟩ := v.save_order
  have k := v.ordered_drop sub h.pos.nn a n (R:=R) s
  have t : 0 ≤ D.margin Y w (Arcs.surplus G X w z) :=
    v.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  exact ⟨R,er,by linarith only [k,t,v.recovery']⟩

lemma speed [Fintype W] (h : System G X w l δ (a+1)) (v : D.Pattern G Y C w δ)
    (sub : Y ⊆ X) (n : (∑ i ∈ Y, w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (q : D.total ≤ max z 0) (b : 0 < z → z ≤ 0.032) :
    ∃ R, Arcs.Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        1.914*D.total ≤ energy G X w (a+1) := by
  obtain ⟨R,e,k⟩ := arranged h v sub n mi
  refine ⟨R,e,?_⟩
  rcases le_or_gt z 0 with m|m
  · rw [max_eq_right m] at q
    linarith only [q,v.total_nn,k,sq_nonneg z,mul_le_mul_of_nonneg_left q v.total_nn]
  rw [max_eq_left m.le] at q
  linarith only [k,pow_le_pow_left₀ v.total_nn q 2,mul_le_mul_of_nonneg_left
    (q.trans (b m)) v.total_nn,v.total_nn]

variable {R : W → W → Prop}

lemma maintain (h : System G X w l δ (a+1)) (v : D.Valid G Y w δ) (sub : Y ⊆ X)
    (ok : Safe G X w l (a+1))
    (save : energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      1.914 * D.total ≤ energy G X w (a+1)) :
    Safe (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) a := by
  unfold Safe at *
  rw [v.new_length sub]
  linarith only [save,ok,v.defect_nn (fun i hi => h.len _ (sub hi))]

lemma lift (h : System G X w l δ (a+1)) (v : D.Valid G (row G X x) w δ)
    (hx : x ∈ X) (pa : 0 < a) (pd : 0 < δ)
    (n : (∑ i ∈ row G X x, w i) = 1+z)
    (save : energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a +
      1.914 * D.total ≤ energy G X w (a+1))
    (price : z-D.total ≤ δ*(2.64*D.defect (row G X x) w l +
      Loss.fee (energy G X w (a+1)) (lengthCost X w l)*D.total))
    (er : Arcs.Early R)
    (tail : Target (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a) :
    Target G X w l δ (a+1) := by
  have sub := row_sub G X x
  have t := v.ordered_step h hx er
  have y := Phi.move (t.energy_nn pa) (len_nonneg h.pos.nn h.len)
    v.total_nn (v.defect_nn (fun i hi => h.len _ (sub hi))) save (v.new_length sub w l).le
  unfold Target at *
  rw [Arcs.new_total D sub,n] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,price,mul_le_mul_of_nonneg_left y pd.le]

theorem target [Fintype V] (h : System G X w l δ a) (pa : 0 < a) (pd : 0 < δ) (ud : δ ≤ 0.001)
    (ok : Safe G X w l a) : Target G X w l δ a := by
  induction a generalizing V with
  | zero => omega
  | succ a ih =>
    by_cases e : a = 0
    · subst a; exact first h pd ud ok
    have u : 0 < a := by omega
    apply reduce h pa pd (by linarith) ok
    intro v t safe gt up
    have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
    obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
    have sub := row_sub G X x
    have nn := t.energy_nn pa
    have cap := bounded t mi pd ud (by omega) gt.le up safe
    obtain ⟨W,fw,D,C,v,q,price⟩ := Loss.ordinary (t.pal.subset sub) (t.pos.mono sub)
      (fun i hi => t.len i (sub hi)) pd ud n (len_mono t.pos.nn t.len sub)
      (len_nonneg t.pos.nn t.len) nn safe cap
    obtain ⟨R,er,s⟩ := speed t v sub n mi q (fun h => (cap h).1)
    exact lift t v.toValid hx u pd n s price er
      (ih (v.ordered_step t hx er) u (maintain t v.toValid sub safe s))


theorem launch [Fintype V] [Fintype W] (h : System G X w l δ (a+1)) (pa : 0 < a)
    (pd : 0 < δ) (ud : δ ≤ 0.001)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X, w i) = ((a+1:ℕ):ℝ) + δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x, w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (pz : 0 < z) (uz : z ≤ 0.032)
    (v : D.Pattern G (row G X x) C w δ) (gain : D.total = z+0.7*δ) : False := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := arranged h v sub n mi
  have t := v.ordered_step h hx er
  have u : Safe (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) a := by
    rw [Safe,v.new_length sub,lt]
    rw [gain] at s ⊢
    linarith only [s,en,mul_le_mul_of_nonneg_left ud pd.le,
      mul_le_mul_of_nonneg_left uz pz.le,mul_le_mul_of_nonneg_left uz pd.le,pd,pz,
      v.defect_nn (fun i hi => h.len _ (sub hi))]
  have b := target t pa pd ud u
  have c := Phi.cap (t.energy_nn pa) (len_nonneg t.pos.nn t.len) u
  unfold Target at b
  rw [D.new_total sub,size,n,gain,Nat.cast_add,Nat.cast_one] at b
  linarith only [b,pd,mul_le_mul_of_nonneg_left c pd.le]

open Local617

theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 1000 ≤ r) : False := by
  have lo := M.lo
  have rp : (1000:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ud : δ ≤ 0.001 := (div_le_iff₀ pr).mpr (by linarith)
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨h,size,L,en⟩ := initial M rate
  obtain ⟨x,hx,Z,loz,s,mi,gap,_,_,f,g⟩ := M.first (by omega)
  rw [← fromGraph_row K hx] at s
  let z : ℝ := Z*δ
  have pz : 0 < z := mul_pos (by exact_mod_cast loz) pd
  have uz : z ≤ 0.032 := by
    have u : (Z:ℝ)^2 ≤ r := by exact_mod_cast (by nlinarith only [gap] : Z^2 ≤ r)
    have b : z^2 ≤ δ := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg δ),congrArg (· * δ) rate]
    by_contra! e
    linarith only [b,ud,pow_le_pow_left₀ (by norm_num) e.le 2]
  have n : (∑ _i ∈ row (fromGraph K) X x, δ) = 1+z := by
    rw [sum_const,nsmul_eq_mul,s,Nat.cast_add,add_mul,rate]
  have min : ∀ i ∈ X, 1+z ≤ load (fromGraph K) X (fun _ => δ) i := by
    intro i hi
    rw [← row_sum,fromGraph_row K hi,sum_const,nsmul_eq_mul,block_card]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mi i hi)) pd.le
    rw [Nat.cast_add,add_mul,rate] at l
    exact l
  obtain ⟨D,C,v,k⟩ := Launch.seek M rate pd ud (row_sub _ _ _) s loz gap f g
  exact launch h (by omega) pd ud en L size hx n min pz uz v (by unfold z; linarith only [k])

theorem thousand (r : ℕ) (hr : 1000 ≤ r) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr

end Upper

end
end Packet617

/- Refinements of the weighted argument -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Strong

variable {c k z T Q F b : ℝ} {h s : V → ℝ}

/-- Local test using the full weight on a clique, with a chosen fraction elsewhere. -/
structure Sample (G : Web V) (Y C : Finset V) (w l h : V → ℝ) (c k T : ℝ) : Prop where
  pos : Positive Y w
  len : ∀ i ∈ Y, 1 ≤ l i
  sub : C ⊆ Y
  cl : Full G C
  mass : (∑ i ∈ C, w i) = c
  other : (∑ i ∈ Y\C, w i) = k
  low : Nonneg (Y\C) h
  high : ∀ i ∈ Y\C, h i ≤ 1
  up : lengthCost Y w l ≤ T

def weighted (w h : V → ℝ) (x : V) := w x * h x
def probe (C : Finset V) (w h : V → ℝ) (x : V) :=
  if x ∈ C then w x else weighted w h x

def fee (G : Web V) (Y C : Finset V) (w h : V → ℝ) :=
  ∑ i ∈ Y\C, weighted w h i * holes G C w i

namespace Sample

lemma inside (i : V) (hi : i ∈ C) : probe C w h i = w i := ite_eq_left hi
lemma outside (i : V) (hi : i ∈ Y\C) : probe C w h i = weighted w h i :=
  ite_eq_right (mem_sdiff.mp hi).2

variable (m : Sample G Y C w l h c k T)
include m

lemma wn : Nonneg (Y\C) (weighted w h) :=
  fun i hi => mul_nonneg (m.pos.nn i (mem_sdiff.mp hi).1) (m.low i hi)

lemma pn : Nonneg Y (probe C w h) := by
  intro i hi
  by_cases g : i ∈ C
  · rw [inside _ g]; exact m.pos.nn _ hi
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact m.wn i t

lemma pu (i : V) (hi : i ∈ Y) : probe C w h i ≤ w i := by
  by_cases g : i ∈ C
  · rw [inside _ g]
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact mul_le_of_le_one_right (m.pos.nn i hi) (m.high _ t)

lemma weight : (∑ i ∈ Y, l i * probe C w h i) =
    c + (∑ i ∈ Y\C, weighted w h i) + lengthCost C w l + extra (Y\C) w l h := by
  have a : (∑ i ∈ C, l i * probe C w h i) = c + lengthCost C w l := by
    rw [← m.mass,lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [inside _ hi]; ring
  have b : (∑ i ∈ Y\C, l i * probe C w h i) =
      (∑ i ∈ Y\C, weighted w h i) + extra (Y\C) w l h := by
    rw [extra,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [outside _ hi]; unfold weighted; ring
  rw [← sum_sdiff m.sub,a,b]
  ring

lemma norm : normCost Y w (probe C w h) = c + ∑ i ∈ Y\C, w i*(h i)^2 := by
  rw [normCost,← sum_sdiff m.sub,add_comm,← m.mass]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [inside _ hi]; have := m.pos i (m.sub hi); field_simp
  · refine sum_congr rfl fun i hi => ?_
    rw [outside _ hi]; unfold weighted; have := m.pos i (mem_sdiff.mp hi).1; field_simp

lemma form : sq G Y (probe C w h) =
    sq G (Y\C) (weighted w h) + 2*(c * (∑ i ∈ Y\C, weighted w h i) - fee G Y C w h) + c^2 := by
  rw [sq_split G m.sub,sq_full m.cl,sum_congr rfl (inside (w:=w) (h:=h) (C:=C)),m.mass]
  rw [sq,sq,rect_sym G C,Arcs.rect_eq_of_agree G
      (outside (w:=w) (h:=h) (C:=C) (Y:=Y)) (outside (w:=w) (h:=h) (C:=C) (Y:=Y)),
    Arcs.rect_eq_of_agree G (outside (w:=w) (h:=h) (C:=C) (Y:=Y))
      (inside (w:=w) (h:=h) (C:=C)),rect_load G (Y\C) C,mul_sum _ _ c,fee,← sum_sub_distrib]
  congr 3
  refine sum_congr rfl fun i hi => ?_
  rw [show load G C w i = c - holes G C w i by linarith only [holes_add G C w i,m.mass]]
  ring


lemma bounds : (∑ i ∈ Y\C, weighted w h i) ≤ k ∧
    0 ≤ lengthCost C w l ∧ 0 ≤ extra (Y\C) w l h ∧
    lengthCost C w l + extra (Y\C) w l h ≤ T ∧
    (∑ i ∈ Y\C, weighted w h i)^2 ≤ k * ∑ i ∈ Y\C, w i * (h i)^2 := by
  have p := m.pos.mono (sdiff_subset (s:=Y) (t:=C))
  have a (i : V) (hi : i ∈ Y\C) : 0 ≤ w i*(l i-1) :=
    mul_nonneg (p.nn _ hi) (sub_nonneg.mpr (m.len _ (mem_sdiff.mp hi).1))
  refine ⟨?_,len_nonneg (m.pos.nn.mono m.sub) (fun _ hi => m.len _ (m.sub hi)),
    sum_nonneg fun i hi => mul_nonneg (a i hi) (m.low _ hi),?_,?_⟩
  · rw [← m.other]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (p.nn _ hi) (m.high _ hi)
  · apply le_trans _ m.up
    have u : lengthCost Y w l = lengthCost C w l + lengthCost (Y\C) w l := by
      rw [add_comm]; exact (sum_sdiff m.sub).symm
    rw [u]
    exact add_le_add le_rfl (sum_le_sum fun i hi => mul_le_of_le_one_right (a i hi) (m.high _ hi))
  · rw [← m.other]
    rcases (Y\C).eq_empty_or_nonempty with e|ne
    · simp [e]
    have l := (div_le_iff₀ (sum_pos p ne)).mp (sq_sum_div_le_sum_sq_div (Y\C) (weighted w h) p)
    rw [mul_comm]
    apply l.trans_eq
    congr 1
    exact sum_congr rfl fun i hi => by unfold weighted; have := p i hi; field_simp

omit m in
lemma charge {a e j t : ℝ} (na : a ≤ k) (ne : 0 ≤ e) (nj : 0 ≤ j) (u : e+j ≤ t) :
    (c+a+e+j)^2 ≤ (c+a)^2+(2*c+t)*e+2*a*e+(2*(c+k)+t)*j := by
  linarith only [mul_le_mul_of_nonneg_right u (add_nonneg ne nj),
    mul_le_mul_of_nonneg_right na nj]

def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)

lemma square (p : Pal G Y w l δ) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * sqFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q := by
  have t := p _ m.pn
  rw [m.weight,m.form,m.norm] at t
  obtain ⟨a,b,e,j,d⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ+δ*k)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*(c+k)+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold sqFee weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd,mul_le_mul_of_nonneg_left d pd]

def boxFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k-(2*(c+k-(1-δ))+T)*t)

lemma box (p : Box G Y w l δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * boxFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      2*(1-δ)*(1-c) + (2*(c-(1-δ))+T)*lengthCost C w l + Q := by
  have t := p _ m.pn m.pu
  rw [m.weight,m.form] at t
  obtain ⟨a,b,e,j,_⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := (2*((1-δ)-lengthCost C w l)-k)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (2*(c+k-(1-δ))+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold boxFee weighted; ring)
  · linarith only [t,ret,r,mul_le_mul_of_nonneg_right a m.wn.sum]

end Sample

def Free (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y

def Prize (G : Web V) (X : Finset V) (s : V → ℝ) (Q : ℝ) :=
  ∀ I ⊆ X, Free G I → (∑ i ∈ I, (s i)^2) ≤ Q

theorem Prize.quad (h : Prize G X s Q) (nw : Nonneg X w) :
    2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      rw [q]
      apply le_trans (sub_le_sub le_rfl n)
      rw [mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun i _ => by linarith only [sq_nonneg (s i - w i)]
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y →
        load G X w y-s y ≤ load G X w x-s x →
        2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w by
      rcases le_total (load G X w i-s i) (load G X w j-s j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,ite_eq_right n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (fun I sub => h I (sub.trans (erase_subset ..))) hn
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,zero_mul,sub_zero] at p
    simp only [Pi.add_apply,add_mul] at p
    rw [sum_add_distrib,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy,shift_total hx hy] at p
    linarith only [p,mul_le_mul_of_nonneg_left less (nw _ hx)]

def cover (G : Web V) (X I : Finset V) :=
  X.filter fun j => ∃ i ∈ I, G.link i j

def Wide (G : Web V) (X : Finset V) (w : V → ℝ) (b : ℝ) :=
  ∀ I ⊆ X, Free G I → (I.card:ℝ)*b ≤ ∑ j ∈ cover G X I, w j

lemma cover_sub (G : Web V) (X I : Finset V) : cover G X I ⊆ X := filter_subset ..

lemma cap_rest {I : Finset V} (cap : Cap G X a) (s : I ⊆ X) (n : Free G I) :
    Cap G (X\cover G X I) (a-I.card) := by
  intro J t g
  have cross (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ J) : ¬ G.link i j :=
    fun e => (mem_sdiff.mp (t hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (t hj)).1,i,hi,e⟩)
  have d : Disjoint I J := disjoint_left.mpr fun i hi hj => cross i hi i hj (G.diag i)
  have m := cap (I ∪ J) (union_subset s (t.trans sdiff_subset)) (by
    intro x hx y hy ne
    rcases mem_union.mp hx with xI|xJ <;> rcases mem_union.mp hy with yI|yJ
    · exact n _ xI _ yI ne
    · exact cross _ xI _ yJ
    · exact fun e => cross _ yI _ xJ (G.sym e)
    · exact g _ xJ _ yJ ne)
  rw [card_union_of_disjoint d] at m
  omega

lemma cover_bound {I : Finset V} (G : Web V) (sub : C ⊆ X) (pw : Nonneg X w) :
    (∑ j ∈ cover G X I, w j) ≤ (∑ i ∈ C, w i) + ∑ i ∈ I, load G (X\C) w i := by
  simp only [cover,sum_filter, load]
  rw [← sum_sdiff sub,sum_comm (s:=I),add_comm]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · split
    · exact le_rfl
    exact pw j (sub hj)
  · have nn : ∀ i ∈ I, 0 ≤ w j * G.hit i j :=
      fun i _ => mul_nonneg (pw _ (mem_sdiff.mp hj).1) (G.nn _ _)
    split
    · rename_i e
      obtain ⟨i,hi,y⟩ := e
      simpa only [Web.on y,mul_one] using single_le_sum nn hi
    exact sum_nonneg nn


variable {I : Finset V}

lemma load_cut (G : Web V) (sub : C ⊆ X) (w : V → ℝ) (x : V) :
    load G (X\C) w x + load G C w x = load G X w x := sum_sdiff sub

lemma Wide.sum (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) :
    (∑ i ∈ I, (b-load G (X\C) w i)) ≤ ∑ j ∈ C, w j := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [m I sub h,cover_bound (I:=I) G s pw]

lemma Wide.capped (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) (ub : ∀ i ∈ I, t i ≤ max 0 (b-load G (X\C) w i)) :
    (∑ i ∈ I, t i) ≤ ∑ j ∈ C, w j := by
  let J := I.filter fun i => 0 ≤ b-load G (X\C) w i
  have j : J ⊆ I := filter_subset ..
  have d := m.sum pw s (j.trans sub) (fun x hx y hy => h x (j hx) y (j hy))
  apply le_trans (sum_le_sum ub)
  have u : (∑ i ∈ I, max 0 (b-load G (X\C) w i)) = ∑ i ∈ J, (b-load G (X\C) w i) := by
    rw [show J = _ from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact max_eq_right (by assumption)
    exact max_eq_left (le_of_not_ge (by assumption))
  rwa [u]

lemma capped_sq {a : ℝ} (nw : Nonneg I w) (wt : (∑ i ∈ I,w i) ≤ c)
    (cap : ∀ i ∈ I, w i ≤ a) :
    (∑ i ∈ I, (w i)^2) ≤ a^2 + (c-a)^2 := by
  rcases I.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]; positivity
  obtain ⟨x,hx,u⟩ := exists_max_image I w ne
  rcases le_total (2*w x) c with h|h
  · have q : (∑ i ∈ I,(w i)^2) ≤ ∑ i ∈ I, c/2*w i :=
      sum_le_sum fun i hi => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [u i hi,h]) (nw _ hi)
    rw [← mul_sum] at q
    linarith only [q,sq_nonneg (a-c/2),
      mul_le_mul_of_nonneg_left wt (by linarith only [nw.sum,wt] : 0 ≤ c/2)]
  have n := nw.mono (erase_subset x I)
  have p : (∑ i ∈ I.erase x, (w i)^2) ≤ (∑ i ∈ I.erase x,w i)^2 := by
    rw [pow_two,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum,pow_two]
    exact single_le_sum (fun j hj => mul_nonneg (n _ hi) (n _ hj)) hi
  rw [sum_erase_eq_sub hx,sum_erase_eq_sub hx] at p
  linarith only [p,pow_le_pow_left₀ (sub_nonneg.mpr (single_le_sum nw hx)) (sub_le_sub wt (le_refl (w x))) 2,
    mul_nonneg (sub_nonneg.mpr (cap _ hx)) (by linarith only [cap _ hx,h] : 0 ≤ a+w x-c)]


def net (G : Web V) (X C : Finset V) (w : V → ℝ) (b : ℝ) (i : V) :=
  max 0 (b - load G (X\C) w i)

lemma net_eq (G : Web V) (w : V → ℝ) (s : C ⊆ X) (wt : (∑ j ∈ C,w j) = c)
    (b z : ℝ) (i : V) :
    net G X C w b i = max 0 (c-z+(b-1)-holes G C w i-Arcs.surplus G X w z i) := by
  unfold net Arcs.surplus
  congr 1
  linarith only [wt,holes_add G C w i,load_cut G s w i]

lemma Wide.root (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X) (sub : L ⊆ X)
    (wt : (∑ i ∈ C, w i) = c) (u : ℝ) :
    Prize G L (fun i => u*Real.sqrt (net G X C w b i)) (u^2*c) := by
  intro I t g
  have a := m.capped (t:=net G X C w b) pw s (t.trans sub) g (fun _ _ => le_rfl)
  rw [wt] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (sq_nonneg u))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mul_pow,Real.sq_sqrt (show 0 ≤ net G X C w b i from le_max_left _ _)])

lemma Wide.cut (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X) (sub : L ⊆ X)
    (wt : (∑ i ∈ C,w i) = c) {a : ℝ} (na : 0 ≤ a) (u : ℝ) :
    Prize G L (fun i => u*min a (net G X C w b i)) (u^2*(a^2+(c-a)^2)) := by
  intro I t g
  have n (i : V) (_ : i ∈ I) : 0 ≤ min a (net G X C w b i) :=
    le_min na (le_max_left _ _)
  have a := m.capped (t:=fun i => min a (net G X C w b i)) pw s (t.trans sub)
     g (fun _ _ => min_le_right _ _)
  rw [wt] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (capped_sq n a (fun _ _ => min_le_left _ _)) (sq_nonneg u))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => mul_pow _ _ _)

lemma Wide.pair (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X) (cl : Full G C)
    (wt : (∑ i ∈ C,w i) = c) (ix : x ∈ X) (z : ℝ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    holes G C w x * (c+2*(b-1)-2*z-holes G C w x-Arcs.surplus G X w z x) ≤
      ∑ i ∈ C,w i * Arcs.surplus G X w z i := by
  have y : ∀ i ∈ C, load G C w i = c := by
    intro i hi
    rw [← wt,load]
    exact sum_congr rfl fun j hj => by rw [Web.on (cl i hi j hj),mul_one]
  have nn (i : V) (hi : i ∈ C) : 0 ≤ Arcs.surplus G X w z i := by
    exact sub_nonneg.mpr (mi _ (s hi))
  unfold holes
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show missed G C x ⊆ C from filter_subset ..)
    (fun i hi _ => mul_nonneg (pw i (s hi)) (nn i hi)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ic,n⟩ := mem_filter.mp hi
  have ne : x ≠ i := fun e => n (e ▸ G.diag x)
  have u : Free G {x,i} := by
    intro j hj k hk nk
    simp only [mem_insert,mem_singleton] at hj hk
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
    · exact (nk rfl).elim
    · exact n
    · exact fun h => n (G.sym h)
    · exact (nk rfl).elim
  have p := m.sum pw s (insert_subset ix (singleton_subset_iff.mpr (s ic))) u
  rw [sum_insert (by simpa using ne),sum_singleton,wt] at p
  refine mul_le_mul_of_nonneg_left ?_ (pw _ (s ic))
  unfold Arcs.surplus
  change c + 2*(b-1) - 2*z - holes G C w x - _ ≤ _
  linarith only [load_cut G s w x,load_cut G s w i,y i ic,p,holes_add G C w x,wt]


lemma box_subset (p : Box G X w l δ) (s : Y ⊆ X) (pw : Nonneg X w) :
    Box G Y w l δ := by
  intro v nv uv
  let u := fun i => if i ∈ Y then v i else 0
  have e (i : V) (hi : i ∈ Y) : u i = v i := ite_eq_left hi
  have n (i : V) (hi : i ∈ X\Y) : u i = 0 := ite_eq_right (mem_sdiff.mp hi).2
  have t := p u (fun i hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl)
    (fun i hi => by unfold u; split; exact uv _ ‹_›; exact pw _ hi)
  have a : sq G (X\Y) u = 0 := by
    rw [sq,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have d : rect G Y (X\Y) u u = 0 := by
    rw [rect_sym,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have r : ∑ i ∈ X, l i * u i = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff s,sum_eq_zero (s:=X\Y) (fun i hi => by rw [n i hi,mul_zero]),zero_add]
    exact sum_congr rfl fun i hi => by rw [e i hi]
  rw [r,sq_split G s,a,d,zero_add,mul_zero,zero_add,sq,Arcs.rect_eq_of_agree G e e] at t
  exact t

lemma drop_set (pw : Nonneg X w) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (sub : Y ⊆ X)
    {u : ℕ} (le : u ≤ a) :
    energy G (X\Y) w (a-u) + (u:ℝ) - (1-z)*(∑ i ∈ Y,w i) ≤ energy G X w a := by
  have j : (1+z)*(∑ i ∈ Y,w i) ≤ rect G Y X w w := by
    rw [mul_sum,rect_load]
    exact sum_le_sum fun i hi => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mi _ (sub hi)) (pw _ (sub hi))
  rw [rect_right G sub] at j
  rw [energy,energy,sq_split G sub,Nat.cast_sub le,← sum_sdiff sub]
  unfold sq
  linarith only [j,rect_nn G (pw.mono sub) (pw.mono (sdiff_subset (t:=Y)))]

lemma empty_cap (cap : Cap G Y 0) : Y = ∅ := by
  by_contra! h
  obtain ⟨i,hi⟩ := h
  simpa using cap {i} (singleton_subset_iff.mpr hi) (by simp)

lemma make_wide (sys : System G X w l δ a) (box : Box G X w l δ)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (lo : 0 ≤ z) (hi : z ≤ 1)
    (pd : 0 < δ) {p e : ℝ} (np : 0 ≤ p) (ne : 0 ≤ e) (pe : e ≤ δ*p*(z-e))
    (m : (a:ℝ)+δ*(p*energy G X w a) ≤ ∑ i ∈ X,w i)
    (lower : ∀ b : ℕ, 0 < b → b < a → ∀ U ⊆ X, System G U w l δ b → Box G U w l δ →
      energy G U w b ≤ energy G X w a → (∑ i ∈ U,w i) + (a:ℝ) +
        δ*(p*(energy G X w a-energy G U w b)) ≤ (∑ i ∈ X,w i) + (b:ℝ)) :
    Wide G X w (1+e) := by
  intro I s g
  have sa := sys.cap I s g
  have sc := cover_sub G X I
  have n := cap_rest sys.cap s g
  have u := drop_set sys.pos.nn mi sc sa
  have e_le : e ≤ z := by
    by_contra! h
    linarith only [ne,pe,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pd.le np) (sub_nonpos.mpr h.le),lo,h]
  by_contra! hu
  have i : 0 ≤ (I.card:ℝ) := by positivity
  have a' : energy G (X \ cover G X I) w (a-I.card) + (I.card:ℝ)*(z-e) ≤ energy G X w a := by
    linarith only [u,mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr hi),
      mul_nonneg (mul_nonneg lo ne) i]
  have t := mul_le_mul_of_nonneg_left a' (mul_nonneg pd.le np)
  by_cases he : a = I.card
  · rw [he,tsub_self] at n
    have d := empty_cap n
    rw [he,tsub_self,d,energy] at a'
    simp only [sq,rect,sum_empty,Nat.cast_zero] at a'
    have w' := sum_sdiff (f:=w) sc
    rw [d,sum_empty,zero_add] at w'
    rw [he] at m
    linarith only [hu,w',m,mul_le_mul_of_nonneg_left a' (mul_nonneg pd.le np),
      mul_le_mul_of_nonneg_left pe i]
  have pa : 0 < I.card := by
    by_contra! h
    rw [show I.card = 0 by omega,Nat.cast_zero,zero_mul] at hu
    exact hu.not_ge (sys.pos.nn.mono sc).sum
  have sub := sdiff_subset (s:=X) (t:=cover G X I)
  have h := lower (a-I.card) (by omega) (by omega) _ sub
    ⟨sys.pos.mono sub,fun _ hj => sys.len _ (sub hj),n,sys.pal.subset sub⟩
    (box_subset box sub sys.pos.nn) (by linarith only [a',mul_nonneg i (sub_nonneg.mpr e_le)])
  rw [Nat.cast_sub sa] at h
  linarith only [h,t,mul_le_mul_of_nonneg_left pe i,hu,sum_sdiff (f:=w) sc]

lemma cut_weights {m : ℝ} (h : System G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, System G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_⟩
  · have u : sq G X v = q^2*sq G X w := by
      simp only [sq,rect,mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      unfold v; ring
    have g := hh.energy_mass pa
    change 2*(∑ i ∈ X, v i) ≤ sq G X v + a at g
    rw [e,u] at g
    have j : (∑ i ∈ X, w i) ≤ sq G X w := by linarith only [h.energy_mass pa,lb,ub]
    have eq : q*(∑ i ∈ X, w i) = m := div_mul_cancel₀ _ pt.ne'
    have b : (∑ i ∈ X, w i) ≤ q*sq G X w := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [g,lb,eq]
    rw [energy,energy,u,e]
    linarith only [eq,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr uq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uq)]
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos.nn i hi) uq)
      (sub_nonneg.mpr (h.len _ hi))


end Strong

end
end Packet617

/- Simultaneous choice of tests and pair weights. -/

namespace Game617
open Finset
open scoped Classical
noncomputable section

namespace Projected

variable {I : Type} [Fintype I] {σ b a d f κ : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I} {C H : Finset I}

/-- We charge the fraction t of each tie to the clique. Its remaining
weight is tested along with the vertices outside the clique. -/
def piece (w t : I → ℝ) := fun i => w i * t i

def spread (w t : I → ℝ) (C : Finset I) :=
  ∑ i ∈ C, w i * t i * (1-t i)

def fraction (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q - ∑ i ∈ C, w i * (1-t i) * (testing hs w).diag t i Q

def portion (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  fraction hs w t C Q + ∑ i ∈ C, piece w t i * c i

lemma spread_sum (ht : focused C t) (w : I → ℝ) :
    square w t + spread w t C = ∑ i ∈ C, piece w t i := by
  rw [square_cut w ht,spread,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold piece; ring

lemma max_range (ht : focused C t) (w : I → ℝ) :
    width σ w t + spread w t C = max (σ+spread w t C) (∑ i ∈ C, piece w t i) := by
  rw [width,max_add,spread_sum ht]

lemma signed_add {x y v A B S : ℝ} (ev : 0 ≤ v) (ea : 0 ≤ A) (eb : 0 ≤ B)
    (es : 0 ≤ S) (a : x^2 ≤ v*A) (b : y^2 ≤ B*S) :
    (x-y)^2 ≤ (v+B)*(A+S) := by
  by_contra! n
  have c : v*S+B*A < -2*x*y := by linarith only [n,a,b]
  have d := pow_lt_pow_left₀ c (by positivity) (by decide : 2 ≠ 0)
  linarith only [d,mul_le_mul a b (sq_nonneg _) (mul_nonneg ev ea),sq_nonneg (v*S-B*A)]

lemma two_sides {u v S A : ℝ} (pk : 0 < κ) (uk : κ ≤ b)
    (nf : 0 ≤ f) (uf : f ≤ b) (le : S ≤ A)
    (a : u^2 ≤ f*S) (e : u^2 ≤ (b-f)*(A-S)) :
    f*v^2+2*v*u+S ≤ (f+κ*(1-f/b))*(v^2+A/κ) := by
  have pb := pk.trans_le uk
  rcases uf.eq_or_lt with y|y
  · rw [y,sub_self,zero_mul] at e
    have g : u = 0 := by nlinarith only [e]
    rw [g,y,div_self pb.ne',sub_self,mul_zero,add_zero]
    have j : 0 ≤ S := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a) (by linarith)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left le pk.le,mul_le_mul_of_nonneg_right uk (j.trans le)]
  have r := sub_pos.mpr y
  field_simp
  apply le_of_mul_le_mul_left _ r
  linarith only [sq_nonneg (κ*(b-f)*v-b*u),mul_le_mul_of_nonneg_left a
    (mul_nonneg (sub_nonneg.mpr uk) r.le),mul_le_mul_of_nonneg_left e
      (show 0 ≤ f*b+κ*(b-f) from add_nonneg (mul_nonneg nf pb.le) (mul_nonneg pk.le r.le))]


lemma fraction_on (hs : 0 < σ) (ht : focused C t) (w x : I → ℝ) :
    fraction hs w t C (pureM x) =
       (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) + (dot w t x)^2 / width σ w t := by
  have a := square_adjust hs w t x
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rw [e] at a
  have r : (∑ j ∈ C, w j*(adjust σ w t x j)^2) =
      (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) +
      (∑ j ∈ C, w j*(1-t j)*(adjust σ w t x j)^2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece; ring
  simp only [fraction,diag_on,vol,pureM,← pow_two]
  linarith only [a,r]

omit [Fintype I] in
lemma partial_CS (nw : ∀ i ∈ H, 0 < w i) (y : I → ℝ) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have q := (div_le_iff₀ (sum_pos nw ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) nw)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i hi => by have := nw i hi; field_simp

lemma fraction_pure (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (x : I → ℝ) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      (f+κ*(1-f/b))*((adjust σ w t x i)^2+fraction hs w t C (pureM x)/κ) := by
  intro f
  let y := adjust σ w t x
  let A := fraction hs w t C (pureM x)
  let S (U : Finset I) := ∑ j ∈ U, piece w t j*(y j)^2
  let M (U : Finset I) := ∑ j ∈ U, piece w t j * y j
  let R := (dot w t x)^2 / width σ w t
  have nr : 0 ≤ R := div_nonneg (sq_nonneg _) (positive hs _ _).le
  have nf : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have nf' : 0 ≤ ∑ j ∈ C\H, piece w t j := sum_nonneg fun j hj => (p j (mem_sdiff.mp hj).1).le
  have gap := sub_nonneg.mpr (square_le σ w t)
  have m : (width σ w t-square w t) + (∑ j ∈ C\H,piece w t j) ≤ b-f := by
    unfold f
    linarith only [ub,spread_sum ht w,sum_sdiff sub (f:=piece w t)]
  have le : f ≤ b := by linarith only [nf',m,gap]
  have eqA : R + S (C\H) = A-S H := by
    unfold A
    rw [fraction_on hs ht]
    have eq : S (C\H)+S H=S C := sum_sdiff sub
    unfold S y at eq ⊢
    unfold R
    linarith only [eq]
  have n : 0 ≤ S (C\H) := sum_nonneg fun j hj =>
    mul_nonneg (p j (mem_sdiff.mp hj).1).le (sq_nonneg _)
  have e : (M C)^2 ≤ (width σ w t-square w t)*R := by
    have k : M C = dot w t y := by
      rw [dot_comm,dot_cut w y ht]
      exact sum_congr rfl fun j _ => by unfold piece; ring
    rw [k]
    exact (inner_width hs w t x).le
  have c := partial_CS (H:=C\H) (fun j hj => p j (mem_sdiff.mp hj).1) y
  have v := (signed_add gap nr nf' n e c).trans (mul_le_mul_of_nonneg_right m (add_nonneg nr n))
  have k : M C - M (C\H) = M H := by
    have eq : M (C\H)+M H=M C := sum_sdiff sub
    linarith
  change (M C-M (C\H))^2 ≤ (b-f)*(R+S (C\H)) at v
  rw [k,eqA] at v
  have q := two_sides (v:=y i) pk uk nf le (by linarith only [eqA,n,nr] : S H ≤ A)
    (partial_CS (H:=H) (fun j hj => p j (sub hj)) y) v
  apply le_trans _ q
  unfold S f
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by unfold y; ring)

lemma residual_linear (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) :
    LinearTest (fraction hs w t C) := by
  intro A B a b
  simp only [fraction]
  rw [vol_linear w C]
  have q : (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i (a • A + b • B)) =
      a * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i A) +
      b * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i B) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [diag_linear hs w t i]; ring
  rw [q]
  ring

lemma fraction_gram (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q) ≤
      (f+κ*(1-f/b))*((testing hs w).diag t i Q+fraction hs w t C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  apply sub_nonneg.mp
  apply hq.check (fun Q => d*((testing hs w).diag t i Q+fraction hs w t C Q/κ) -
      ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) (a • A+b • B) =
        a*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs _).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,residual_linear hs w t C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact fraction_pure hs ht p sub pk uk ub i x

variable {E : Finset (I×I)} {u : I×I → ℝ} {c r : I → ℝ} {θ : ℝ} {hs : 0 < σ}

lemma portion_eq (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :
    portion hs w t c C Q + (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) = budget w c C Q := by
  unfold portion fraction budget
  have a : (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) + (∑ i ∈ C,piece w t i*c i) =
      (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i Q) + (∑ i ∈ C, w i*c i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece norm; ring
  linarith only [a]

lemma pro_rata (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (p : ∀ i ∈ C, 0 < piece w t i)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : σ + spread w t C ≤ b)
    (uc : (∑ i ∈ C,piece w t i) ≤ b) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+portion hs w t c C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  have n : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (p i hi).le)).trans uc
  have b' := pk.trans_le uk
  have kd : κ ≤ d := by
    unfold d
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr uk)))
  have fd : f ≤ d := le_add_of_nonneg_right (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  have ub' : width σ w t + spread w t C ≤ b := by rw [max_range ht]; exact max_le ub uc
  have bound := fraction_gram hs ht p sub pk uk ub' i h.gr.1
  have q (j : I) (hj : j ∈ H) :
      piece w t j * Tester.price r (i,j) ≤ piece w t j*(testing hs w).pair t (i,j) Q+
        piece w t j*c i+piece w t j*c j := by
    have v := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (p j (sub hj)).le
    dsimp only at v
    linarith only [v]
  have z := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at z
  have a : (∑ j ∈ H, piece w t j*c j) ≤ (∑ j ∈ C, piece w t j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j hj _ => mul_nonneg (p j hj).le (h.fe.1 j)
  have v : (∑ j ∈ C,piece w t j*c j) ≤ d*((∑ j ∈ C,piece w t j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j hj => mul_nonneg (p j hj).le (h.fe.1 j))
  unfold norm portion
  rw [add_div]
  unfold d f at v fd
  dsimp only at bound
  unfold f
  linarith only [z,bound,a,v,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]

end Projected

end
end Game617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

open Game617

namespace Soft

def main (w t : V → ℝ) : V → ℝ := Projected.piece w t
def rem (w t : V → ℝ) : V → ℝ := fun i => w i * (1-t i)
def part (Y : Finset V) (t : V → ℝ) := Y.filter fun i => 0 < t i
def tail (Y : Finset V) (t : V → ℝ) := Y.filter fun i => t i < 1
def variance (Y : Finset V) (w t : V → ℝ) := Projected.spread w t (part Y t)

structure Cut (Y : Finset V) (t : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ t i
  ub : ∀ i, t i ≤ 1
  off : ∀ i ∉ Y, t i = 0

lemma main_add (w t : V → ℝ) (i : V) : main w t i + rem w t i = w i := by
  unfold main Projected.piece rem; ring

lemma part_sub (Y : Finset V) (t : V → ℝ) : part Y t ⊆ Y := filter_subset ..
lemma tail_sub (Y : Finset V) (t : V → ℝ) : tail Y t ⊆ Y := filter_subset ..

namespace Cut
variable (d : Cut Y t)
include d

lemma extend (s : Y ⊆ X) : Cut X t := ⟨d.nn,d.ub,fun _ hi => d.off _ fun h => hi (s h)⟩

lemma on_part {i : V} (hi : i ∉ part Y t) : t i = 0 := by
  by_cases g : i ∈ Y
  · exact le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨g,h⟩))) (d.nn _)
  exact d.off i g

lemma on_tail {i : V} (hi : i ∈ Y) (h : i ∉ tail Y t) : t i = 1 :=
  le_antisymm (d.ub i) (le_of_not_gt fun e => h (mem_filter.mpr ⟨hi,e⟩))

lemma main_sum (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i) = ∑ i ∈ Y,main w t i*u i := by
  rw [← sum_sdiff (part_sub Y t),sum_eq_zero (s:=Y\part Y t) (fun i hi => by
    simp [main,Projected.piece,d.on_part (mem_sdiff.mp hi).2]),zero_add]

lemma rem_sum (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,rem w t i*u i := by
  rw [← sum_sdiff (tail_sub Y t),sum_eq_zero (s:=Y\tail Y t) (fun i hi => by
    simp [rem,d.on_tail (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]),zero_add]

lemma split (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i)+(∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,w i*u i := by
  rw [d.main_sum,d.rem_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]

lemma rest (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) =
      (∑ i ∈ Y\part Y t,w i*u i)+(∑ i ∈ part Y t,rem w t i*u i) := by
  rw [d.rem_sum,← sum_sdiff (part_sub Y t)]
  congr 1
  exact sum_congr rfl fun i hi => by simp [rem,d.on_part (mem_sdiff.mp hi).2]

lemma total (w : V → ℝ) :
    (∑ i ∈ part Y t,main w t i)+(∑ i ∈ tail Y t,rem w t i) = ∑ i ∈ Y,w i := by
  simpa using d.split w (fun _ => 1)

lemma var {z : ℝ} (w : V → ℝ) (pw : Nonneg Y w) (u : V → ℝ)
    (p : Nonneg Y u) (q : (∑ i ∈ Y,w i*u i) ≤ z)
    (hi : ∀ i ∈ tail Y t, (1:ℝ) ≤ 4.001*u i) :
    variance Y w t ≤ 1.001*z := by
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 1.001))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (part_sub Y t)
    (fun i hi _ => mul_nonneg (by norm_num) (mul_nonneg (pw _ hi) (p _ hi))))
  refine sum_le_sum fun i h => ?_
  have y := part_sub Y t h
  rw [mul_assoc]
  rw [mul_left_comm (1.001:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pw _ y)
  rcases (d.ub i).eq_or_lt with e|e
  · rw [e,sub_self,mul_zero]; exact mul_nonneg (by norm_num) (p _ y)
  linarith only [hi i (mem_filter.mpr ⟨y,e⟩),sq_nonneg (t i-1/2),p _ y]

end Cut

/-- The split version uses a single centred bound for every missed set. -/
structure Chart (G : Web V) (Y : Finset V) (w l t g : V → ℝ) (δ θ a : ℝ)
    (D : Arcs V W) : Prop where
  pat : D.Pattern G Y (part Y t) w δ
  cut : Cut Y t
  cl : Full G (part Y t)
  positive : Nonneg Y g
  large : ∀ i ∈ tail Y t, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ part Y t,main w t i*g i) ≤ a
  value : (∑ i ∈ tail Y t,rem w t i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  sharp : ∀ i ∈ Y, ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ j ∈ part Y t,main w t j) ≤ b →
      1-δ+variance Y w t ≤ b →
      (∑ j ∈ missed G (part Y t) i, main w t j*(1-l i-l j)) ≤
        denom b κ (holes G (part Y t) (main w t) i)*(g i + a/κ)

lemma main_pos (p : Positive Y w) (t : V → ℝ) : Positive (part Y t) (main w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (mem_filter.mp h).2

lemma rem_pos (p : Positive Y w) (t : V → ℝ) : Positive (tail Y t) (rem w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (sub_pos.mpr (mem_filter.mp h).2)

open Desk

lemma record [Fintype V] {u : V×V → ℝ} {c : V → ℝ} {hs : 0 < 1-δ} {Q : Moment V}
    (h : Play G Y (part Y t) J w l hs θ u c t Q) (pw : Positive Y w) :
    Chart G Y w l t (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.portion hs (stocked Y w) t c (part Y t) Q)
      (select G Y (part Y t) u (priority G Y (part Y t) u)) := by
  let C := part Y t
  let g := Projected.norm hs (stocked Y w) t c Q
  let A := Projected.portion hs (stocked Y w) t c C Q
  have d : Cut Y t := ⟨h.game.cube.1,h.game.cube.2,
    fun i hi => h.focus i (fun e => hi (h.sub e))⟩
  have b := h.book
  have eq (i : V) (hi : i ∈ C) : Projected.piece (stocked Y w) t i = main w t i := by
    unfold main Projected.piece; rw [stocked_here (h.sub hi)]
  have z : A + (∑ i ∈ C,rem w t i*g i) = Projected.budget (stocked Y w) c C Q := by
    rw [← Projected.portion_eq hs (stocked Y w) t]
    congr 1
    exact sum_congr rfl fun i hi => by rw [stocked_here (h.sub hi)]; rfl
  refine ⟨Arcs.Pattern.of_book b,d,b.cl,b.positive,?_,?_,?_,?_⟩
  · intro i hi
    have a := Projected.low h.game (mem_filter.mp hi).2
    rwa [stocked_here (tail_sub Y t hi)] at a
  · have y : (∑ i ∈ C,main w t i*g i) + (∑ i ∈ C,rem w t i*g i) =
        ∑ i ∈ C,w i*g i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
    exact le_of_add_le_add_right (y.le.trans (b.allocated.trans z.ge))
  · rw [d.rest,add_assoc,add_comm (∑ i ∈ part Y t,rem w t i * _),z]
    exact b.value
  intro i hi κ M pk uk uc us
  let H := missed G C i
  have s : H ⊆ C := filter_subset ..
  have k : ∀ j ∈ C, 0 < Projected.piece (stocked Y w) t j :=
    fun j hj => (main_pos pw t j hj).trans_eq (eq j hj).symm
  have miss (j : V) (hj : j ∈ H) : (i,j) ∈ market G Y :=
    mem.mpr ⟨hi,h.sub (s hj),(mem_filter.mp hj).2⟩
  have v : Projected.spread (stocked Y w) t C = variance Y w t :=
    sum_congr rfl fun j hj => by rw [stocked_here (h.sub hj)]
  have r := Projected.pro_rata h.game h.focus k miss s pk uk (v.symm ▸ us)
    ((sum_congr rfl eq).le.trans uc)
  have y : (∑ j ∈ H, Projected.piece (stocked Y w) t j * Tester.price (stocked Y l) (i,j)) =
       (∑ j ∈ H, main w t j*(1-l i-l j)) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [Tester.price,stocked_here hi,stocked_here (h.sub (s hj)),eq _ (s hj)]
  dsimp only at r
  rw [y,sum_congr rfl (fun j hj => eq j (s hj))] at r
  exact r

theorem obtain_chart [Fintype V] (G : Web V) (pw : Positive Y w) (nl : Nonneg Y l)
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : V → ℝ) (a : ℝ) (D : Arcs V (V × V)), Chart G Y w l t g δ θ a D := by
  have a (i : V) : 0 < stocked Y w i := by unfold stocked; split; exact pw _ ‹_›; norm_num
  have b (i : V) : 0 ≤ stocked Y l i := by unfold stocked; split; exact nl _ ‹_›; norm_num
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := (Projected.testing s (stocked Y w)).play (market G Y) a b θ
  have y : Play G Y (part Y t) (Y.filter (fun i => t i=1)) w l s θ u c t Q := ⟨h,ht,rfl,rfl⟩
  exact ⟨_,_,_,_,record y pw⟩

end Soft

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

namespace Soft
open Strong Game617

/-- Replace each vertex by its positive parts, keeping identical closed
neighbourhoods. Sum formulas will allow either part to vanish. -/
def copies (X : Finset V) (t : V → ℝ) := (part X t).disjSum (tail X t)
def orig : V ⊕ V → V := Sum.elim id id
def double (G : Web V) : Web (V ⊕ V) where
  link i j := G.link (orig i) (orig j)
  diag _ := G.diag _
  sym e := G.sym e

def divide (w t : V → ℝ) := Sum.elim (main w t) (rem w t)
def combine (t : V → ℝ) (v : V ⊕ V → ℝ) (i : V) :=
  (if 0 < t i then v (.inl i) else 0) + (if t i < 1 then v (.inr i) else 0)

variable {v' : V ⊕ V → ℝ} {I : Finset (V ⊕ V)} {b : ℝ}

lemma sum_fold (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    (∑ i ∈ copies X t, v i) = ∑ i ∈ X, combine t v i := by
  rw [copies,sum_disjSum]
  simp only [part,tail,sum_filter,combine,sum_add_distrib]

lemma fold_mul (t : V → ℝ) (v : V ⊕ V → ℝ) (u : V → ℝ) (i : V) :
    combine t (fun j => v j * u (orig j)) i = combine t v i * u i := by
  simp only [combine,add_mul,ite_mul,zero_mul,orig,Sum.elim_inl,Sum.elim_inr,id_eq]

lemma fold_load (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ)
    (i : V ⊕ V) :
    load (double G) (copies X t) v i = load G X (combine t v) (orig i) := by
  rw [load,sum_fold,load]
  exact sum_congr rfl fun j _ => fold_mul t v (G.hit (orig i)) j

lemma fold_sq (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    sq (double G) (copies X t) v = sq G X (combine t v) := by
  rw [sq,rect_load,sq,rect_load]
  simp_rw [fold_load]
  rw [sum_fold]
  exact sum_congr rfl fun i _ => fold_mul t v (load G X (combine t v)) i

lemma fold_len (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) (l : V → ℝ) :
    (∑ i ∈ copies X t,(l ∘ orig) i * v i) = ∑ i ∈ X, l i*combine t v i := by
  rw [sum_fold]
  refine sum_congr rfl fun i _ => ?_
  simp only [combine,mul_add,mul_ite,mul_zero,orig,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply]

lemma in_left (i : V) : Sum.inl i ∈ copies X t ↔ i ∈ X ∧ 0 < t i := by
  simp [copies,part]
lemma in_right (i : V) : Sum.inr i ∈ copies X t ↔ i ∈ X ∧ t i < 1 := by
  simp [copies,tail]

lemma orig_mem {i : V ⊕ V} (hi : i ∈ copies X t) : orig i ∈ X := by
  cases i with
  | inl j => exact ((in_left _).mp hi).1
  | inr j => exact ((in_right _).mp hi).1

lemma sub_copy (s : Y ⊆ X) (t : V → ℝ) : copies Y t ⊆ copies X t := by
  rintro (i|i) hi
  · obtain ⟨a,b⟩ := (in_left _).mp hi
    exact (in_left _).mpr ⟨s a,b⟩
  obtain ⟨a,b⟩ := (in_right _).mp hi
  exact (in_right _).mpr ⟨s a,b⟩

lemma copy_pos (p : Positive X w) (t : V → ℝ) : Positive (copies X t) (divide w t) := by
  rintro (i|i) hi
  · exact main_pos p t _ (inl_mem_disjSum.mp hi)
  exact rem_pos p t _ (inr_mem_disjSum.mp hi)

lemma combine_nn (hv : Nonneg (copies X t) v') : Nonneg X (combine t v') := by
  intro i hi
  unfold combine
  refine add_nonneg ?_ ?_
  · split
    · exact hv _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact hv _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl

lemma combine_ub (h : ∀ i ∈ copies X t, v' i ≤ divide w t i) (w' : V ⊕ V → ℝ)
    (eq : w' = divide w t) (i : V) (hi : i ∈ X) :
    combine t v' i ≤ combine t w' i := by
  subst w'
  unfold combine
  apply add_le_add
  · split
    · exact h _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact h _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl

lemma Cut.recombine (d : Cut X t) (w : V → ℝ) : combine t (divide w t) = w := by
  funext i
  have a : (if 0 < t i then divide w t (.inl i) else 0) = main w t i := by
    split
    · rfl
    have z : t i = 0 := le_antisymm (le_of_not_gt (by assumption)) (d.nn i)
    simp [main,Projected.piece,z]
  have b : (if t i < 1 then divide w t (.inr i) else 0) = rem w t i := by
    split
    · rfl
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt (by assumption))
    simp [rem,z]
  exact (congrArg₂ (·+·) a b).trans (main_add w t i)

lemma Cut.recover (d : Cut X t) (w : V → ℝ) (J : Finset V) :
    (∑ i ∈ copies J t, divide w t i) = ∑ i ∈ J, w i := by
  rw [sum_fold,d.recombine]

lemma Cut.copy_box (d : Cut X t) (p : Box G X w l δ) :
    Box (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv hv
  rw [fold_len,fold_sq]
  refine p _ (combine_nn nv) ?_
  intro i hi
  have k := combine_ub hv _ rfl i hi
  rwa [d.recombine] at k

lemma split_norm {x y u v : ℝ} (pu : 0 < u) (pv : 0 < v) :
    (x+y)^2/(u+v) ≤ x^2/u+y^2/v := by
  field_simp
  linarith only [sq_nonneg (x*v-y*u)]

lemma Cut.copy_norm (d : Cut X t) (pw : Positive X w) (v : V ⊕ V → ℝ) :
    normCost X w (combine t v) ≤ normCost (copies X t) (divide w t) v := by
  rw [normCost,normCost,sum_fold]
  refine sum_le_sum fun i hi => ?_
  unfold combine
  by_cases h : 0 < t i
  · by_cases g : t i < 1
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left g,ite_eq_left g]
      exact (by
        have k := split_norm (x:=v (Sum.inl i)) (y:=v (Sum.inr i))
          (main_pos pw t i (mem_filter.mpr ⟨hi,h⟩)) (rem_pos pw t i (mem_filter.mpr ⟨hi,g⟩))
        rw [main_add] at k
        exact k)
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt g)
    simp [divide,main,Projected.piece,z]
  have z : t i = 0 := le_antisymm (le_of_not_gt h) (d.nn i)
  simp [divide,rem,z]

lemma Cut.copy_pal (d : Cut X t) (p : Pal G X w l δ) (pw : Positive X w) (ud : δ ≤ 1) :
    Pal (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv
  rw [fold_len,fold_sq]
  exact (p _ (combine_nn nv)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (d.copy_norm pw v) (sub_nonneg.mpr ud)) le_rfl)

lemma Cut.copy_load (d : Cut X t) (G : Web V) (w : V → ℝ) (J : Finset V)
    (i : V ⊕ V) :
    load (double G) (copies J t) (divide w t) i = load G J w (orig i) := by
  rw [fold_load,d.recombine]

lemma Cut.copy_cost (d : Cut X t) (w l : V → ℝ) (J : Finset V) :
    lengthCost (copies J t) (divide w t) (l ∘ orig) = lengthCost J w l := by
  simp only [lengthCost,mul_sub,sum_sub_distrib,mul_one,d.recover]
  simp_rw [mul_comm (divide w t _)]
  rw [fold_len,d.recombine]
  simp_rw [mul_comm (l _)]

lemma cover_fold (G : Web V) (X : Finset V) (t : V → ℝ) (I : Finset (V ⊕ V)) :
    cover (double G) (copies X t) I = copies (cover G X (I.image orig)) t := by
  ext i
  have a : (∃ j ∈ I, (double G).link j i) ↔ ∃ j ∈ I.image orig, G.link j (orig i) := by
    constructor
    · rintro ⟨j,hj,e⟩
      exact ⟨orig j,mem_image_of_mem _ hj,e⟩
    rintro ⟨j,hj,e⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact ⟨k,hk,e⟩
  rw [cover,mem_filter,a]
  cases i <;> simp only [in_left,in_right] <;> rw [cover,mem_filter] <;> simp only [orig,Sum.elim_inl,Sum.elim_inr,id_eq] <;> tauto

lemma Cut.copy_wide (d : Cut X t) (a : Wide G X w b) :
    Wide (double G) (copies X t) (divide w t) b := by
  intro I s g
  have u : I.image orig ⊆ X := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact orig_mem (s hx)
  have e : Free G (I.image orig) := by
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact g _ hx _ hy (fun e => ne (congrArg _ e))
  have inj : Set.InjOn orig (I : Set (V ⊕ V)) := by
    intro x hx y hy eq
    by_contra ne
    exact g x hx y hy ne (show G.link (orig x) (orig y) by rw [eq]; exact G.diag _)
  rw [cover_fold,d.recover,← card_image_of_injOn inj]
  exact a _ u e

def front (Y : Finset V) (t : V → ℝ) := (part Y t).disjSum (∅ : Finset V)

lemma front_sub (Y : Finset V) (t : V → ℝ) : front Y t ⊆ copies Y t := by
  rintro (i|i) hi
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp hi)
  simp [front] at hi

lemma rest_copy (Y : Finset V) (t : V → ℝ) :
    @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t) = (∅ : Finset V).disjSum (tail Y t) := by
  ext i
  cases i <;> simp [front,copies]

lemma front_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ front Y t,f i = ∑ i ∈ part Y t, f (.inl i) := by simp [front]

lemma back_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t),f i = ∑ i ∈ tail Y t, f (.inr i) := by
  simp [rest_copy]

lemma front_full (h : Full G (part Y t)) : Full (double G) (front Y t) := by
  intro i hi j hj
  have a (k : V ⊕ V) (hk : k ∈ front Y t) : orig k ∈ part Y t := by
    cases k
    · exact inl_mem_disjSum.mp hk
    simp [front] at hk
  exact h _ (a _ hi) _ (a _ hj)

lemma front_cost (Y : Finset V) (t w l : V → ℝ) :
    lengthCost (front Y t) (divide w t) (l ∘ orig) = lengthCost (part Y t) (main w t) l := by
  rw [lengthCost,front_sum]; rfl

lemma front_holes (G : Web V) (Y : Finset V) (t w : V → ℝ) (i : V) :
    holes (double G) (front Y t) (divide w t) (.inr i) = holes G (part Y t) (main w t) i := by
  rw [holes,missed,sum_filter,front_sum,holes,missed,sum_filter]
  rfl

variable {c k T z E₀ ρ : ℝ} {h u : V → ℝ}

structure Survey (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ c k b T : ℝ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  sub : Y ⊆ X
  cut : Cut Y t
  cl : Full G (part Y t)
  mass : (∑ i ∈ part Y t,main w t i) = c
  other : (∑ i ∈ tail Y t,rem w t i) = k
  up : lengthCost Y w l ≤ T
  pal : Pal G X w l δ
  box : Box G X w l δ
  wide : Wide G X w b
  lo : 0 ≤ δ
  hi : δ ≤ 1

def Bonus (G : Web V) (X Y : Finset V) (w t u : V → ℝ) (c b z ρ : ℝ) :=
  0 ≤ ρ ∧ ∀ i ∈ tail Y t, (u i)^2 ≤ ρ * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i)

namespace Survey

variable (m : Survey G X Y w l t δ c k b T)
include m

lemma sample (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t,h i ≤ 1) :
    Sample (double G) (copies Y t) (front Y t) (divide w t) (l ∘ orig) (h ∘ orig) c k T := by
  refine ⟨copy_pos (m.pos.mono m.sub) _,fun _ hi => m.len _ (m.sub (orig_mem hi)),front_sub ..,
    front_full m.cl,?_,?_,?_,?_,?_⟩
  · rw [front_sum]; exact m.mass
  · rw [back_sum]; exact m.other
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact a _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact d _ (inr_mem_disjSum.mp hi)
  rw [m.cut.copy_cost]
  exact m.up

lemma reward (a : Bonus G X Y w t u c b z ρ) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t)) (u ∘ orig) (ρ*c) := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t, divide w t i) = c := by rw [front_sum]; exact m.mass
  intro I si g
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have r := v.capped (copy_pos m.pos t).nn s ((si.trans sdiff_subset).trans sub)
    g (t:=net (double G) (copies X t) (front Y t) (divide w t) b) (fun i _ => le_rfl)
  rw [wt] at r
  apply le_trans _ (mul_le_mul_of_nonneg_left r a.1)
  rw [mul_sum]
  refine sum_le_sum ?_
  rintro (i|i) hi
  · have j := si hi
    simp [rest_copy] at j
  have j := si hi
  rw [rest_copy] at j
  rw [net_eq _ _ s wt b z,front_holes,Arcs.surplus,e.copy_load]
  exact a.2 _ (inr_mem_disjSum.mp j)

lemma square (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t u c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := j.square (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x

lemma box_bound (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t u c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.boxFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := j.box (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x

lemma common (mi : ∀ i ∈ X,1+z ≤ load G X w i) {i : V} (hi : i ∈ tail Y t) :
    let f := holes G (part Y t) (main w t) i
    f * (c+2*(b-1)-2*z-f-Arcs.surplus G X w z i) ≤
      ∑ j ∈ part Y t,main w t j * Arcs.surplus G X w z j := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have s := (front_sub Y t).trans (sub_copy m.sub t)
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have j := v.pair (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sub_copy m.sub t (inr_mem_disjSum.mpr hi)) z (by
      intro i hi; rw [e.copy_load]; exact mi _ (orig_mem hi))
  rw [front_holes,front_sum] at j
  simp only [Arcs.surplus,e.copy_load] at j
  exact j

end Survey

end Soft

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

namespace Savings
open Matrix

/- The unused endpoint weight dominates the signed incidence form.
Tensor its two signs to compare costs on pairs. -/
variable [Fintype V]

def act (A : Matrix V V ℝ) (g : V → V → ℝ) := ∑ i, ∑ j, A i j * g i j

def tens (A B : Matrix V V ℝ) (g : V → V → ℝ) :=
  act A (fun i j => act B (fun k l => g i k * g j l))

lemma tens_nn {A B : Matrix V V ℝ} (pa : A.PosSemidef) (pb : B.PosSemidef)
    (g : V → V → ℝ) : 0 ≤ tens A B g := by
  have a := (pa.kronecker pb).dotProduct_mulVec_nonneg (fun i => g i.1 i.2)
  simp only [dotProduct,mulVec,star_trivial,Fintype.sum_prod_type,
    kroneckerMap_apply, mul_sum] at a
  apply a.trans_eq
  unfold tens act
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma tens_le {R A : Matrix V V ℝ} (p : (R-A).PosSemidef) (q : (R+A).PosSemidef)
    (g : V → V → ℝ) : tens A A g ≤ tens R R g := by
  have t : tens (R-A) (R+A) g + tens (R+A) (R-A) g =
      2 * tens R R g - 2 * tens A A g := by
    simp only [tens,act,Matrix.sub_apply,Matrix.add_apply,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  linarith only [t,tens_nn p q g,tens_nn q p g]

lemma psd {A : Matrix V V ℝ} (sy : ∀ i j, A i j = A j i)
    (p : ∀ u : V → ℝ, 0 ≤ act A (fun i j => u i * u j)) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact IsHermitian.ext fun i j => by simp [sy i j]
  intro u
  apply (p u).trans_eq
  simp only [act,dotProduct,mulVec,star_trivial,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cushion (Y : Finset V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ Y then if i=j then w i else 0 else 0

omit [Fintype V] in
lemma cushion_sym (Y : Finset V) (w : V → ℝ) (i j : V) :
    cushion Y w i j = cushion Y w j i := by
  by_cases e : i=j
  · subst i; rfl
  simp [cushion,e,Ne.symm e]

lemma cushion_act (Y : Finset V) (w : V → ℝ) (g : V → V → ℝ) :
    act (cushion Y w) g = ∑ i ∈ Y,w i*g i i := by
  simp [act,cushion,ite_mul]

def joined (D : Arcs V W) (C : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ e ∈ D.E,
    ((if D.fst e = i ∧ D.snd e = j then D.away C e else 0) +
      (if D.snd e = i ∧ D.fst e = j then D.away C e else 0))

omit [Fintype V] in
lemma joined_sym (D : Arcs V W) (C : Finset V) (i j : V) :
    joined D C i j = joined D C j i := by
  unfold joined
  simp only [Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by simp only [and_comm,add_comm]

lemma joined_act (D : Arcs V W) (C : Finset V) (g : V → V → ℝ) :
    act (joined D C) g = ∑ e ∈ D.E, D.away C e*(g (D.fst e) (D.snd e)+g (D.snd e) (D.fst e)) := by
  simp only [act,joined,Matrix.of_apply,sum_mul]
  simp_rw [sum_comm (t:=D.E)]
  refine sum_congr rfl fun e _ => ?_
  simp [add_mul,ite_mul,ite_and,sum_add_distrib,mul_add]

omit [Fintype V] in
lemma boundary (h : D.Pattern G Y C w δ) (u : V → ℝ) :
    (∑ e ∈ D.E,D.away C e*(u (D.fst e)*u (D.snd e)+u (D.snd e)*u (D.fst e))) ≤
      ∑ i ∈ Y\C, (w-D.pay) i * (u i*u i) := by
  let g := fun i => if i ∈ C then 0 else u i
  have eq (i : V) (hi : i ∈ C) : g i=0 := ite_eq_left hi
  have bound := h.outer g eq
  have a : ∑ i ∈ Y\C,(w-D.pay) i * (u i*u i) = ∑ i ∈ Y,(w i-D.pay i)*(g i)^2 := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=C) (fun i hi => by simp [eq i hi]),add_zero]
    exact sum_congr rfl fun i hi => by simp only [Pi.sub_apply,g,ite_eq_right (mem_sdiff.mp hi).2,pow_two]
  rw [a]
  simp only [sub_mul,sum_sub_distrib]
  rw [Arcs.pay,h.integrate]
  apply le_trans _ (sub_le_sub bound le_rfl)
  rw [← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl ?_)
  intro e he
  by_cases a : D.snd e ∈ C
  · simp only [Arcs.away,ite_eq_left a,Arcs.cost,eq _ a]; ring
  simp only [Arcs.away,ite_eq_right a,Arcs.cost,g,ite_eq_right (h.side e he)]
  ring

lemma psd_pair (h : D.Pattern G Y C w δ) :
    (cushion (Y\C) (w-D.pay)-joined D C).PosSemidef ∧
    (cushion (Y\C) (w-D.pay)+joined D C).PosSemidef := by
  constructor
  · refine psd (fun i j => by simp only [Matrix.sub_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R-A) g = act R g - act A g from by
      intros; simp only [act,Matrix.sub_apply,sub_mul,sum_sub_distrib],
      cushion_act,joined_act,sub_nonneg]
    exact boundary h _
  · refine psd (fun i j => by simp only [Matrix.add_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R+A) g = act R g + act A g from by
      intros; simp only [act,Matrix.add_apply,add_mul,sum_add_distrib],
      cushion_act,joined_act,← neg_le_iff_add_nonneg]
    have a := boundary h (fun i => |u i|)
    simp only [← abs_mul,abs_mul_self] at a
    apply le_trans _ a
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro e he
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ ((h.away_bounds C).1 e he)
    rw [neg_add]
    exact add_le_add (neg_le_abs _) (neg_le_abs _)

def gap (G : Web V) (i j : V) := 1-G.hit i j

lemma tens_gap (G : Web V) (Y : Finset V) (v : V → ℝ) :
    tens (cushion Y v) (cushion Y v) (gap G) = Arcs.gone G Y v := by
  rw [tens,cushion_act,Arcs.gone_rows]
  refine sum_congr rfl fun i _ => ?_
  rw [cushion_act,mul_sum]
  exact sum_congr rfl fun j _ => by
    by_cases a : G.link i j <;> simp [gap,Web.hit,a]

lemma row_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun i _ => f i) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  rfl

lemma col_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun _ j => f j) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  exact sum_congr rfl fun i _ => by rw [Arcs.cost,add_comm]

lemma join_const (D : Arcs V W) (C : Finset V) (x : ℝ) :
    act (joined D C) (fun _ _ => x) = 2*D.innerMass C*x := by
  rw [joined_act,← sum_mul,Arcs.innerMass]
  ring

omit [Fintype V] in
lemma joined_nonneg (h : D.Ready G Y) (C : Finset V) (i j : V) :
    0 ≤ joined D C i j := by
  simp only [joined,Matrix.of_apply]
  exact sum_nonneg fun e he => add_nonneg
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)

lemma act_minus (A : Matrix V V ℝ) (u v : V → V → ℝ) :
    act A (fun i j => u i j-v i j) = act A u-act A v := by
  simp only [act,mul_sub,sum_sub_distrib]

lemma tensor_return (h : D.Pattern G Y C w δ) :
    4*D.innerMass C ^ 2 ≤ 2*sq G Y (D.inLoad C)+Arcs.gone G (Y\C) (w-D.pay) := by
  obtain ⟨a,b⟩ := psd_pair h
  have z := tens_le a b (gap G)
  rw [tens_gap] at z
  let A := joined D C
  have q (i j : V) :
      2*D.innerMass C*1 - load G Y (D.inLoad C) i - load G Y (D.inLoad C) j ≤
      act A (fun k l => gap G i k * gap G j l) := by
    change 2*D.innerMass C*1 - (∑ k ∈ Y,D.inLoad C k * G.hit i k) -
      (∑ l ∈ Y,D.inLoad C l * G.hit j l) ≤ _
    rw [← join_const,← row_join h.toReady,← col_join h.toReady,← act_minus,← act_minus]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    apply mul_le_mul_of_nonneg_left _ (joined_nonneg h.toReady C k l)
    unfold gap
    linarith only [mul_nonneg (G.nn i k) (G.nn j l)]
  have t : act A (fun i j => 2*D.innerMass C*1 - load G Y (D.inLoad C) i -
      load G Y (D.inLoad C) j) ≤ Arcs.gone G (Y\C) (w-D.pay) := by
    apply le_trans _ z
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (q i j) (joined_nonneg h.toReady C i j)
  unfold A at t
  rw [act_minus,act_minus,join_const,row_join h.toReady,col_join h.toReady] at t
  rw [sq,rect_load]
  linarith only [t]

omit [Fintype V] in
lemma gone_cut (_nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G Y v = Arcs.gone G (Y\C) v + Arcs.gone G C v +
      2 * ∑ i ∈ Y\C,v i * holes G C v i := by
  have hh : ∑ i ∈ Y\C,v i * holes G C v i =
      (∑ i ∈ Y\C,v i)*(∑ i ∈ C,v i) - rect G C (Y\C) v v := by
    rw [rect_sym,rect_load,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sub,show (∑ i ∈ C,v i) - load G C v i = holes G C v i by
      linarith only [holes_add G C v i]]
  rw [hh,Arcs.gone,Arcs.gone,Arcs.gone,sq_split G sub,← sum_sdiff sub]
  ring

omit [Fintype V] in
lemma gone_increase (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v + 2*(∑ i ∈ Y\C,v i * holes G C v i) ≤ Arcs.gone G Y v := by
  have b : 0 ≤ Arcs.gone G C v := sub_nonneg.mpr (sq_upper _ (nv.mono sub))
  rw [gone_cut nv sub]
  linarith only [b]

omit [Fintype V] in
lemma gone_limit (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v ≤ Arcs.gone G Y v := by
  apply le_trans _ (gone_increase nv sub)
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (sum_nonneg fun i hi => mul_nonneg (nv _ (mem_sdiff.mp hi).1)
    (sum_nonneg fun j hj => nv j (sub (mem_filter.mp hj).1)))

theorem returned (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + D.innerMass C^2 ≤ D.returned G Y + Arcs.gone G Y (w-D.pay) / 4 := by
  have m : sq G Y (D.inLoad C) ≤ rect G Y Y (D.inLoad C) D.pay :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  linarith only [h.collect,m,tensor_return h,gone_limit (G:=G) h.residual h.sub]

theorem half (h : D.Pattern G Y C w δ) :
    D.total^2/2 + 3/4 * Arcs.gone G Y (w-D.pay) ≤ D.returned G Y + Arcs.gone G Y (w-D.pay) := by
  linarith only [returned h,sq_nonneg (D.total-2*D.innerMass C)]

/-- Residue of the points used as second endpoints in the clique. -/
def SpreadBound (D : Arcs V W) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ F ⊆ C, ∀ a : ℝ, let P := ∑ i ∈ F,D.pay i
    2*a*P-a^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-P^2/(1-δ) ≤ ∑ i ∈ F, (w-D.pay) i

omit [Fintype V] in
lemma support_paid (h : D.Pattern G Y C w δ) (s : F ⊆ C) :
    ∑ i ∈ F,D.pay i = ∑ e ∈ D.E,if D.snd e ∈ F then D.wt e else 0 := by
  let v : V → ℝ := fun i => if i ∈ F then 1 else 0
  have e : ∑ i ∈ Y,D.pay i*v i = ∑ i ∈ F,D.pay i := by
    rw [← sum_sdiff (s.trans h.sub),sum_eq_zero (s:=Y\F) (fun i hi => by
      simp [v,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,Arcs.pay,h.integrate]
  exact sum_congr rfl fun i hi => by
    simp only [Arcs.cost,v,ite_eq_right (fun e => h.side i hi (s e)),zero_add,mul_ite,mul_one,mul_zero]

omit [Fintype V] in
lemma norm_minor (pw : Positive Y w) (f x : V → ℝ) :
    2*(∑ i ∈ Y,x i*f i) - (∑ i ∈ Y,w i*(f i)^2) ≤ normCost Y w x := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have a := pw i hi
  apply (le_div_iff₀ a).mpr
  linarith only [sq_nonneg (w i*f i-x i)]

omit [Fintype V] in
theorem spread_of (h : D.Pattern G Y C w δ) (pw : Positive Y w)
    (ud : δ < 1) (t : V → ℝ) (nt : Nonneg Y t) (ub : ∀ i ∈ Y,t i ≤ 1)
    (off : ∀ i ∉ C,t i = 0)
    (p : ∀ v, normCost Y w (D.both v) - (∑ i ∈ Y,D.both v i*t i)^2/(1-δ) ≤
       normCost D.E D.wt v) : SpreadBound D Y C w δ := by
  intro F s a P
  let v := fun e => if D.snd e ∈ F then D.wt e else 2*a*D.away C e
  let f := fun i => if i ∈ C then if i ∈ F then (1:ℝ) else 0 else a
  have e : (∑ i ∈ Y, D.both v i*t i)^2 ≤ P^2 := by
    rw [h.integrate]
    unfold P
    rw [support_paid h s]
    apply pow_le_pow_left₀
    · refine sum_nonneg fun i hi => ?_
      unfold Arcs.cost v Arcs.away
      rw [off _ (h.side i hi),zero_add]
      by_cases b : D.snd i ∈ C
      · rw [ite_eq_left b,mul_zero]
        apply mul_nonneg _ (nt _ (h.right i hi))
        split; exact h.pos.nn i hi; exact le_rfl
      rw [off _ b,mul_zero]
    refine sum_le_sum fun i hi => ?_
    unfold Arcs.cost v Arcs.away
    rw [off _ (h.side i hi),zero_add]
    by_cases b : D.snd i ∈ C
    · rw [ite_eq_left b,mul_zero]
      split
      · exact mul_le_of_le_one_right (h.pos.nn i hi) (ub _ (h.right i hi))
      rw [zero_mul]
    rw [off _ b,mul_zero,ite_eq_right (fun e => b (s e))]
  have r : (∑ i ∈ Y, w i*(f i)^2) = (∑ i ∈ Y\C,w i)*a^2+∑ i ∈ F,w i := by
    rw [← sum_sdiff h.sub,sum_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2]
    rw [← sum_sdiff s,sum_eq_zero (s:=C\F) (fun i hi => by
      simp [f,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [f,s hi,hi]
  have q : 2*(∑ i ∈ Y,D.both v i*f i) - normCost D.E D.wt v =
      (1+2*a)*P+4*a^2*D.innerMass C := by
    unfold P
    rw [h.integrate,normCost,support_paid h s,Arcs.innerMass,mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have n := h.pos i hi
    simp only [v,Arcs.cost,f,Arcs.away,ite_eq_right (h.side i hi)]
    by_cases g : D.snd i ∈ F
    · rw [ite_eq_left g,ite_eq_left (s g),ite_eq_left g,ite_eq_left g,ite_eq_left (s g)]
      field_simp
      ring
    simp only [ite_eq_right g]
    split <;> field_simp <;> ring
  have j := norm_minor pw f (D.both v)
  rw [r] at j
  simp only [Pi.sub_apply,sum_sub_distrib]
  unfold P at *
  linarith only [p v,q,j,div_le_div_of_nonneg_right e (sub_nonneg.mpr ud.le)]

open Game617 Desk Soft

theorem obtain_strong (G : Web V) (pw : Positive Y w) (nl : Nonneg Y l)
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : V → ℝ) (a : ℝ) (D : Arcs V (V × V)), Chart G Y w l t g δ θ a D ∧
      SpreadBound D Y (part Y t) w δ := by
  have a (i : V) : 0 < stocked Y w i := by unfold stocked; split; exact pw _ ‹_›; norm_num
  have b (i : V) : 0 ≤ stocked Y l i := by unfold stocked; split; exact nl _ ‹_›; norm_num
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := (Projected.testing s (stocked Y w)).play (market G Y) a b θ
  have y : Play G Y (part Y t) (Y.filter (fun i => t i=1)) w l s θ u c t Q := ⟨h,ht,rfl,rfl⟩
  have B := record y pw
  refine ⟨_,_,_,_,B,spread_of B.pat pw ud t (fun i _ => h.cube.1 i) (fun i _ => h.cube.2 i)
    y.focus ?_⟩
  intro v
  apply le_trans _ (y.primal _ v)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) s (le_max_left ..))

open Arcs

omit [Fintype V] in
lemma split_return (h : D.Pattern G Y C w δ) :
    rect G C Y D.pay D.pay + (1/2)*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  let v := fun i => if i ∈ C then load G Y D.pay i else 0
  have a : (∑ i ∈ Y,D.pay i*v i) = rect G C Y D.pay D.pay := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=Y\C) (fun i hi => by simp [v,(mem_sdiff.mp hi).2]),
      zero_add,rect_load]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← a,Arcs.returned,rect_load,rect_load,gather_sum h.right,Arcs.inLoad,Arcs.pay,
    h.integrate,h.integrate,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp [Arcs.away,e,Arcs.cost,v,h.side i hi,Arcs.pay]
  have j := mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)
  unfold Arcs.pay at j
  simp only [Arcs.away,ite_eq_right e,Arcs.cost,v,Arcs.pay,ite_eq_right (h.side i hi)]
  linarith only [j]

omit [Fintype V] in
lemma mixed (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + (1/2)*sq G Y (D.inLoad C) +
      (3/2)*rect G Y C (D.inLoad C) D.pay ≤ D.returned G Y := by
  have r := split_return h
  rw [rect_right G h.sub C D.pay D.pay,rect_right G h.sub Y (D.inLoad C) D.pay] at r
  have s : rect G C C D.pay D.pay = (D.total-D.innerMass C)^2 := by
    rw [← sq, sq_full h.cl,h.in_clique]
  have a (T : Finset V) (v : V → ℝ) :
      rect G C T (D.inLoad C) v = 0 := by
    rw [rect_load]
    exact sum_eq_zero fun i hi => by rw [h.in_off i hi,zero_mul]
  have b (v : V → ℝ) : rect G Y C v (D.inLoad C) = 0 := by rw [rect_sym,a]
  have u : sq G Y (D.inLoad C) ≤ rect G Y (Y\C) (D.inLoad C) D.pay := by
    rw [sq,rect_right G h.sub,b,add_zero]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  have q : rect G Y C (D.inLoad C) D.pay ≤ rect G C (Y\C) D.pay D.pay := by
    rw [rect_left G h.sub,a,add_zero,rect_sym G C]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.in_bounds C i).2 (h.pay_nn _)) (G.nn _ _)
  linarith only [r,s,u,q]

lemma unit_mix {j x y L r : ℝ} (nx : 0 ≤ x) (ny : 0 ≤ y) (hx : x ≤ j) (hy : y ≤ j)
    (r0 : 0 ≤ r) (r1 : r ≤ 3/2) (r2 : r ≤ 4*L*j) :
    r*j ≤ 3/2*(j-x+(j-y))+4*L*x*y := by
  have u := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  rcases (nx.trans hx).eq_or_lt with e|pj
  · rw [← e,show x=0 by linarith,show y=0 by linarith]
    norm_num
  apply le_of_mul_le_mul_left _ pj
  linarith only [mul_le_mul_of_nonneg_left u r0,
    mul_le_mul_of_nonneg_right r2 (mul_nonneg nx ny),
    mul_le_mul_of_nonneg_left r1 (mul_nonneg pj.le (add_nonneg
      (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)))]

omit [Fintype V] in
lemma collect_scaled (h : D.Pattern G Y C w δ) {ρ r : ℝ}
    (p : 0 ≤ ρ) (nr : 0 ≤ r) (ur : r ≤ 3/2) (u : r ≤ 4*ρ*(D.total-D.innerMass C)) :
    r*(D.total-D.innerMass C)*D.innerMass C ≤
       3/2*rect G Y C (D.inLoad C) D.pay +
       2*ρ * ∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i) := by
  have t := boundary h (holes G C D.pay)
  let j := D.total-D.innerMass C
  have b (i : V) : 0 ≤ holes G C D.pay i ∧ holes G C D.pay i ≤ j := by
    refine ⟨sum_nonneg (fun _ _ => h.pay_nn _),?_⟩
    unfold j
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => h.pay_nn _)
  have e (i : V) : load G C D.pay i = j - holes G C D.pay i := by
    unfold j
    linarith only [h.in_clique,holes_add G C D.pay i]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity)))
  rw [Arcs.innerMass,rect_load,Arcs.inLoad,h.integrate,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Arcs.cost,e,e]
  have a := b (D.fst i)
  have c := b (D.snd i)
  unfold j at *
  rw [← Arcs.innerMass]
  linarith only [mul_le_mul_of_nonneg_left
    (unit_mix a.1 c.1 a.2 c.2 nr ur u) ((h.away_bounds C).1 _ hi)]

omit [Fintype V] in
lemma cross_bound (h : D.Pattern G Y C w δ) (y : SpreadBound D Y C w δ)
    {l : ℝ} (pl : 0 < l) (k : (∑ i ∈ Y\C,w i)-4*D.innerMass C ≤ l) :
    2*(1/l-1/(1-δ))*(∑ i ∈ Y\C, (w-D.pay) i * (holes G C D.pay i * holes G C D.pay i)) +
      Arcs.gone G (Y\C) (w-D.pay) ≤ Arcs.gone G Y (w-D.pay) := by
  rw [add_comm]
  apply le_trans _ (gone_increase h.residual h.sub)
  refine add_le_add le_rfl ?_
  rw [mul_assoc,mul_sum,mul_sum _ _ (2:ℝ),mul_sum]
  apply sum_le_sum
  intro i hi
  let z := holes G C D.pay i
  have e := y (missed G C i) (filter_subset ..) (z/l)
  have v : (1/l-1/(1-δ))*(z*z) ≤ holes G C (w-D.pay) i := by
    change 2*(z/l)*z-(z/l)^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-z^2/(1-δ) ≤ _ at e
    apply le_trans _ e
    have eq : (z/l)^2*l=z^2/l := by field_simp
    simp only [div_eq_mul_inv] at eq ⊢
    simp only [div_eq_mul_inv] at e
    linarith only [eq,mul_le_mul_of_nonneg_left k (sq_nonneg (z*l⁻¹))]
  have n := h.residual i (mem_sdiff.mp hi).1
  dsimp only [z] at v
  linarith only [mul_le_mul_of_nonneg_left v n]

theorem recover (h : D.Pattern G Y C w δ) (y : SpreadBound D Y C w δ)
    {l r : ℝ} (pl : 0 < l) (k : (∑ i ∈ Y\C,w i)-4*D.innerMass C ≤ l)
    (u : l ≤ 1-δ) (nr : 0 ≤ r) (ur : r ≤ 3/2)
    (cost : r*l*(1-δ) ≤ 4*(1-δ-l)*(D.total-D.innerMass C)) :
    (D.total-D.innerMass C)^2+D.innerMass C^2+r*(D.total-D.innerMass C)*D.innerMass C ≤
      D.returned G Y+Arcs.gone G Y (w-D.pay) := by
  have t := pl.trans_le u
  have c : r ≤ 4*(1/l-1/(1-δ))*(D.total-D.innerMass C) := by
    field_simp
    linarith only [cost]
  have b := collect_scaled h (sub_nonneg.mpr (one_div_le_one_div_of_le pl u)) nr ur c
  have n : 0 ≤ Arcs.gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  linarith only [mixed h,tensor_return h,cross_bound h y pl k,b,n]

namespace Gain
variable {z q j n l S u a : ℝ}

structure Data (z q j n l S u : ℝ) : Prop where
  size : j+n=q
  nj : 0 ≤ j
  nn : 0 ≤ n
  row : q ≤ z
  cap : z ≤ 0.224
  sig : 0.94 ≤ S
  cover : j ≤ l
  bound : l+4*n ≤ 4.001*z
  paid : j^2+n^2 ≤ u
  extra : 0 < l → ∀ r, 0 ≤ r → r ≤ 3/2 → r*l*S ≤ 4*(S-l)*j →
    j^2+n^2+r*j*n ≤ u

namespace Data
variable (dta : Data z q j n l S u)
include dta

lemma nq : 0 ≤ q := dta.size ▸ add_nonneg dta.nj dta.nn

lemma alternative :
    q^2 ≤ u+1/2*j*n ∨
      ∀ t : ℝ, q^2 ≤ u+(2-8*t)*j*n+4*t^2*l*n+4*j^2*n/S := by
  have ps : 0 < S := by linarith only [dta.sig]
  have ls : l ≤ S := by linarith only [dta.bound,dta.nn,dta.cap,dta.sig]
  have e : q^2=j^2+n^2+2*j*n := by rw [← dta.size]; ring
  rcases (dta.nj.trans dta.cover).eq_or_lt with el|pl
  · have z : j=0 := by linarith only [el,dta.nj,dta.cover]
    left; linarith only [dta.paid,e,congrArg (· * n) z]
  let r := 4*(S-l)*j/(l*S)
  have nr : 0 ≤ r := div_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ls)) dta.nj) (mul_pos pl ps).le
  rcases le_total (3/2:ℝ) r with h|h
  · left
    have c := dta.extra pl (3/2) (by norm_num) le_rfl (by
      rw [mul_assoc]; exact (le_div_iff₀ (mul_pos pl ps)).mp h)
    linarith only [e,c]
  right
  have c := dta.extra pl r nr h (by
    rw [mul_assoc]; exact (div_mul_cancel₀ _ (mul_pos pl ps).ne').le)
  intro t
  have hh : (8*t*j-4*t^2*l)-4*j^2/S ≤ r*j := by
    unfold r
    field_simp
    linarith only [mul_nonneg ps.le (sq_nonneg (j-t*l))]
  have g := mul_le_mul_of_nonneg_right hh dta.nn
  rw [sub_mul,div_mul_eq_mul_div] at g
  linarith only [c,e,g]

lemma flat : 4*j^2*n/S ≤ 0.142*q^2 := by
  have ps : 0 < S := by linarith only [dta.sig]
  apply (div_le_iff₀ ps).mpr
  have ez : 27*j^2*n ≤ 4*q^3 := by
    rw [← dta.size]
    linarith only [mul_nonneg (sq_nonneg (j-2*n)) (show 0 ≤ 4*j+n by
      linarith only [dta.nj,dta.nn])]
  linarith only [ez,mul_le_mul_of_nonneg_right (dta.row.trans dta.cap) (sq_nonneg q),
    mul_le_mul_of_nonneg_left dta.sig (sq_nonneg q),sq_nonneg q]

lemma wide : 2*q^2-0.394*q^2 ≤ z^2 + u := by
  have qz := pow_le_pow_left₀ dta.nq dta.row 2
  rcases dta.alternative with h|h
  · have e : 4*j*n ≤ q^2 := by rw [← dta.size]; linarith only [sq_nonneg (j-n)]
    linarith only [qz,h,e,sq_nonneg q]
  have e : (1/4)*l*n ≤ 0.251*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right dta.bound dta.nn,sq_nonneg (n-0.500125*z),sq_nonneg z]
  linarith only [qz,h (1/4),e,dta.flat,sq_nonneg q]

lemma tight (k : l+4*n ≤ a*z) (ua : a ≤ 3.2) :
    (2-0.185*(a-1))*q^2 ≤ z^2 + u := by
  have qz := pow_le_pow_left₀ dta.nq dta.row 2
  have nz := dta.nq.trans dta.row
  have cn : q+3*n ≤ a*z := by linarith only [dta.cover,k,dta.size]
  have gap : (z-q)*n ≤ (z^2-q^2)/2 := by
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [dta.nj,dta.size,dta.row] : 2*n ≤ z+q) (sub_nonneg.mpr dta.row)]
  rcases le_total a 1 with sa|la
  · have e : q ≤ a*z := by linarith only [cn,dta.nn]
    have h : (1-a)*q^2 ≤ (z-q)*q := by
      linarith only [mul_le_mul_of_nonneg_right e dta.nq,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr sa) (sub_nonneg.mpr dta.row)) dta.nq]
    rcases dta.alternative with r|r
    · linarith only [h,r,mul_nonneg dta.nq (sub_nonneg.mpr dta.row),mul_le_mul_of_nonneg_right cn dta.nq,dta.size,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sa nz) dta.nq,
        mul_le_mul_of_nonneg_left (by linarith only [dta.nj,dta.size] : n ≤ q)
          (sub_nonneg.mpr dta.row),gap,sq_nonneg (z-q),mul_nonneg nz (sub_nonneg.mpr dta.row),
        congrArg (·*n) dta.size,sq_nonneg n]
    have h' := r (1/2)
    have d : 4*j^2*n/S ≤ j*n := by
      apply (div_le_iff₀ (by linarith only [dta.sig] : 0 < S)).mpr
      linarith only [mul_le_mul_of_nonneg_right (show 4*j ≤ S by
          linarith only [dta.size,dta.nn,dta.sig,dta.cap,dta.row]) (mul_nonneg dta.nj dta.nn)]
    linarith only [h',h,d,mul_le_mul_of_nonneg_right k dta.nn,congrArg (·*n) dta.size,
      gap,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sa nz) dta.nn,
      sq_nonneg (z-q),mul_nonneg dta.nq (sub_nonneg.mpr dta.row),sq_nonneg n]
  have dg : 0.185*(a-1)*(z^2-q^2) ≤ (z^2-q^2)/2 := by
    linarith only [mul_le_mul_of_nonneg_right ua (sub_nonneg.mpr qz),qz]
  rcases dta.alternative with r|r
  · have h : j*n ≤ z*n := mul_le_mul_of_nonneg_right (by linarith only [dta.size,dta.nn,dta.row]) dta.nn
    linarith only [h,dg,r,mul_nonneg dta.nq (sub_nonneg.mpr dta.row),mul_le_mul_of_nonneg_right cn nz,
      mul_le_mul_of_nonneg_left la (sq_nonneg z),sq_nonneg (z-q),qz]
  have d : 4*j^2*n/S ≤ j*n := by
    apply (div_le_iff₀ (by linarith only [dta.sig] : 0 < S)).mpr
    linarith only [mul_le_mul_of_nonneg_right (show 4*j ≤ S by
        linarith only [dta.size,dta.nn,dta.sig,dta.cap,dta.row]) (mul_nonneg dta.nj dta.nn)]
  have t : (a-1)*z*n-3*n^2 ≤ 0.185*(a-1)*z^2 := by
    linarith only [mul_nonneg (sq_nonneg z) (mul_nonneg (sub_nonneg.mpr la)
        (sub_nonneg.mpr ua)),sq_nonneg ((a-1)*z-6*n),mul_nonneg (sub_nonneg.mpr la) (sq_nonneg z)]
  linarith only [r (1/2),d,t,dg,gap,mul_le_mul_of_nonneg_right k dta.nn,congrArg (·*n) dta.size]

end Data
end Gain

theorem gain {z : ℝ} (h : D.Pattern G Y C w δ) (s : SpreadBound D Y C w δ)
    (ud : δ ≤ 0.06) (qz : D.total ≤ z) (uz : z ≤ 0.224)
    (sz : (∑ i ∈ Y\C,w i) ≤ 4.001*z) :
    Gain.Data z D.total (D.total-D.innerMass C) (D.innerMass C)
      ((∑ i ∈ Y\C,w i)-4*D.innerMass C) (1-δ)
      (D.returned G Y + Arcs.gone G Y (w-D.pay)) := by
  have nn : 0 ≤ D.innerMass C := sum_nonneg (h.away_bounds C).1
  have nj : 0 ≤ D.total-D.innerMass C := by
    rw [← h.in_clique]
    exact sum_nonneg fun _ _ => h.pay_nn _
  refine ⟨by ring,nj,nn,qz,uz,by linarith only [ud],by linarith only [h.count],
    by linarith only [sz],?_,?_⟩
  · have a : 0 ≤ Arcs.gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ h.residual)
    linarith only [returned h,a]
  · intro pl r nr ur hr
    exact recover h s pl le_rfl (by linarith only [ud,uz,sz,nn]) nr ur hr

open Arcs

omit [Fintype V] in
lemma thin (h : D.Pattern G Y C w δ) (s : SpreadBound D Y C w δ)
    {q : ℝ} (p : 0 < q) (u : q ≤ D.total) (uq : q ≤ 1-δ) :
    ∃ E : Arcs V W, E.Pattern G Y C w δ ∧ SpreadBound E Y C w δ ∧ E.total = q ∧
      ∀ f, Nonneg Y f → D.margin Y w f ≤ E.margin Y w f := by
  have dz := p.trans_le u
  let t := q/D.total
  have g : t ≤ 1 := (div_le_one dz).mpr u
  have pt : 0 < t := div_pos p dz
  have ps := p.trans_le uq
  refine ⟨D.scale t,h.scale (by linarith) pt g,?_,?_,?_⟩
  · have e : (D.scale t).innerMass C = t*D.innerMass C := by
      unfold innerMass
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : D.snd i ∈ C <;> simp [away,Arcs.scale,hi]
    have l : t*((∑ i ∈ Y\C,w i)-4*D.innerMass C) ≤
        (∑ i ∈ Y\C,w i)-4*(D.scale t).innerMass C := by
      rw [e]
      have nn : 0 ≤ D.innerMass C := sum_nonneg (h.away_bounds C).1
      linarith only [mul_le_of_le_one_left
        (show 0 ≤ ∑ i ∈ Y\C,w i by linarith only [h.count,dz,nn]) g]
    intro F sub a
    have b := s F sub a
    dsimp only at b ⊢
    simp only [Pi.sub_apply,scale_pay,sum_sub_distrib,← mul_sum] at b ⊢
    let P := ∑ i ∈ F,D.pay i
    have n : 0 ≤ P := sum_nonneg fun i _ => h.pay_nn _
    have m : t*P ≤ 1-δ := by
      apply le_trans _ uq
      rw [← div_mul_cancel₀ q dz.ne']
      refine mul_le_mul_of_nonneg_left ?_ pt.le
      apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => h.pay_nn _)
      rw [h.in_clique]
      exact sub_le_self _ (sum_nonneg (h.away_bounds C).1)
    have y : t*(P^2/(1-δ))-(t*P)^2/(1-δ) ≤ (1-t)*P := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg (sub_nonneg.mpr g) n)]
    have nn : P ≤ ∑ i ∈ F,w i := sum_le_sum fun i hi => sub_nonneg.mp (h.residual _ (h.sub (sub hi)))
    dsimp only [P] at y
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg a),
      mul_le_mul_of_nonneg_left b pt.le,y,mul_le_mul_of_nonneg_left nn (sub_nonneg.mpr g)]
  · rw [scale_total]; exact div_mul_cancel₀ _ dz.ne'
  intro f nf
  refine sum_le_sum fun i hi => ?_
  rw [scale_pay]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_of_le_one_left (h.pay_nn _) g) _) (nf _ hi)

end Savings

end
end Packet617

/- Permit continuous dependence of the prices on the proposed supporting clique. -/

namespace Game617
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {w : I → ℝ}
namespace Tester
variable (S : Tester I)
lemma payoff_adaptive (E : Finset (I × I)) (w : I → ℝ) {r : (I → ℝ) → I → ℝ} (hr : Continuous r) :
    Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
      S.payoff E w (r p.2.2) p.1 p.2.1 p.2.2) := by
  unfold payoff spend volume value price
  apply Continuous.add
  · fun_prop
  refine continuous_finsetSum _ fun e _ => Continuous.mul (Continuous.sub ?_ ?_) ?_
  · fun_prop
  · exact (S.cpair e).comp (by fun_prop :
      Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
        (p.2.2,p.2.1.2)))
  · fun_prop

lemma decision_adaptive {r : (I → ℝ) → I → ℝ} (hr : Continuous r) (θ : ℝ) :
    Continuous (fun p : ((I → ℝ) × Moment I) × (I → ℝ) × (I → ℝ) =>
      S.decision (r p.2.1) θ p.1 p.2.1 p.2.2) := by
  unfold decision coeff
  refine continuous_finsetSum _ fun i _ => ?_
  have e : Continuous (fun p : ((I → ℝ) × Moment I) × (I → ℝ) × (I → ℝ) =>
      S.diag p.2.1 i p.1.2) := (S.cdiag i).comp (by fun_prop :
        Continuous (fun p : ((I → ℝ) × Moment I) × (I → ℝ) × (I → ℝ) => (p.2.1,p.1.2)))
  fun_prop

lemma adaptive (E : Finset (I × I)) (pw : ∀ i, 0 < w i) {r : (I → ℝ) → I → ℝ} (hr : Continuous r) (nr : ∀ t i, 0 ≤ r t i) (θ : ℝ) :
    ∃ u c t Q, S.Equil E w (r t) θ u c t Q := by
  have pc := (ceiling_pos pw).le
  obtain ⟨u,h,⟨c,Q⟩,⟨a,b⟩,t,l,u1,d1,t1⟩ := saddle_point
    (Set.Icc 0 (fun _ : I × I => ceiling w)) (fees w (ceiling w) ×ˢ domain w (ceiling w))
    (Set.Icc 0 (fun _ : I => (1:ℝ))) (convex_Icc ..)
    ((fees_convex ..).prod (domain_convex ..)) (convex_Icc ..)
    isCompact_Icc ((fees_compact pw _).prod (domain_compact pw _)) isCompact_Icc
    ⟨0,le_rfl,fun _ => pc⟩ ⟨(0,0),fees_zero w pc,domain_zero w pc⟩
    ⟨0,le_rfl,fun _ => zero_le_one⟩
    (fun u p t => S.payoff E w (r t) u p t) (fun p t => S.decision (r t) θ p t)
    (S.payoff_adaptive E w hr) (S.decision_adaptive hr θ)
    (fun u v p t => S.payoff_left E w (r t) u v p t)
    (fun u p q t => S.payoff_right E w (r t) u p q t)
    (fun p t => S.decision_combo (r t) θ p t)
  exact ⟨u,c,t,Q,pw,nr t,h,a,b,l,u1,fun d hd R hR => d1 (d,R) ⟨hd,hR⟩,
    S.chooses_self E (r t) θ c t Q l t1⟩



end Tester
end
end Game617

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Track
open Game617 Desk Soft Savings
variable [Fintype V] 

theorem acquire (G : Web V) (pw : Positive Y w) (L : (V → ℝ) → V → ℝ) (ct : Continuous L)
    (nl : ∀ t, Nonneg Y (L t))
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : V → ℝ) (a : ℝ) (D : Arcs V (V × V)), Chart G Y w (L t) t g δ θ a D ∧
      SpreadBound D Y (part Y t) w δ := by
  have a (i : V) : 0 < stocked Y w i := by unfold stocked; split; exact pw _ ‹_›; norm_num
  have b (t : V → ℝ) (i : V) : 0 ≤ stocked Y (L t) i := by
    unfold stocked; split; exact nl t _ ‹_›; norm_num
  have c : Continuous fun t => stocked Y (L t) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ Y
    · simp only [stocked,hi,ite_true]
      fun_prop
    simp only [stocked,hi,ite_false]
    fun_prop
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := (Projected.testing s (stocked Y w)).adaptive (market G Y) a c b θ
  have y : Play G Y (part Y t) (Y.filter (fun i => t i=1)) w (L t) s θ u c t Q := ⟨h,ht,rfl,rfl⟩
  have B := record y pw
  refine ⟨_,_,_,_,B,spread_of B.pat pw ud t (fun i _ => h.cube.1 i) (fun i _ => h.cube.2 i)
    y.focus ?_⟩
  intro v
  apply le_trans _ (y.primal _ v)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) s (le_max_left ..))


variable {z γ ν β c k s j n : ℝ} {i : V}
open Arcs

def front (G : Web V) (Y : Finset V) (w t : V → ℝ) := holes G Y (main w t)
def deep (G : Web V) (Y : Finset V) (w t : V → ℝ) (z : ℝ) :=
  fun i => max 0 (front G Y w t i-z)
def price (G : Web V) (X Y : Finset V) (w l : V → ℝ) (z γ ν β : ℝ) (t : V → ℝ) :=
  fun i => γ*(l i-1)+ν*surplus G X w z i+β*deep G Y w t z i

omit [Fintype V] in
lemma continuous_price (G : Web V) (X Y : Finset V) (w l : V → ℝ) (z γ ν β : ℝ) :
    Continuous (price G X Y w l z γ ν β) := by
  unfold price deep front holes main Projected.piece
  fun_prop

omit [Fintype V] in
lemma front_eq (d : Cut Y t) (w : V → ℝ) (G : Web V) (i : V) :
    front G Y w t i = holes G (part Y t) (main w t) i := by
  unfold front holes
  have s : missed G (part Y t) i ⊆ missed G Y i := filter_subset_filter _ (part_sub ..)
  rw [← sum_sdiff s]
  have e (j : V) (hj : j ∈ missed G Y i\missed G (part Y t) i) : main w t j = 0 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    have h : j ∉ part Y t := fun u => b (mem_filter.mpr ⟨u,(mem_filter.mp a).2⟩)
    simp [main,Projected.piece,d.on_part h]
  rw [sum_eq_zero e,zero_add]

omit [Fintype V] in
lemma main_le (d : Cut Y t) (pw : Nonneg Y w) {i : V} (hi : i ∈ Y) : main w t i ≤ w i :=
  mul_le_of_le_one_right (pw _ hi) (d.ub _)

omit [Fintype V] in
lemma front_zero (d : Cut Y t) (cl : Full G (part Y t)) (w : V → ℝ)
    (hi : i ∈ part Y t) : front G Y w t i = 0 := by
  rw [front_eq d,holes]
  exact sum_eq_zero fun j hj =>
    ((mem_filter.mp hj).2 (cl i hi j (mem_filter.mp hj).1)).elim

omit [Fintype V] in
lemma deep_zero (d : Cut Y t) (cl : Full G (part Y t)) (w : V → ℝ) (nz : 0 ≤ z)
    (hi : i ∈ part Y t) : deep G Y w t z i = 0 := by
  unfold deep
  rw [front_zero d cl w hi,max_eq_left (by linarith : 0-z ≤ 0)]

omit [Fintype V] in
lemma deep_bound (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) (i : V) :
    deep G Y w t z i ≤ holes G (part Y t) (w-D.pay) i := by
  unfold deep
  rw [front_eq d]
  let C := part Y t
  have a : holes G C (main w t) i ≤ holes G C w i :=
    sum_le_sum fun _ hj => main_le d pw (h.sub (mem_filter.mp hj).1)
  have b : holes G C D.pay i ≤ z := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (show missed G C i ⊆ C from filter_subset ..) fun _ _ _ => h.pay_nn _)
    rw [h.in_clique]
    exact le_trans (sub_le_self _ (sum_nonneg (h.away_bounds C).1)) q
  apply max_le
  · exact sum_nonneg fun _ hj => h.residual _ (h.sub (mem_filter.mp hj).1)
  dsimp only [C] at *
  simp only [holes,Pi.sub_apply,sum_sub_distrib] at a b ⊢
  linarith only [a,b]

omit [Fintype V] in
lemma cross (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) :
    D.margin Y w (deep G Y w t z) ≤
      ∑ i ∈ Y\part Y t, (w-D.pay) i * holes G (part Y t) (w-D.pay) i := by
  rw [margin,← sum_sdiff h.sub,sum_eq_zero (s:=part Y t) fun i hi => by
    rw [deep_zero d h.cl w (h.total_nn.trans q) hi,mul_zero],add_zero]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (deep_bound h d pw q i) (h.residual _ (mem_sdiff.mp hi).1)

lemma paid (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) :
    (D.total-D.innerMass (part Y t))^2 + D.innerMass (part Y t)^2 +
      2*D.margin Y w (deep G Y w t z) ≤ D.returned G Y+gone G Y (w-D.pay) := by
  let C := part Y t
  have a : 0 ≤ gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  have b : 0 ≤ rect G Y C (D.inLoad C) D.pay :=
    rect_nn G (fun i _ => (h.in_bounds C i).1) (fun i _ => h.pay_nn i)
  dsimp only [C] at a b
  linarith only [a,b,cross h d pw q,gone_increase (G:=G) h.residual h.sub,
    mixed h,tensor_return h]

lemma simple (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) :
    1.5*D.total^2+2*D.margin Y w (deep G Y w t z) ≤
      z^2+D.returned G Y+gone G Y (w-D.pay) := by
  linarith only [pow_le_pow_left₀ h.total_nn q 2,paid h d pw q,
    sq_nonneg (D.total-2*D.innerMass (part Y t))]

lemma refine_price (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) (kz : (∑ i ∈ Y\part Y t,w i) ≤ s*z) (hi : s ≤ 2.25) :
    (2-(2/3)*(s-1))*D.total^2+2*D.margin Y w (deep G Y w t z) ≤
      z^2+D.returned G Y+gone G Y (w-D.pay) := by
  have m : D.total+3*D.innerMass (part Y t) ≤ s*z := h.count.trans kz
  have v := mul_le_mul_of_nonneg_right hi (mul_nonneg (sub_nonneg.mpr q) h.total_nn)
  linarith only [v,paid h d pw q,mul_le_mul_of_nonneg_right m h.total_nn,
    sq_nonneg (D.innerMass (part Y t)),sq_nonneg (z-D.total),mul_nonneg h.total_nn (sub_nonneg.mpr q)]

omit [Fintype V] in
lemma paid_eq (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (z γ ν β : ℝ) :
    D.margin Y w (price G X Y w l z γ ν β t) =
      γ*D.defect Y w l + ν*D.margin Y w (surplus G X w z)+β*D.margin Y w (deep G Y w t z) := by
  unfold margin defect price
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
lemma priced {L : V → ℝ} (h : Chart G Y w L t g δ θ A₀ D) :
    A₀+(∑ i ∈ part Y t,main w t i*L i)+(∑ i ∈ tail Y t,rem w t i*(g i+L i)) ≤
      D.total + D.margin Y w L := by
  have e : D.margin Y w L = (∑ i ∈ Y,w i*L i)-(∑ i ∈ Y,D.pay i*L i) := by
    rw [margin,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sub_mul .. 
  simp only [mul_add,sum_add_distrib]
  linarith only [h.value,h.cut.split w L,e]

end Track

namespace Infer
open Arcs Track Soft Game617
variable {z γ ν β c k e T E P J H R : ℝ} {i : V}

/-- An individual dual test, with pointwise excess length and degree. -/
structure Point (δ z γ ν β c k e P B F J u h f r : ℝ) : Prop where
  zero : 0 ≤ f
  full : f ≤ c
  length : 0 ≤ u
  extra : 0 ≤ h
  common : f*(c+2*e-2*z-f-h) ≤ J
  cap : r ≤ 1-(γ*u+ν*h+β*max 0 (f-z))
  large : r ≤ 0.75001 - (γ*u+ν*h+β*max 0 (f-z))/2
  test : ∀ κ b : ℝ, 0 < κ → κ ≤ b → c ≤ b → 1-δ+F ≤ b →
    denom b κ f * (r-P/κ) ≤ κ*(1-f/b)*(1-(γ*u+ν*h+β*max 0 (f-z)))+B

structure Plan (G : Web V) (X Y : Finset V) (w l t g : V → ℝ)
    (δ z γ ν β c k e T E P J H : ℝ) (D : Arcs V W) : Prop where
  survey : Survey G X Y w l t δ c k (1+e) T
  book : Chart G Y w (price G X Y w l z γ ν β t) t g δ 0.49998 P D
  tube : Savings.SpreadBound D Y (part Y t) w δ
  nz : 0 ≤ z
  nγ : 0 ≤ γ
  nν : 0 ≤ ν
  nβ : 0 ≤ β
  edge : c+k=1+z
  low : ∀ i ∈ X, 1+z ≤ load G X w i
  high : (∑ i ∈ X,w i * surplus G X w z i) ≤ H
  len : lengthCost (part Y t) (main w t) l = E
  gap : (∑ i ∈ part Y t, main w t i * surplus G X w z i) = J
  bad : D.total+D.margin Y w (price G X Y w l z γ ν β t) < z

namespace Plan

variable (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

lemma pos : Positive Y w := m.survey.pos.mono m.survey.sub
lemma wc : Positive (part Y t) (main w t) := main_pos m.pos _
lemma wk : Positive (tail Y t) (rem w t) := rem_pos m.pos _
lemma nc : 0 ≤ c := m.survey.mass ▸ m.wc.nn.sum
lemma nk : 0 ≤ k := m.survey.other ▸ m.wk.nn.sum
lemma nP : 0 ≤ P := le_trans (sum_nonneg fun i hi =>
  mul_nonneg (m.wc.nn i hi) (m.book.positive _ (part_sub _ _ hi))) m.book.allocated
lemma nE : 0 ≤ E := m.len ▸ len_nonneg m.wc.nn fun i hi =>
  m.survey.len i (m.survey.sub (part_sub _ _ hi))
lemma nH : Nonneg X (surplus G X w z) := fun _ hi => sub_nonneg.mpr (m.low _ hi)
lemma nJ : 0 ≤ J := m.gap ▸ sum_nonneg fun _ hi =>
  mul_nonneg (m.wc.nn _ hi) (m.nH _ (m.survey.sub (part_sub _ _ hi)))
lemma degree : (∑ i ∈ tail Y t,rem w t i * surplus G X w z i) ≤ H-J := by
  rw [le_sub_iff_add_le',← m.gap,m.book.cut.split]
  exact le_trans (sum_le_sum_of_subset_of_nonneg m.survey.sub fun _ hi _ =>
    mul_nonneg (m.survey.pos.nn _ hi) (m.nH _ hi)) m.high
lemma length : (∑ i ∈ tail Y t,rem w t i * (l i-1)) ≤ T-E := by
  rw [le_sub_iff_add_le',← m.len,lengthCost]
  rw [m.book.cut.split w (fun i => l i-1)]
  exact m.survey.up
lemma nL : Nonneg Y (price G X Y w l z γ ν β t) :=
  fun i hi => add_nonneg (add_nonneg
    (mul_nonneg m.nγ (sub_nonneg.mpr (m.survey.len i (m.survey.sub hi))))
    (mul_nonneg m.nν (m.nH i (m.survey.sub hi)))) (mul_nonneg m.nβ (le_max_left ..))
lemma paid : ∑ i ∈ part Y t,main w t i * price G X Y w l z γ ν β t i = γ*E+ν*J := by
  rw [← m.len,← m.gap,lengthCost,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  unfold price
  rw [deep_zero m.book.cut m.book.cl w m.nz hi]
  ring
lemma nB : 0 ≤ γ*E+ν*J := add_nonneg (mul_nonneg m.nγ m.nE) (mul_nonneg m.nν m.nJ)
lemma last : (∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i)) +
    P+(γ*E+ν*J) ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t) := by
  rw [← m.paid]
  linarith only [priced m.book]
lemma cost : 0.24999*k + P+(γ*E+ν*J) +
     (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 < z := by
  have v : 0.24999*k + (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 ≤
      ∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i) := by
    rw [← m.survey.other,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (m.book.large i hi) (m.wk.nn _ hi)]
  linarith only [v,m.last,m.bad]
lemma budget : 0.24999*k + P+(γ*E+ν*J) < z := by
  have t : 0 ≤ ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i :=
    sum_nonneg fun i hi => mul_nonneg (m.wk.nn _ hi) (m.nL _ (tail_sub _ _ hi))
  linarith only [m.cost,t]

lemma length_surcharge :
    γ*(∑ i ∈ tail Y t,rem w t i * (l i - 1)) ≤ 2*(z-0.24999*k-P-γ*E-ν*J) := by
  have g : γ*(∑ i ∈ tail Y t,rem w t i * (l i - 1)) ≤
      ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (m.wk.nn _ hi)
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg m.nν (m.nH i (m.survey.sub (tail_sub _ _ hi))))) (le_add_of_nonneg_right
        (mul_nonneg m.nβ (le_max_left ..)))
  linarith only [g,m.cost]

lemma outer :
    (∑ i ∈ Y\part Y t,w i) ≤ k := by
  have d := m.book.cut.rest w (fun _ => 1)
  simp only [mul_one,m.survey.other] at d
  have u : 0 ≤ ∑ i ∈ part Y t,rem w t i := sum_nonneg fun i hi =>
    mul_nonneg (m.pos.nn _ (part_sub _ _ hi)) (sub_nonneg.mpr (m.book.cut.ub i))
  linarith only [d,u]

lemma small : k ≤ 4.001*z := by
  linarith only [m.budget,m.nk,m.nP,m.nB]

lemma high_cost (hi : i ∈ tail Y t) :
    1 ≤ 4.001*g i+2.001*price G X Y w l z γ ν β t i := by
  linarith only [m.book.large i hi,m.nL i (tail_sub _ _ hi)]

lemma narrow : variance Y w t ≤ 1.001*z := by
  let L := price G X Y w l z γ ν β t
  apply m.book.cut.var w m.pos.nn (fun i => g i + L i)
    (fun i hi => add_nonneg (m.book.positive _ hi) (m.nL _ hi))
  · rw [← m.book.cut.split w (fun i => g i+L i)]
    have b : (∑ i ∈ part Y t,main w t i * (g i + L i)) ≤ P+(γ*E+ν*J) := by
      simp only [mul_add,sum_add_distrib]
      exact add_le_add m.book.allocated m.paid.le
    have a := m.last.trans m.bad.le
    dsimp only [L] at *
    linarith only [a,b]
  intro i hi
  unfold L
  linarith only [m.high_cost hi,m.nL _ (tail_sub _ _ hi)]

lemma variance_small : variance Y w t ≤ 4.001*P+2.001*(γ*E+ν*J) := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left m.book.allocated
    (by norm_num : (0:ℝ)≤4.001)) (mul_le_mul_of_nonneg_left m.paid.le (by norm_num : (0:ℝ)≤2.001)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  change w i * t i * _ ≤ _
  rw [show w i*t i = main w t i by rfl,mul_left_comm (4.001:ℝ),mul_left_comm (2.001:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (m.wc.nn _ hi)
  have q := part_sub _ _ hi
  rcases (m.book.cut.ub i).eq_or_lt with u|u
  · linarith only [u,m.book.positive i q,m.nL i q]
  linarith only [m.high_cost (mem_filter.mpr ⟨q,u⟩),m.book.cut.nn i]

lemma point (hi : i ∈ tail Y t) :
    Point δ z γ ν β c k e P (γ*E+ν*J) (variance Y w t) J (l i-1)
      (surplus G X w z i) (front G Y w t i)
      (1-g i-price G X Y w l z γ ν β t i) := by
  have yi := tail_sub _ _ hi
  let C := part Y t
  let F := missed G C i
  have s : F ⊆ C := filter_subset ..
  have fe := front_eq m.book.cut w G i
  refine ⟨?_,?_,sub_nonneg.mpr (m.survey.len i (m.survey.sub yi)),m.nH i (m.survey.sub yi),
    ?_,?_,?_,?_⟩
  · rw [fe]
    exact sum_nonneg (m.wc.nn.mono s)
  · rw [fe,← m.survey.mass]
    exact sum_le_sum_of_subset_of_nonneg s fun _ hj _ => m.wc.nn _ hj
  · have a := m.survey.common m.low hi
    dsimp only at a
    rw [fe,← m.gap]
    linarith only [a]
  · unfold price deep
    linarith only [m.book.positive i yi]
  · have a := m.book.large _ hi
    unfold price deep at a ⊢
    linarith only [a]
  intro κ b pk u hc hb
  let L := price G X Y w l z γ ν β t
  have a := m.book.sharp _ yi κ b pk u (m.survey.mass.le.trans hc) hb
  have b : (∑ j ∈ F,main w t j * L j) ≤ γ*E+ν*J := by
    apply le_trans _ m.paid.le
    exact sum_le_sum_of_subset_of_nonneg s fun _ hj _ =>
      mul_nonneg (m.wc.nn _ hj) (m.nL _ (part_sub _ _ hj))
  dsimp only [L,F,C] at b
  simp only [mul_sub _ (1-price _ _ _ _ _ _ _ _ _ _ _) _,sum_sub_distrib,← sum_mul] at a
  unfold price deep at a b ⊢
  rw [fe] at a ⊢
  unfold denom holes at a ⊢
  linarith only [a,b]

def exact0 (f : ℝ) : ℝ := if f=0 then 1 else 0

lemma variance_dual (a : ℝ) :
    variance Y w t ≤
      a^2*(∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i)) +
      (1-a)^2*(4.001*P+2.001*(γ*E+ν*J)) := by
  let L := price G X Y w l z γ ν β t
  have r : (∑ i ∈ part Y t,rem w t i) ≤
      ∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i) := by
    rw [m.book.cut.rem_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (part_sub Y t) ?_)
    · exact sum_le_sum fun i hi => by
        rw [front_zero m.book.cut m.book.cl w hi]; simp [exact0]
    intro i hi _
    exact mul_nonneg (mul_nonneg (m.pos.nn _ hi) (sub_nonneg.mpr (m.book.cut.ub _))) (by
      unfold exact0; split <;> norm_num)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left r (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m.book.allocated
    (by norm_num : (0:ℝ)≤4.001)) (mul_le_mul_of_nonneg_left m.paid.le (by norm_num : (0:ℝ)≤2.001)))
      (sq_nonneg _)))
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have s := part_sub _ _ hi
  have n := m.pos.nn i s
  have y := m.wc.nn i hi
  have n₁ := m.book.positive i s
  have n₂ := m.nL i s
  rcases (m.book.cut.ub i).eq_or_lt with b|b
  · change w i*t i*(1-t i) ≤ _
    rw [b,sub_self,mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg n (sub_nonneg.mpr (m.book.cut.ub _))))
      (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg y n₁))
        (mul_nonneg (by norm_num) (mul_nonneg y n₂))))
  have g := m.high_cost (i:=i) (mem_filter.mpr ⟨s,b⟩)
  have e := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg (1-a)) y)
  unfold main Projected.piece at e ⊢
  unfold rem
  linarith only [e,mul_nonneg n (sq_nonneg (t i-a))]

lemma full_var : variance Y w t ≤ k := by
  have j : (∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i)) ≤ k := by
    rw [← m.survey.other]
    refine sum_le_sum fun i hi => mul_le_of_le_one_right (m.wk.nn i hi) ?_
    unfold exact0; split <;> norm_num
  linarith only [m.variance_dual 1,j]

lemma positive : 0 < z := by linarith only [m.nk,m.budget,m.nP,m.nB]
lemma zBound : D.total ≤ z :=
  le_trans (le_add_of_nonneg_right (m.book.pat.margin_nn m.nL)) m.bad.le
lemma cnt : J ≤ H := by
  have n : 0 ≤ ∑ i ∈ tail Y t,rem w t i * surplus G X w z i :=
    sum_nonneg fun _ hi => mul_nonneg (m.wk.nn _ hi) (m.nH _ (m.survey.sub (tail_sub _ _ hi)))
  linarith only [n,m.degree]
lemma et : E ≤ T := by
  have n : 0 ≤ ∑ i ∈ tail Y t,rem w t i * (l i-1) :=
    sum_nonneg fun _ hi =>
      mul_nonneg (m.wk.nn _ hi) (sub_nonneg.mpr (m.survey.len _ (m.survey.sub (tail_sub _ _ hi))))
  linarith only [n,m.length]

end Plan

open Strong Sample

structure Rates where
  S : ℝ := 0
  B : ℝ := 0
  Q : ℝ := 0
  O : ℝ := 0
  L : ℝ := 0
  H : ℝ := 0
  Y : ℝ := 0
  V : ℝ := 0

def Rates.Good (a : Rates) := 0 ≤ a.S ∧ 0 ≤ a.B ∧ 0 ≤ a.Q ∧ 0 ≤ a.O ∧ 0 ≤ a.L ∧
    0 ≤ a.H ∧ 0 ≤ a.Y ∧ 0 ≤ a.V

def priceCap (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+a.Q*c) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+a.O*c) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F

def bill (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*sqFee δ c k T E f u x s + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u)-a.V*Plan.exact0 f

def Claim (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) ∧
      k*(r-bill a δ γ c k T E u h f x y s t) + priceCap a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B

namespace Plan
variable (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

def rate (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  bill a δ γ c k T E (l i-1) (surplus G X w z i) (front G Y w t i) (x i) (y i) (p i) (q i)

lemma sum_rate {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (n : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Bonus G X Y w t p c (1+e) z a.Q) (q' : Bonus G X Y w t q c (1+e) z a.O) :
    (∑ i ∈ tail Y t,rem w t i * rate G X Y w l t δ z γ c k T E a x y p q i) ≤
      priceCap a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold priceCap
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (m.survey.square n u p' m.len) as')
    (mul_le_mul_of_nonneg_left (m.survey.box_bound n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show γ*(∑ i ∈ tail Y t,rem w t i * (l i-1)) ≤
      2*(z-0.24999*k-P-(γ*E+ν*J)) by linarith only [m.length_surcharge]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold rate bill
    rw [front_eq m.book.cut]
    ring)

theorem apply_claim (pk : 0 < k) {a : Rates}
    (claim : Claim a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2 _ _ _ _ (m.point hi)
  let cap := priceCap a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H
  let cost := rate G X Y w l t δ z γ c k T E a x y p q
  have bp : Bonus G X Y w t p c (1+e) z a.Q := by
    refine ⟨claim.1.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Bonus G X Y w t q c (1+e) z a.O := by
    refine ⟨claim.1.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    m.sum_rate claim.1 nx ux ny uy bp bq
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

lemma outside_price : 0 ≤ (1-δ)*c*(1-c)+δ*(2*c+T)*E := by
  have p : Bonus G X Y w t (fun _ => 0) c (1+e) z 0 := ⟨le_rfl,fun i _ => by simp⟩
  simpa [sqFee] using m.survey.square (fun _ _ => (le_rfl : (0:ℝ) ≤ 0))
    (fun _ _ => zero_le_one) p m.len

lemma powerful (high : δ*(2+T) ≤ (1-δ)*γ) (ud : δ < 1) : 0 < k := by
  by_contra! no
  have b : 1 ≤ c := by linarith only [no,m.edge,m.nz]
  have n := m.nE.trans m.et
  have h : δ*(2*c+T) ≤ (1-δ)*γ*c := by
    linarith only [mul_le_mul_of_nonneg_right high m.nc,
      mul_le_mul_of_nonneg_left b (mul_nonneg m.survey.lo n)]
  have g : γ*E < z := by linarith only [m.budget,m.nk,m.nP,mul_nonneg m.nν m.nJ]
  linarith only [m.outside_price,mul_le_mul_of_nonneg_right h m.nE,
    mul_lt_mul_of_pos_left (lt_of_lt_of_le g (by linarith only [m.edge,no] : z ≤ c-1))
      (mul_pos (sub_pos.mpr ud) (zero_lt_one.trans_le b))]


end Plan

end Infer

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

namespace Sharp
open Arcs

/-- All newly created lengths are at least two. -/
def Gap (X : Finset V) (l : V → ℝ) := ∀ i ∈ X, l i = 1 ∨ 2 ≤ l i

namespace Gap

lemma one (X : Finset V) : Gap X (fun _ => 1) := fun _ _ => .inl rfl
lemma mono (g : Gap X l) (s : Y ⊆ X) : Gap Y l := fun i hi => g i (s hi)
lemma lower (g : Gap X l) (i : V) (hi : i ∈ X) : 1 ≤ l i := by rcases g i hi with h|h <;> linarith
lemma update (g : Gap X l) (h : D.Ready G Y) (s : Y ⊆ X) :
    Gap ((X\Y).disjSum D.E) (D.newL l) := by
  rintro (i|i) hi
  · exact g i (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
  have a := inr_mem_disjSum.mp hi
  right
  change 2 ≤ l (D.fst i)+l (D.snd i)
  linarith only [g.lower _ (s (h.left _ a)),g.lower _ (s (h.right _ a))]

end Gap

variable {T m d M S u b c : ℝ}
def den (δ T : ℝ) := (1-δ)^2+δ*T
def due (δ T : ℝ) := T*(2-3*δ+T)
def cut (δ T : ℝ) := δ*(1-δ+T)

lemma cutoff (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) :
    0 < den δ T ∧ 0 ≤ cut δ T ∧ cut δ T ≤ den δ T := by
  have h : 0 < 1-δ := by linarith
  unfold den cut
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [mul_nonneg h.le (by linarith only [ud] : 0 ≤ 1-2*δ)]

lemma identity (δ T m M b c : ℝ) (hb : b = den δ T) (hc : c = cut δ T) :
    let X := b*(m-1)-δ*due δ T
    (b*m-c*M)^2 - (1-δ)*(b^2*m-(2*b*c-c^2)*M) -
      δ*(b*(m+T)-c*(M+T))^2 =
      (1-δ)*((X+c*(T-M))^2+b*X+c^2*(T-M)) := by
  intro X
  simp only [X,hb,hc,den,due,cut]
  ring

lemma scalar (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) (u : M ≤ T)
    (hb : b = den δ T) (hc : c = cut δ T)
    (test : (b*m-c*M)^2 ≤ (1-δ)*(b^2*m-(2*b*c-c^2)*M)+δ*(b*(m+T)-c*(M+T))^2) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have p : 0 < 1-δ := by linarith
  have a := (cutoff pd ud nt).1
  have i := identity δ T m M b c hb hc
  dsimp only at i
  by_contra! h
  rw [← hb] at a h
  have v := mul_pos p (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (sq_nonneg (b*(m-1)-δ*due δ T + c*(T-M))) (mul_pos a (sub_pos.mpr h)))
      (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr u)))
  linarith only [v,i,test]

def long (l : V → ℝ) (i : V) : ℝ := if l i = 1 then 0 else 1
def tweak (w l : V → ℝ) (b c : ℝ) (i : V) := w i * (b-c*long l i)

lemma estimate (p : Pal G X w l δ) (pw : Positive X w) (g : Gap X l)
    (cl : Full G X) (pd : 0 ≤ δ) (ud : δ ≤ 1/2)
    (mass : ∑ i ∈ X,w i = m) (len : lengthCost X w l = T) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have nt : 0 ≤ T := len ▸ len_nonneg pw.nn g.lower
  let M := ∑ i ∈ X,w i * long l i
  have u : M ≤ T := by
    rw [← len]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    rcases g i hi with e|e
    · simp [long,e]
    unfold long; split <;> linarith only [e]
  let b := den δ T
  let c := cut δ T
  obtain ⟨ab,nc,cb⟩ := cutoff pd ud nt
  have n : Nonneg X (tweak w l b c) := by
    intro i hi
    apply mul_nonneg (pw.nn _ hi)
    unfold long b c
    split <;> linarith only [cb,ab]
  have cost : normCost X w (tweak w l b c) = b^2*m-(2*b*c-c^2)*M := by
    unfold normCost M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e := pw i hi
    unfold tweak long
    split <;> field_simp <;> ring
  have sum : ∑ i ∈ X, tweak w l b c i = b*m-c*M := by
    unfold M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold tweak; ring
  have t : ∑ i ∈ X,l i*tweak w l b c i = b*(m+T)-c*(M+T) := by
    unfold M
    rw [← mass,← len,lengthCost,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold tweak long
    split
    · rw [‹l i=1›]; ring
    ring
  have q := p _ n
  rw [sq_full cl,sum,cost,t] at q
  exact scalar pd ud nt u rfl rfl q

/-- For δ ≤ .06, constant and first derivative of the final slope. -/
lemma line (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (nt : 0 ≤ T) :
    due δ T ≤ den δ T * ((2+1.04*δ+T)*T) := by
  have h : (2-3*δ+T) ≤ den δ T * (2+1.04*δ+T) := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_left ud pd,pow_nonneg pd 3,
      mul_nonneg pd (sq_nonneg T),mul_nonneg (sq_nonneg δ) nt,pd]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h nt).trans_eq (by ring) |>.trans' (by unfold due; exact le_of_eq (by ring))

lemma last (s : System G X w l δ 1) (g : Gap X l)
    (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (len : lengthCost X w l = T) :
    (∑ i ∈ X,w i) ≤ 1+δ*((2+1.04*δ+T)*T) := by
  have nt : 0 ≤ T := len ▸ len_nonneg s.pos.nn s.len
  have a := estimate s.pal s.pos g s.clique pd (by linarith) rfl len
  apply le_of_mul_le_mul_left _ (cutoff pd (by linarith : δ ≤ 1/2) nt).1
  linarith only [a,mul_le_mul_of_nonneg_left (line pd ud nt) pd]

end Sharp

end
end Packet617

end Bounty
