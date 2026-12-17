import Erdos617.From70

/-! The range from 56 through 69. -/

namespace Bounty

/- IX. The estimates for r from 56 to 69 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Bay
open Strong Sample Infer Boost

variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}

def den (a t k f : ℝ) := a*f+t*k*(1-f)
def hit (t k f : ℝ) := t*k*(1-f)
def base (p o : ℝ) := (1-p)*(0.75001+0.24999*o)
def off (p o : ℝ) := (1-p)*(0.5+0.5*o)
def al (p o a t k f : ℝ) :=
  off p o*den a t k f+p*hit t k f
def total (p o a t k f : ℝ) :=
  base p o*den a t k f+p*hit t k f
def share (p a k : ℝ) := p*a*k

structure Mix (p t o a k f : ℝ) : Prop where
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  la : 1 ≤ a
  pk : 0 < k
  uk : k ≤ 1
  nf : 0 ≤ f
  uf : f ≤ 1

namespace Mix
variable (m : Mix p t o a k f)
include m
lemma pa : 0 < a := zero_lt_one.trans_le m.la
lemma up : p ≤ 1 := m.pt.trans m.ut
lemma pk' : 0 < t*k := mul_pos m.nt m.pk
lemma tk : t*k ≤ a := ((mul_le_of_le_one_left m.pk.le m.ut).trans m.uk).trans m.la
lemma nh : 0 ≤ hit t k f := mul_nonneg m.pk'.le (sub_nonneg.mpr m.uf)
lemma size : t*k ≤ den a t k f := by
  unfold den
  linarith only [mul_le_mul_of_nonneg_right m.tk m.nf]
lemma positive : 0 < den a t k f := m.pk'.trans_le m.size

lemma affordable : share p a k ≤ a*den a t k f := by
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right m.pt m.pk.le).trans m.size) m.pa.le
  unfold share
  linarith only [h]

lemma outer (j : Point δ z γ ν 0 c k e P B F J u h f r)
    (uc : c ≤ 1) (vv : 1-δ+F ≤ 1) :
    den a t k f * (r-a*P/(t*k)) ≤ hit t k f*(1-(γ*u+ν*h))+a*B := by
  have l := j.test (t*k/a) 1 (div_pos m.pk' m.pa)
    ((div_le_one m.pa).mpr m.tk) uc vv
  simp only [denom,zero_mul,add_zero,div_one] at l
  rw [div_div_eq_mul_div,mul_comm P a] at l
  have h := mul_le_mul_of_nonneg_left l m.pa.le
  have k1 : a*(t*k/a)=t*k := mul_div_cancel₀ _ m.pa.ne'
  unfold den hit
  rw [mul_add a _ B,← mul_assoc,← mul_assoc,mul_add a f,
    ← mul_assoc a (t*k/a),k1] at h
  exact h

lemma cash (j : Point δ z γ ν 0 c k e P B F J u h f r) (np : 0 ≤ P)
    (nν : 0 ≤ ν) (nb : 0 ≤ B) (uc : c ≤ 1) (vv : 1-δ+F ≤ 1) :
    k*den a t k f*(r+(γ*u-min 1 (γ*u))) ≤
      a*P*den a t k f + share p a k*B +
      k*(total p o a t k f-al p o a t k f*(min 1 (γ*u)+ν*h)) := by
  have cap := j.cap
  have lg := j.large
  simp only [zero_mul,add_zero] at cap lg
  have f₁ := mul_le_mul_of_nonneg_left (m.outer j uc vv) (mul_nonneg m.np m.pk.le)
  have f₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.pt m.pk.le) (mul_nonneg
    (mul_nonneg m.positive.le m.pa.le) np)
  have p : p*k*(den a t k f*(a*P/(t*k))) ≤ a*P*den a t k f := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ m.pk']
    linarith only [f₂]
  have c₁ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) m.no)
  have c₂ := mul_le_mul_of_nonneg_left lg
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  unfold total al share base off
  rcases le_total (γ*u) 1 with l|l
  · rw [min_eq_right l]
    linarith only [f₁,p,c₁,c₂]
  rw [min_eq_left l]
  have c₃ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg m.pk.le m.positive.le) m.np)
  have iv : 0 ≤ den a t k f-hit t k f := by
    unfold den hit
    linarith only [mul_nonneg m.pa.le m.nf]
  have c₄ := mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.np) iv) (mul_nonneg nν j.extra)
  have c₅ := mul_nonneg (mul_nonneg (mul_nonneg m.np m.pa.le) m.pk.le) nb
  have c₆ := mul_nonneg (mul_nonneg m.pa.le np) m.positive.le
  have c₇ := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
    (sub_nonneg.mpr l)
  have c₈ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  linarith only [c₁,c₃,c₄,c₅,c₆,c₇,c₈,mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
      (mul_nonneg nν j.extra),
    mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo)]

end Mix



/-- A constant floor and a contribution from the union of neighbourhoods
can share a single quadratic estimate. -/
def extraPay (d v R : ℝ) := 2*d*v+v^2*R
def pick (d v g : ℝ) := d+v*max 0 g

lemma pick_fits {R v g : ℝ} (ng : 0 ≤ R) (ug : g ≤ R) :
    (pick d v g)^2 ≤ extraPay d v R * max 0 g + d^2 := by
  have m := le_max_left (0:ℝ) g
  have h := max_le ng ug
  unfold pick extraPay
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg v) m)]

variable {s b m M Y v i L R H₀ : ℝ}
def overall (s b : ℝ) := s+b/2
def charge (s b x y : ℝ) := 2*s*x+b*y
def amount (M s b w z : ℝ) := M+overall s b*w^2*z
def quote (δ z k e T γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*γ*T - M*H₀

def test (δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f)

def mark (δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  (a+m)*γ-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)

def slope (δ z T γ s b m Y x y : ℝ) :=
  (m+Y)*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)

def primary (δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote δ z k e T γ R H₀ L s b m M Y w v j+test δ z k e s b w v x y i f+
      mark δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)

def secondary (δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope δ z T γ s b m Y x y+al p o a t k f*γ

def third (z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k

def fourth (z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + ν*a-i)-share p a k * ν

/-- The hypotheses for the weighted row calculation. -/
structure Stage (δ z k e T γ ν R H₀ c E J P F H n : ℝ) : Prop where
  pd : 0 < δ
  ud : δ < 1
  nz : 0 ≤ z
  pk : 0 < k
  uk : k ≤ 1
  ne : 0 ≤ e
  pg : 0 < γ
  nv : 0 ≤ ν
  nc : 0 ≤ c
  uc : c ≤ 1
  edge : c+k=1+z
  nE : 0 ≤ E
  et : E ≤ T
  nJ : 0 ≤ J
  np : 0 ≤ P
  price : 0.24999*k+P+(γ*E+ν*J) ≤ z
  var : 1-δ+F ≤ 1
  bound : H+n*z ≤ R
  small : H ≤ H₀

structure Pass (δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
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
  first : 0 ≤ primary δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth z k ν s b M Y w j p t i f

structure Table (δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f

lemma between {a b c : ℝ} (n : 0 ≤ E) (u : E ≤ T)
    (l : 0 ≤ a*(b+c*0) - (x+y*0)) (h : 0 ≤ a*(b+c*T) - (x+y*T)) :
    0 ≤ a*(b+c*E) - (x+y*E) := by
  rcases le_total 0 (a*c-y) with i|i
  · linarith only [l,mul_nonneg n i]
  linarith only [h,mul_le_mul_of_nonpos_left u i]

lemma balance {W a A B C D K N O : ℝ}
    (pw : 0 < W) (nh : 0 ≤ h) (nu : 0 ≤ u) (nJ : 0 ≤ J)
    (nk : 0 ≤ k) (mix : k*W*(r+(γ*u-min 1 (γ*u))) ≤
      a*P*W+K*(γ*E+ν*J)+k*(A-B*(min 1 (γ*u)+ν*h)))
    (clip : B ≤ W)
    (one : 0 ≤ W*C-(k*A+K*γ*E))
    (two : 0 ≤ W*D+B*γ)
    (three : 0 ≤ W*O+B*ν*k)
    (four : 0 ≤ W*N-K*ν) :
    k*r ≤ a*P+C+k*D*u+O*h+N*J := by
  apply le_of_mul_le_mul_left _ pw
  have aa := mul_nonneg (mul_nonneg nk (sub_nonneg.mpr clip)) (sub_nonneg.mpr (min_le_right 1 (γ*u)))
  linarith only [mix,aa,one,mul_nonneg (mul_nonneg nk nu) two,mul_nonneg three nh,mul_nonneg four nJ]

lemma Mix.clip (d : Mix p t o a k f) : al p o a t k f ≤ den a t k f := by
  have h : hit t k f ≤ den a t k f := by
    unfold hit den
    linarith only [mul_nonneg d.pa.le d.nf]
  have p' := mul_nonneg (mul_nonneg (sub_nonneg.mpr d.up) (sub_nonneg.mpr d.uo)) d.positive.le
  unfold al off
  linarith only [p',mul_le_mul_of_nonneg_left h d.np]

def award (δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote δ z k e T γ R H₀ L s b m M Y w v 0 + test δ z k e s b w v x y 0 f +
      mark δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope δ z T γ s b m Y x y*u +
    k*(amount M s b w z + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + ν*(1+2*Y))*J

lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote δ z k e T γ R H₀ L s b m M Y w v j + test δ z k e s b w v x y i f +
        mark δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma Stage.proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply net common p₀.ni p₀.nj d.price
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


def menu (z k e γ s b m M Y w v : ℝ) : Rates :=
  { S := s, B := b/2, L := m*γ, H := amount M s b w z, Y := Y,
    Q := extraPay (w*z) v (1-k+e), O := extraPay (w*z) v (1-k+e) }

lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e γ s b m M Y w v
    k*(r-tariff ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,boxFee,amount,overall,zero_mul,add_zero,sub_zero]
  unfold overall at w₁
  unfold charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]

theorem Stage.deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tab : Table δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices ((w*z)^2) ((w*z)^2) n (menu z k e γ s b m M Y w v)
       δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H L := by
  have n : 0 ≤ 1-k+e := by linarith only [g.uk,g.ne]
  have w₀ := mul_nonneg tab.nw g.nz
  have q : 0 ≤ extraPay (w*z) v (1-k+e) := by
    unfold extraPay
    have := tab.nv
    positivity
  have a : 0 ≤ amount M s b w z := by
    have := tab.nM
    have := tab.ns
    have := tab.nb
    have := g.nz
    unfold amount overall
    positivity
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm g.pg.le,a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (g.proceed r₀ tab.nY d)⟩

end Bay

end
end Packet617

namespace Bits

/-- Read the ith item of a finite table, with an explicit fallback value. -/
def lookupD {α : Type} (fallback : α) : List α → ℕ → α
  | [], _ => fallback
  | x::_, 0 => x
  | _::xs, i+1 => lookupD fallback xs i

/-- A seven-field choice uses twenty bits per field, lowest field first. -/
def field20 (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (20*i)) 0xfffff

/-- A compact subdivision tree. A leaf has four zero low bits, with its
payload above them. A fork has the one-based coordinate (four bits),
the cut (24 bits), the width of the left payload (16 bits), then both
payloads with the left first. Fuel bounds the height. Every input gives
a tree. The proof uses only the test on that tree and its coverage lemma. -/
def readTree {n : ℕ} [NeZero n] : ℕ → ℕ → Tree n
  | 0, x => .leaf (Nat.shiftRight x 4)
  | h+1, x =>
    let i := Nat.land x 15
    bif Nat.beq i 0 then .leaf (Nat.shiftRight x 4) else
      let m := Nat.land (Nat.shiftRight x 4) 0xffffff
      let k := Nat.land (Nat.shiftRight x 28) 0xffff
      let t := Nat.shiftRight x 44
      .fork (Fin.ofNat n (i-1)) m
        (readTree h (Nat.land t (Nat.sub (Nat.shiftLeft 1 k) 1)))
        (readTree h (Nat.shiftRight t k))

end Bits

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Bay.Reef
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)

def cash0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 16 (B 2).1 (B 2).2
  let a16 := Pack.aff b 64 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 64 1 1)
  let a24 := a23.times (Pack.aff b 16 1 1)
  let a25 := a24.plus a21
  let a26 := a15.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 64 1 1)
  let a28 := a17.minus a27
  let a29 := Pack.aff b 256 (B 0).1 (B 0).2
  let a30 := a6.times (Pack.aff b 256 1 1)
  let a31 := a30.minus a29
  let a32 := Pack.const gS
  let a33 := a32.times a3
  let a34 := a6.times (Pack.aff b 16 1 1)
  let a35 := a34.plus a15
  let a36 := a35.times (Pack.const 100000)
  let a37 := a36.times (Pack.aff b 64 1 1)
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := Pack.const gB
  let a41 := a40.times a3
  let a42 := a41.times (Pack.const 10000000000)
  let a43 := a42.times (Pack.aff b 64 1 1)
  let a44 := a43.times (Pack.aff b 16 1 1)
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (Pack.const 100000000000000000000)
  let a48 := a47.times (Pack.aff b 256 1 1)
  let a49 := a48.times (Pack.aff b 64 1 1)
  let a50 := a49.times (Pack.aff b 16 1 1)
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := Pack.const 24999
  let a55 := a54.times a17
  let a56 := a15.times (Pack.const 10000000000)
  let a57 := a56.times (Pack.aff b 64 1 1)
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (Pack.const 10000000000)
  let a61 := a60.times (Pack.aff b 256 1 1)
  let a62 := a61.times (Pack.aff b 64 1 1)
  let a63 := a62.times (Pack.aff b 16 1 1)
  let a64 := a52.minus a63
  let a65 := Pack.const 1
  let a66 := a41.times a65
  let a67 := a33.times (Pack.const 2)
  let a68 := a67.plus a66
  let a69 := Pack.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := Pack.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (Pack.const 10000000000)
  let a78 := a77.times (Pack.aff b 64 1 1)
  let a79 := a78.times (Pack.aff b 16 1 1)
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (Pack.const 100000)
  let a83 := a82.times (Pack.aff b 64 1 1)
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := Pack.const 261
  let a89 := Pack.const 13
  let a90 := Pack.aff b 4 (B 3).1 (B 3).2
  let a91 := a89.times a90
  let a92 := a88.times (Pack.const 3200)
  let a93 := a92.times (Pack.aff b 4 1 1)
  let a94 := a93.minus a91
  let a95 := a87.times a94
  let a96 := a85.times (Pack.aff b 4 1 1)
  let a97 := a95.times (Pack.const 1250000000)
  let a98 := a97.times (Pack.aff b 64 1 1)
  let a99 := a98.times (Pack.aff b 64 1 1)
  let a100 := a99.times (Pack.aff b 16 1 1)
  let a101 := a96.plus a100
  let a102 := a68.times a101
  let a103 := a64.times (Pack.const 200000)
  let a104 := a103.times (Pack.aff b 4 1 1)
  let a105 := a102.times (Pack.aff b 256 1 1)
  let a106 := a104.minus a105
  let a107 := Pack.const gM
  let a108 := a107.times a3
  let a109 := Pack.const 89
  let a110 := Pack.const 12
  let a111 := a110.times a15
  let a112 := a109.times (Pack.const 2000)
  let a113 := a112.times (Pack.aff b 16 1 1)
  let a114 := a113.plus a111
  let a115 := Pack.const 81
  let a116 := a115.times a90
  let a117 := a114.times (Pack.const 100)
  let a118 := a117.times (Pack.aff b 4 1 1)
  let a119 := a116.times (Pack.aff b 16 1 1)
  let a120 := a118.plus a119
  let a121 := a29.times a120
  let a122 := a108.times a121
  let a123 := a122.times a90
  let a124 := a106.times (Pack.aff b 4 1 1)
  let a125 := a123.times (Pack.const 20000000000000)
  let a126 := a125.times (Pack.aff b 64 1 1)
  let a127 := a126.times (Pack.aff b 64 1 1)
  let a128 := a127.times (Pack.aff b 16 1 1)
  let a129 := a124.minus a128
  let a130 := Pack.const gH
  let a131 := a130.times a3
  let a132 := Pack.const 186
  let a133 := Pack.const 639
  let a134 := a133.times a90
  let a135 := a132.times (Pack.const 400000)
  let a136 := a135.times (Pack.aff b 4 1 1)
  let a137 := a136.minus a134
  let a138 := Pack.const 27
  let a139 := a138.times a90
  let a140 := a139.times a90
  let a141 := a137.times (Pack.const 10000)
  let a142 := a141.times (Pack.aff b 4 1 1)
  let a143 := a142.minus a140
  let a144 := Pack.const 13
  let a145 := a144.times a90
  let a146 := a145.times a90
  let a147 := a146.times a90
  let a148 := a143.times (Pack.const 20000)
  let a149 := a148.times (Pack.aff b 4 1 1)
  let a150 := a149.minus a147
  let a151 := a15.times a150
  let a152 := a94.times (Pack.const 250000000000000)
  let a153 := a152.times (Pack.aff b 16 1 1)
  let a154 := a153.times (Pack.aff b 4 1 1)
  let a155 := a154.times (Pack.aff b 4 1 1)
  let a156 := a155.minus a151
  let a157 := a131.times a156
  let a158 := a129.times (Pack.aff b 4 1 1)
  let a159 := a157.times (Pack.const 10000000000)
  let a160 := a159.times (Pack.aff b 256 1 1)
  let a161 := a160.times (Pack.aff b 64 1 1)
  let a162 := a161.times (Pack.aff b 64 1 1)
  let a163 := a162.times (Pack.aff b 16 1 1)
  let a164 := a158.minus a163
  let a165 := Pack.const rX
  let a166 := a165.times a3
  let a167 := a33.times a166
  let a168 := a31.times a38
  let a169 := a168.times (Pack.aff b 1 1 1)
  let a170 := a11.times (Pack.const 10000000000)
  let a171 := a170.times (Pack.aff b 256 1 1)
  let a172 := a171.times (Pack.aff b 64 1 1)
  let a173 := a172.times (Pack.aff b 16 1 1)
  let a174 := a169.minus a173
  let a175 := a1.times a174
  let a176 := a29.times a17
  let a177 := a31.times (Pack.const 10000000000)
  let a178 := a177.times (Pack.aff b 64 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.plus a176
  let a181 := a180.times a166
  let a182 := a175.times (Pack.const 100000)
  let a183 := a181.times (Pack.aff b 1 1 1)
  let a184 := a182.minus a183
  let a185 := a167.times a184
  let a186 := Pack.const rY
  let a187 := a186.times a3
  let a188 := a41.times a187
  let a189 := a17.times a65
  let a190 := a31.times (Pack.const 200000)
  let a191 := a190.times (Pack.aff b 64 1 1)
  let a192 := a191.times (Pack.aff b 16 1 1)
  let a193 := a189.times (Pack.aff b 256 1 1)
  let a194 := a192.minus a193
  let a195 := a194.times (Pack.aff b 1 1 1)
  let a196 := a11.times (Pack.const 200000)
  let a197 := a196.times (Pack.aff b 256 1 1)
  let a198 := a197.times (Pack.aff b 64 1 1)
  let a199 := a198.times (Pack.aff b 16 1 1)
  let a200 := a195.minus a199
  let a201 := a188.times a200
  let a202 := a201.times (Pack.const 5000000000)
  let a203 := a185.plus a202
  let a204 := a1.times a33
  let a205 := a204.times a166
  let a206 := a205.plus a188
  let a207 := a80.times (Pack.aff b 1 1 1)
  let a208 := a11.times (Pack.const 100000)
  let a209 := a208.times (Pack.aff b 64 1 1)
  let a210 := a209.times (Pack.aff b 16 1 1)
  let a211 := a207.minus a210
  let a212 := a74.times a211
  let a213 := a71.times (Pack.const 100000)
  let a214 := a213.times (Pack.aff b 64 1 1)
  let a215 := a214.times (Pack.aff b 1 1 1)
  let a216 := a215.plus a212
  let a217 := a206.times a216
  let a218 := a217.times (Pack.const 100000)
  let a219 := a218.times (Pack.aff b 256 1 1)
  let a220 := a203.plus a219
  let a221 := a17.times a220
  let a222 := Pack.const rI
  let a223 := a222.times a3
  let a224 := a223.times a11
  let a225 := a80.minus a27
  let a226 := a225.times (Pack.aff b 1 1 1)
  let a227 := a226.minus a210
  let a228 := a224.times a227
  let a229 := a221.times (Pack.aff b 1 1 1)
  let a230 := a228.times (Pack.const 100000000000000000000)
  let a231 := a230.times (Pack.aff b 256 1 1)
  let a232 := a231.times (Pack.aff b 64 1 1)
  let a233 := a232.times (Pack.aff b 16 1 1)
  let a234 := a229.plus a233
  let a235 := a164.times (Pack.const 50000)
  let a236 := a235.times (Pack.aff b 1 1 1)
  let a237 := a236.times (Pack.aff b 1 1 1)
  let a238 := a234.times (Pack.aff b 4 1 1)
  let a239 := a238.times (Pack.aff b 4 1 1)
  let a240 := a239.times (Pack.aff b 4 1 1)
  let a241 := a237.plus a240
  let a242 := a25.times a241
  let a243 := Pack.const rP
  let a244 := a243.times a3
  let a245 := a6.minus a244
  let a246 := Pack.const 75001
  let a247 := Pack.const rO
  let a248 := a247.times a3
  let a249 := a54.times a248
  let a250 := a246.times (Pack.const 100000)
  let a251 := a250.plus a249
  let a252 := a245.times a251
  let a253 := a252.times a25
  let a254 := a244.times a21
  let a255 := a254.times (Pack.const 10000000000)
  let a256 := a253.plus a255
  let a257 := a17.times a256
  let a258 := a257.times (Pack.const 1000000000000000)
  let a259 := a258.times (Pack.aff b 256 1 1)
  let a260 := a259.times (Pack.aff b 64 1 1)
  let a261 := a260.times (Pack.aff b 16 1 1)
  let a262 := a261.times (Pack.aff b 4 1 1)
  let a263 := a262.times (Pack.aff b 4 1 1)
  let a264 := a263.times (Pack.aff b 4 1 1)
  let a265 := a264.times (Pack.aff b 1 1 1)
  let a266 := a265.times (Pack.aff b 1 1 1)
  let a267 := a242.minus a266
  Pack.pass b 512 a267

lemma cash0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 100000 (cash0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.044-1.625*u 3))-↑(gM)*0.00001*(u 0*(1.78+12*u 2+0.81*u 3))*u 3-↑(gH)*0.00001*(1.044-1.625*u 3-u 2*(7.44-6.39*u 3-2.7*u 3*u 3-6.5*u 3*u 3*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![256,64,16,4,1]
  let b := 249
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := p15.scale 100000
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 100000
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 10000000000
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 100000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 10000000000
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 10000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 10000000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 100000
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p90 := hr 3
  have p91 := p89.mul p90
  have p92 := p88.scale 3200
  have p93 := p92.lift 3
  have p94 := p93.sub p91 (by decide +kernel)
  have p95 := p87.mul p94
  have p96 := p85.lift 3
  have p97 := p95.scale 1250000000
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 2
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p68.mul p101
  have p103 := p64.scale 200000
  have p104 := p103.lift 3
  have p105 := p102.lift 0
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := Cert.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p108 := p107.mul p3
  have p109 := Cert.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p110 := Cert.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p111 := p110.mul p15
  have p112 := p109.scale 2000
  have p113 := p112.lift 2
  have p114 := p113.add p111 (by decide +kernel)
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p116 := p115.mul p90
  have p117 := p114.scale 100
  have p118 := p117.lift 3
  have p119 := p116.lift 2
  have p120 := p118.add p119 (by decide +kernel)
  have p121 := p29.mul p120
  have p122 := p108.mul p121
  have p123 := p122.mul p90
  have p124 := p106.lift 3
  have p125 := p123.scale 20000000000000
  have p126 := p125.lift 1
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p124.sub p128 (by decide +kernel)
  have p130 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p131 := p130.mul p3
  have p132 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p133 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p134 := p133.mul p90
  have p135 := p132.scale 400000
  have p136 := p135.lift 3
  have p137 := p136.sub p134 (by decide +kernel)
  have p138 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p139 := p138.mul p90
  have p140 := p139.mul p90
  have p141 := p137.scale 10000
  have p142 := p141.lift 3
  have p143 := p142.sub p140 (by decide +kernel)
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p145 := p144.mul p90
  have p146 := p145.mul p90
  have p147 := p146.mul p90
  have p148 := p143.scale 20000
  have p149 := p148.lift 3
  have p150 := p149.sub p147 (by decide +kernel)
  have p151 := p15.mul p150
  have p152 := p94.scale 250000000000000
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p151 (by decide +kernel)
  have p157 := p131.mul p156
  have p158 := p129.lift 3
  have p159 := p157.scale 10000000000
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 2
  have p164 := p158.sub p163 (by decide +kernel)
  have p165 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p166 := p165.mul p3
  have p167 := p33.mul p166
  have p168 := p31.mul p38
  have p169 := p168.lift 4
  have p170 := p11.scale 10000000000
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p169.sub p173 (by decide +kernel)
  have p175 := p1.mul p174
  have p176 := p29.mul p17
  have p177 := p31.scale 10000000000
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.add p176 (by decide +kernel)
  have p181 := p180.mul p166
  have p182 := p175.scale 100000
  have p183 := p181.lift 4
  have p184 := p182.sub p183 (by decide +kernel)
  have p185 := p167.mul p184
  have p186 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p187 := p186.mul p3
  have p188 := p41.mul p187
  have p189 := p17.mul p65
  have p190 := p31.scale 200000
  have p191 := p190.lift 1
  have p192 := p191.lift 2
  have p193 := p189.lift 0
  have p194 := p192.sub p193 (by decide +kernel)
  have p195 := p194.lift 4
  have p196 := p11.scale 200000
  have p197 := p196.lift 0
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p195.sub p199 (by decide +kernel)
  have p201 := p188.mul p200
  have p202 := p201.scale 5000000000
  have p203 := p185.add p202 (by decide +kernel)
  have p204 := p1.mul p33
  have p205 := p204.mul p166
  have p206 := p205.add p188 (by decide +kernel)
  have p207 := p80.lift 4
  have p208 := p11.scale 100000
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p207.sub p210 (by decide +kernel)
  have p212 := p74.mul p211
  have p213 := p71.scale 100000
  have p214 := p213.lift 1
  have p215 := p214.lift 4
  have p216 := p215.add p212 (by decide +kernel)
  have p217 := p206.mul p216
  have p218 := p217.scale 100000
  have p219 := p218.lift 0
  have p220 := p203.add p219 (by decide +kernel)
  have p221 := p17.mul p220
  have p222 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p223 := p222.mul p3
  have p224 := p223.mul p11
  have p225 := p80.sub p27 (by decide +kernel)
  have p226 := p225.lift 4
  have p227 := p226.sub p210 (by decide +kernel)
  have p228 := p224.mul p227
  have p229 := p221.lift 4
  have p230 := p228.scale 100000000000000000000
  have p231 := p230.lift 0
  have p232 := p231.lift 1
  have p233 := p232.lift 2
  have p234 := p229.add p233 (by decide +kernel)
  have p235 := p164.scale 50000
  have p236 := p235.lift 4
  have p237 := p236.lift 4
  have p238 := p234.lift 3
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p237.add p240 (by decide +kernel)
  have p242 := p25.mul p241
  have p243 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p244 := p243.mul p3
  have p245 := p6.sub p244 (by decide +kernel)
  have p246 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p247 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p248 := p247.mul p3
  have p249 := p54.mul p248
  have p250 := p246.scale 100000
  have p251 := p250.add p249 (by decide +kernel)
  have p252 := p245.mul p251
  have p253 := p252.mul p25
  have p254 := p244.mul p21
  have p255 := p254.scale 10000000000
  have p256 := p253.add p255 (by decide +kernel)
  have p257 := p17.mul p256
  have p258 := p257.scale 1000000000000000
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p261.lift 3
  have p263 := p262.lift 3
  have p264 := p263.lift 3
  have p265 := p264.lift 4
  have p266 := p265.lift 4
  have p267 := p242.sub p266 (by decide +kernel)
  refine p267.yes (m:=512) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=256) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 16 (B 2).1 (B 2).2
  let a16 := Pack.aff b 64 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 64 1 1)
  let a24 := a23.times (Pack.aff b 16 1 1)
  let a25 := a24.plus a21
  let a26 := a15.times (Pack.const 100000)
  let a27 := a26.times (Pack.aff b 64 1 1)
  let a28 := a17.minus a27
  let a29 := Pack.aff b 256 (B 0).1 (B 0).2
  let a30 := a6.times (Pack.aff b 256 1 1)
  let a31 := a30.minus a29
  let a32 := Pack.const gS
  let a33 := a32.times a3
  let a34 := a6.times (Pack.aff b 16 1 1)
  let a35 := a34.plus a15
  let a36 := a35.times (Pack.const 100000)
  let a37 := a36.times (Pack.aff b 64 1 1)
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := Pack.const gB
  let a41 := a40.times a3
  let a42 := a41.times (Pack.const 10000000000)
  let a43 := a42.times (Pack.aff b 64 1 1)
  let a44 := a43.times (Pack.aff b 16 1 1)
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (Pack.const 100000000000000000000)
  let a48 := a47.times (Pack.aff b 256 1 1)
  let a49 := a48.times (Pack.aff b 64 1 1)
  let a50 := a49.times (Pack.aff b 16 1 1)
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := Pack.const 24999
  let a55 := a54.times a17
  let a56 := a15.times (Pack.const 10000000000)
  let a57 := a56.times (Pack.aff b 64 1 1)
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (Pack.const 10000000000)
  let a61 := a60.times (Pack.aff b 256 1 1)
  let a62 := a61.times (Pack.aff b 64 1 1)
  let a63 := a62.times (Pack.aff b 16 1 1)
  let a64 := a52.minus a63
  let a65 := Pack.const 1
  let a66 := a41.times a65
  let a67 := a33.times (Pack.const 2)
  let a68 := a67.plus a66
  let a69 := Pack.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := Pack.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (Pack.const 10000000000)
  let a78 := a77.times (Pack.aff b 64 1 1)
  let a79 := a78.times (Pack.aff b 16 1 1)
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (Pack.const 100000)
  let a83 := a82.times (Pack.aff b 64 1 1)
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := Pack.const 261
  let a89 := Pack.const 13
  let a90 := Pack.aff b 4 (B 3).1 (B 3).2
  let a91 := a89.times a90
  let a92 := a88.times (Pack.const 3200)
  let a93 := a92.times (Pack.aff b 4 1 1)
  let a94 := a93.minus a91
  let a95 := a87.times a94
  let a96 := a85.times (Pack.aff b 4 1 1)
  let a97 := a95.times (Pack.const 1250000000)
  let a98 := a97.times (Pack.aff b 64 1 1)
  let a99 := a98.times (Pack.aff b 64 1 1)
  let a100 := a99.times (Pack.aff b 16 1 1)
  let a101 := a96.plus a100
  let a102 := a68.times a101
  let a103 := a64.times (Pack.const 200000)
  let a104 := a103.times (Pack.aff b 4 1 1)
  let a105 := a102.times (Pack.aff b 256 1 1)
  let a106 := a104.minus a105
  let a107 := Pack.const gM
  let a108 := a107.times a3
  let a109 := Pack.const 89
  let a110 := Pack.const 12
  let a111 := a110.times a15
  let a112 := a109.times (Pack.const 2000)
  let a113 := a112.times (Pack.aff b 16 1 1)
  let a114 := a113.plus a111
  let a115 := Pack.const 81
  let a116 := a115.times a90
  let a117 := a114.times (Pack.const 100)
  let a118 := a117.times (Pack.aff b 4 1 1)
  let a119 := a116.times (Pack.aff b 16 1 1)
  let a120 := a118.plus a119
  let a121 := a29.times a120
  let a122 := a108.times a121
  let a123 := a122.times a90
  let a124 := a106.times (Pack.aff b 4 1 1)
  let a125 := a123.times (Pack.const 20000000000000)
  let a126 := a125.times (Pack.aff b 64 1 1)
  let a127 := a126.times (Pack.aff b 64 1 1)
  let a128 := a127.times (Pack.aff b 16 1 1)
  let a129 := a124.minus a128
  let a130 := Pack.const gH
  let a131 := a130.times a3
  let a132 := Pack.const 186
  let a133 := Pack.const 639
  let a134 := a133.times a90
  let a135 := a132.times (Pack.const 400000)
  let a136 := a135.times (Pack.aff b 4 1 1)
  let a137 := a136.minus a134
  let a138 := Pack.const 27
  let a139 := a138.times a90
  let a140 := a139.times a90
  let a141 := a137.times (Pack.const 10000)
  let a142 := a141.times (Pack.aff b 4 1 1)
  let a143 := a142.minus a140
  let a144 := Pack.const 13
  let a145 := a144.times a90
  let a146 := a145.times a90
  let a147 := a146.times a90
  let a148 := a143.times (Pack.const 20000)
  let a149 := a148.times (Pack.aff b 4 1 1)
  let a150 := a149.minus a147
  let a151 := a15.times a150
  let a152 := a94.times (Pack.const 250000000000000)
  let a153 := a152.times (Pack.aff b 16 1 1)
  let a154 := a153.times (Pack.aff b 4 1 1)
  let a155 := a154.times (Pack.aff b 4 1 1)
  let a156 := a155.minus a151
  let a157 := a131.times a156
  let a158 := a129.times (Pack.aff b 4 1 1)
  let a159 := a157.times (Pack.const 10000000000)
  let a160 := a159.times (Pack.aff b 256 1 1)
  let a161 := a160.times (Pack.aff b 64 1 1)
  let a162 := a161.times (Pack.aff b 64 1 1)
  let a163 := a162.times (Pack.aff b 16 1 1)
  let a164 := a158.minus a163
  let a165 := Pack.const rX
  let a166 := a165.times a3
  let a167 := a33.times a166
  let a168 := a31.times a38
  let a169 := a168.times (Pack.aff b 1 1 1)
  let a170 := a11.times (Pack.const 10000000000)
  let a171 := a170.times (Pack.aff b 256 1 1)
  let a172 := a171.times (Pack.aff b 64 1 1)
  let a173 := a172.times (Pack.aff b 16 1 1)
  let a174 := a169.minus a173
  let a175 := a1.times a174
  let a176 := a29.times a17
  let a177 := a31.times (Pack.const 10000000000)
  let a178 := a177.times (Pack.aff b 64 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.plus a176
  let a181 := a180.times a166
  let a182 := a175.times (Pack.const 100000)
  let a183 := a181.times (Pack.aff b 1 1 1)
  let a184 := a182.minus a183
  let a185 := a167.times a184
  let a186 := Pack.const rY
  let a187 := a186.times a3
  let a188 := a41.times a187
  let a189 := a17.times a65
  let a190 := a31.times (Pack.const 200000)
  let a191 := a190.times (Pack.aff b 64 1 1)
  let a192 := a191.times (Pack.aff b 16 1 1)
  let a193 := a189.times (Pack.aff b 256 1 1)
  let a194 := a192.minus a193
  let a195 := a194.times (Pack.aff b 1 1 1)
  let a196 := a11.times (Pack.const 200000)
  let a197 := a196.times (Pack.aff b 256 1 1)
  let a198 := a197.times (Pack.aff b 64 1 1)
  let a199 := a198.times (Pack.aff b 16 1 1)
  let a200 := a195.minus a199
  let a201 := a188.times a200
  let a202 := a201.times (Pack.const 5000000000)
  let a203 := a185.plus a202
  let a204 := a1.times a33
  let a205 := a204.times a166
  let a206 := a205.plus a188
  let a207 := a80.times (Pack.aff b 1 1 1)
  let a208 := a11.times (Pack.const 100000)
  let a209 := a208.times (Pack.aff b 64 1 1)
  let a210 := a209.times (Pack.aff b 16 1 1)
  let a211 := a207.minus a210
  let a212 := a74.times a211
  let a213 := a71.times (Pack.const 100000)
  let a214 := a213.times (Pack.aff b 64 1 1)
  let a215 := a214.times (Pack.aff b 1 1 1)
  let a216 := a215.plus a212
  let a217 := a206.times a216
  let a218 := a217.times (Pack.const 100000)
  let a219 := a218.times (Pack.aff b 256 1 1)
  let a220 := a203.plus a219
  let a221 := a17.times a220
  let a222 := Pack.const rI
  let a223 := a222.times a3
  let a224 := a223.times a11
  let a225 := a80.minus a27
  let a226 := a225.times (Pack.aff b 1 1 1)
  let a227 := a226.minus a210
  let a228 := a224.times a227
  let a229 := a221.times (Pack.aff b 1 1 1)
  let a230 := a228.times (Pack.const 100000000000000000000)
  let a231 := a230.times (Pack.aff b 256 1 1)
  let a232 := a231.times (Pack.aff b 64 1 1)
  let a233 := a232.times (Pack.aff b 16 1 1)
  let a234 := a229.plus a233
  let a235 := a164.times (Pack.const 50000)
  let a236 := a235.times (Pack.aff b 1 1 1)
  let a237 := a236.times (Pack.aff b 1 1 1)
  let a238 := a234.times (Pack.aff b 4 1 1)
  let a239 := a238.times (Pack.aff b 4 1 1)
  let a240 := a239.times (Pack.aff b 4 1 1)
  let a241 := a237.plus a240
  let a242 := a10.plus a108
  let a243 := a242.times a121
  let a244 := a33.times a29
  let a245 := a1.times a38
  let a246 := a245.times (Pack.aff b 4 1 1)
  let a247 := a90.times (Pack.const 100000)
  let a248 := a247.times (Pack.aff b 64 1 1)
  let a249 := a248.times (Pack.aff b 16 1 1)
  let a250 := a246.plus a249
  let a251 := a1.times a17
  let a252 := a251.times a166
  let a253 := a250.times (Pack.const 100000)
  let a254 := a252.times (Pack.aff b 4 1 1)
  let a255 := a253.plus a254
  let a256 := a244.times a255
  let a257 := a243.times (Pack.const 100000000)
  let a258 := a257.times (Pack.aff b 64 1 1)
  let a259 := a258.minus a256
  let a260 := a38.times (Pack.aff b 256 1 1)
  let a261 := a31.times (Pack.const 100000)
  let a262 := a261.times (Pack.aff b 64 1 1)
  let a263 := a262.times (Pack.aff b 16 1 1)
  let a264 := a260.minus a263
  let a265 := a90.times a65
  let a266 := a264.times (Pack.aff b 4 1 1)
  let a267 := a265.times (Pack.const 50000)
  let a268 := a267.times (Pack.aff b 256 1 1)
  let a269 := a268.times (Pack.aff b 64 1 1)
  let a270 := a269.times (Pack.aff b 16 1 1)
  let a271 := a266.plus a270
  let a272 := a17.times a187
  let a273 := a271.times (Pack.const 100000)
  let a274 := a272.times (Pack.aff b 256 1 1)
  let a275 := a274.times (Pack.aff b 4 1 1)
  let a276 := a273.plus a275
  let a277 := a41.times a276
  let a278 := a277.times (Pack.const 100000)
  let a279 := a259.minus a278
  let a280 := a279.times a90
  let a281 := a280.times (Pack.const 10000000000)
  let a282 := a281.times (Pack.aff b 64 1 1)
  let a283 := a282.times (Pack.aff b 16 1 1)
  let a284 := a283.times (Pack.aff b 4 1 1)
  let a285 := a284.times (Pack.aff b 1 1 1)
  let a286 := a285.times (Pack.aff b 1 1 1)
  let a287 := a241.plus a286
  let a288 := a25.times a287
  let a289 := Pack.const rP
  let a290 := a289.times a3
  let a291 := a6.minus a290
  let a292 := Pack.const 75001
  let a293 := Pack.const rO
  let a294 := a293.times a3
  let a295 := a54.times a294
  let a296 := a292.times (Pack.const 100000)
  let a297 := a296.plus a295
  let a298 := a291.times a297
  let a299 := a298.times a25
  let a300 := a290.times a21
  let a301 := a300.times (Pack.const 10000000000)
  let a302 := a299.plus a301
  let a303 := a17.times a302
  let a304 := a290.times a10
  let a305 := a304.times a17
  let a306 := a305.times a121
  let a307 := a306.times a90
  let a308 := a303.times (Pack.aff b 256 1 1)
  let a309 := a308.times (Pack.aff b 4 1 1)
  let a310 := a309.times (Pack.aff b 4 1 1)
  let a311 := a307.times (Pack.const 100000000)
  let a312 := a311.times (Pack.aff b 64 1 1)
  let a313 := a312.times (Pack.aff b 1 1 1)
  let a314 := a310.plus a313
  let a315 := a314.times (Pack.const 1000000000000000)
  let a316 := a315.times (Pack.aff b 64 1 1)
  let a317 := a316.times (Pack.aff b 16 1 1)
  let a318 := a317.times (Pack.aff b 4 1 1)
  let a319 := a318.times (Pack.aff b 1 1 1)
  let a320 := a319.times (Pack.aff b 1 1 1)
  let a321 := a288.minus a320
  Pack.pass b 512 a321

lemma cash1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 100000 (cash1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.044-1.625*u 3))-↑(gM)*0.00001*(u 0*(1.78+12*u 2+0.81*u 3))*u 3-↑(gH)*0.00001*(1.044-1.625*u 3-u 2*(7.44-6.39*u 3-2.7*u 3*u 3-6.5*u 3*u 3*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(1.78+12*u 2+0.81*u 3))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(1.78+12*u 2+0.81*u 3))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![256,64,16,4,1]
  let b := 249
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := p15.scale 100000
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 100000
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 10000000000
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 100000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 10000000000
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 10000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 10000000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 100000
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p90 := hr 3
  have p91 := p89.mul p90
  have p92 := p88.scale 3200
  have p93 := p92.lift 3
  have p94 := p93.sub p91 (by decide +kernel)
  have p95 := p87.mul p94
  have p96 := p85.lift 3
  have p97 := p95.scale 1250000000
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 2
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p68.mul p101
  have p103 := p64.scale 200000
  have p104 := p103.lift 3
  have p105 := p102.lift 0
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := Cert.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p108 := p107.mul p3
  have p109 := Cert.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p110 := Cert.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p111 := p110.mul p15
  have p112 := p109.scale 2000
  have p113 := p112.lift 2
  have p114 := p113.add p111 (by decide +kernel)
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p116 := p115.mul p90
  have p117 := p114.scale 100
  have p118 := p117.lift 3
  have p119 := p116.lift 2
  have p120 := p118.add p119 (by decide +kernel)
  have p121 := p29.mul p120
  have p122 := p108.mul p121
  have p123 := p122.mul p90
  have p124 := p106.lift 3
  have p125 := p123.scale 20000000000000
  have p126 := p125.lift 1
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p124.sub p128 (by decide +kernel)
  have p130 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p131 := p130.mul p3
  have p132 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p133 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p134 := p133.mul p90
  have p135 := p132.scale 400000
  have p136 := p135.lift 3
  have p137 := p136.sub p134 (by decide +kernel)
  have p138 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p139 := p138.mul p90
  have p140 := p139.mul p90
  have p141 := p137.scale 10000
  have p142 := p141.lift 3
  have p143 := p142.sub p140 (by decide +kernel)
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p145 := p144.mul p90
  have p146 := p145.mul p90
  have p147 := p146.mul p90
  have p148 := p143.scale 20000
  have p149 := p148.lift 3
  have p150 := p149.sub p147 (by decide +kernel)
  have p151 := p15.mul p150
  have p152 := p94.scale 250000000000000
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p151 (by decide +kernel)
  have p157 := p131.mul p156
  have p158 := p129.lift 3
  have p159 := p157.scale 10000000000
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 2
  have p164 := p158.sub p163 (by decide +kernel)
  have p165 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p166 := p165.mul p3
  have p167 := p33.mul p166
  have p168 := p31.mul p38
  have p169 := p168.lift 4
  have p170 := p11.scale 10000000000
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p169.sub p173 (by decide +kernel)
  have p175 := p1.mul p174
  have p176 := p29.mul p17
  have p177 := p31.scale 10000000000
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.add p176 (by decide +kernel)
  have p181 := p180.mul p166
  have p182 := p175.scale 100000
  have p183 := p181.lift 4
  have p184 := p182.sub p183 (by decide +kernel)
  have p185 := p167.mul p184
  have p186 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p187 := p186.mul p3
  have p188 := p41.mul p187
  have p189 := p17.mul p65
  have p190 := p31.scale 200000
  have p191 := p190.lift 1
  have p192 := p191.lift 2
  have p193 := p189.lift 0
  have p194 := p192.sub p193 (by decide +kernel)
  have p195 := p194.lift 4
  have p196 := p11.scale 200000
  have p197 := p196.lift 0
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p195.sub p199 (by decide +kernel)
  have p201 := p188.mul p200
  have p202 := p201.scale 5000000000
  have p203 := p185.add p202 (by decide +kernel)
  have p204 := p1.mul p33
  have p205 := p204.mul p166
  have p206 := p205.add p188 (by decide +kernel)
  have p207 := p80.lift 4
  have p208 := p11.scale 100000
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p207.sub p210 (by decide +kernel)
  have p212 := p74.mul p211
  have p213 := p71.scale 100000
  have p214 := p213.lift 1
  have p215 := p214.lift 4
  have p216 := p215.add p212 (by decide +kernel)
  have p217 := p206.mul p216
  have p218 := p217.scale 100000
  have p219 := p218.lift 0
  have p220 := p203.add p219 (by decide +kernel)
  have p221 := p17.mul p220
  have p222 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p223 := p222.mul p3
  have p224 := p223.mul p11
  have p225 := p80.sub p27 (by decide +kernel)
  have p226 := p225.lift 4
  have p227 := p226.sub p210 (by decide +kernel)
  have p228 := p224.mul p227
  have p229 := p221.lift 4
  have p230 := p228.scale 100000000000000000000
  have p231 := p230.lift 0
  have p232 := p231.lift 1
  have p233 := p232.lift 2
  have p234 := p229.add p233 (by decide +kernel)
  have p235 := p164.scale 50000
  have p236 := p235.lift 4
  have p237 := p236.lift 4
  have p238 := p234.lift 3
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p237.add p240 (by decide +kernel)
  have p242 := p10.add p108 (by decide +kernel)
  have p243 := p242.mul p121
  have p244 := p33.mul p29
  have p245 := p1.mul p38
  have p246 := p245.lift 3
  have p247 := p90.scale 100000
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p246.add p249 (by decide +kernel)
  have p251 := p1.mul p17
  have p252 := p251.mul p166
  have p253 := p250.scale 100000
  have p254 := p252.lift 3
  have p255 := p253.add p254 (by decide +kernel)
  have p256 := p244.mul p255
  have p257 := p243.scale 100000000
  have p258 := p257.lift 1
  have p259 := p258.sub p256 (by decide +kernel)
  have p260 := p38.lift 0
  have p261 := p31.scale 100000
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p260.sub p263 (by decide +kernel)
  have p265 := p90.mul p65
  have p266 := p264.lift 3
  have p267 := p265.scale 50000
  have p268 := p267.lift 0
  have p269 := p268.lift 1
  have p270 := p269.lift 2
  have p271 := p266.add p270 (by decide +kernel)
  have p272 := p17.mul p187
  have p273 := p271.scale 100000
  have p274 := p272.lift 0
  have p275 := p274.lift 3
  have p276 := p273.add p275 (by decide +kernel)
  have p277 := p41.mul p276
  have p278 := p277.scale 100000
  have p279 := p259.sub p278 (by decide +kernel)
  have p280 := p279.mul p90
  have p281 := p280.scale 10000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p283.lift 3
  have p285 := p284.lift 4
  have p286 := p285.lift 4
  have p287 := p241.add p286 (by decide +kernel)
  have p288 := p25.mul p287
  have p289 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p290 := p289.mul p3
  have p291 := p6.sub p290 (by decide +kernel)
  have p292 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p293 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p294 := p293.mul p3
  have p295 := p54.mul p294
  have p296 := p292.scale 100000
  have p297 := p296.add p295 (by decide +kernel)
  have p298 := p291.mul p297
  have p299 := p298.mul p25
  have p300 := p290.mul p21
  have p301 := p300.scale 10000000000
  have p302 := p299.add p301 (by decide +kernel)
  have p303 := p17.mul p302
  have p304 := p290.mul p10
  have p305 := p304.mul p17
  have p306 := p305.mul p121
  have p307 := p306.mul p90
  have p308 := p303.lift 0
  have p309 := p308.lift 3
  have p310 := p309.lift 3
  have p311 := p307.scale 100000000
  have p312 := p311.lift 1
  have p313 := p312.lift 4
  have p314 := p310.add p313 (by decide +kernel)
  have p315 := p314.scale 1000000000000000
  have p316 := p315.lift 1
  have p317 := p316.lift 2
  have p318 := p317.lift 3
  have p319 := p318.lift 4
  have p320 := p319.lift 4
  have p321 := p288.sub p320 (by decide +kernel)
  refine p321.yes (m:=512) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=256) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 175
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 4 (B 2).1 (B 2).2
  let a16 := Pack.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 12 1 1)
  let a24 := a23.times (Pack.aff b 4 1 1)
  let a25 := a24.plus a21
  let a26 := Pack.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := Pack.aff b 24 (B 0).1 (B 0).2
  let a30 := Pack.const 89
  let a31 := Pack.const 12
  let a32 := a31.times a15
  let a33 := a30.times (Pack.const 2000)
  let a34 := a33.times (Pack.aff b 4 1 1)
  let a35 := a34.plus a32
  let a36 := Pack.const 81
  let a37 := Pack.aff b 2 (B 3).1 (B 3).2
  let a38 := a36.times a37
  let a39 := a35.times (Pack.const 100)
  let a40 := a39.times (Pack.aff b 2 1 1)
  let a41 := a38.times (Pack.aff b 4 1 1)
  let a42 := a40.plus a41
  let a43 := a29.times a42
  let a44 := a28.times a43
  let a45 := Pack.const gS
  let a46 := a45.times a3
  let a47 := Pack.const rX
  let a48 := a47.times a3
  let a49 := a46.times a48
  let a50 := a49.times a29
  let a51 := a6.times (Pack.aff b 4 1 1)
  let a52 := a51.plus a15
  let a53 := a1.times a52
  let a54 := a53.times (Pack.aff b 2 1 1)
  let a55 := a37.times (Pack.aff b 4 1 1)
  let a56 := a54.plus a55
  let a57 := a50.times a56
  let a58 := a44.times (Pack.const 1000)
  let a59 := a58.minus a57
  let a60 := Pack.const gB
  let a61 := a60.times a3
  let a62 := Pack.const rY
  let a63 := a62.times a3
  let a64 := a61.times a63
  let a65 := a15.times (Pack.aff b 24 1 1)
  let a66 := a29.times (Pack.aff b 4 1 1)
  let a67 := a65.plus a66
  let a68 := Pack.const 1
  let a69 := a37.times a68
  let a70 := a67.times (Pack.const 2)
  let a71 := a70.times (Pack.aff b 2 1 1)
  let a72 := a69.times (Pack.aff b 24 1 1)
  let a73 := a72.times (Pack.aff b 4 1 1)
  let a74 := a71.plus a73
  let a75 := a64.times a74
  let a76 := a75.times (Pack.const 50000)
  let a77 := a59.minus a76
  let a78 := a25.times a77
  let a79 := Pack.const rP
  let a80 := a79.times a3
  let a81 := a6.minus a80
  let a82 := Pack.const rO
  let a83 := a82.times a3
  let a84 := a68.times a83
  let a85 := a68.times (Pack.const 100000)
  let a86 := a85.plus a84
  let a87 := a81.times a86
  let a88 := a87.times a25
  let a89 := a80.times a21
  let a90 := a89.times (Pack.const 200000)
  let a91 := a88.plus a90
  let a92 := a91.times a43
  let a93 := a78.times (Pack.const 200)
  let a94 := a93.plus a92
  Pack.pass b 48 a94

lemma cash2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 100000 (cash2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(1.78+12*u 2+0.81*u 3))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(1.78+12*u 2+0.81*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 175
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p31 := Cert.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p32 := p31.mul p15
  have p33 := p30.scale 2000
  have p34 := p33.lift 2
  have p35 := p34.add p32 (by decide +kernel)
  have p36 := Cert.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p37 := hr 3
  have p38 := p36.mul p37
  have p39 := p35.scale 100
  have p40 := p39.lift 3
  have p41 := p38.lift 2
  have p42 := p40.add p41 (by decide +kernel)
  have p43 := p29.mul p42
  have p44 := p28.mul p43
  have p45 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p46 := p45.mul p3
  have p47 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p48 := p47.mul p3
  have p49 := p46.mul p48
  have p50 := p49.mul p29
  have p51 := p6.lift 2
  have p52 := p51.add p15 (by decide +kernel)
  have p53 := p1.mul p52
  have p54 := p53.lift 3
  have p55 := p37.lift 2
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p44.scale 1000
  have p59 := p58.sub p57 (by decide +kernel)
  have p60 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p61 := p60.mul p3
  have p62 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p63 := p62.mul p3
  have p64 := p61.mul p63
  have p65 := p15.lift 0
  have p66 := p29.lift 2
  have p67 := p65.add p66 (by decide +kernel)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p69 := p37.mul p68
  have p70 := p67.scale 2
  have p71 := p70.lift 3
  have p72 := p69.lift 0
  have p73 := p72.lift 2
  have p74 := p71.add p73 (by decide +kernel)
  have p75 := p64.mul p74
  have p76 := p75.scale 50000
  have p77 := p59.sub p76 (by decide +kernel)
  have p78 := p25.mul p77
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p80 := p79.mul p3
  have p81 := p6.sub p80 (by decide +kernel)
  have p82 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p83 := p82.mul p3
  have p84 := p68.mul p83
  have p85 := p68.scale 100000
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.mul p25
  have p89 := p80.mul p21
  have p90 := p89.scale 200000
  have p91 := p88.add p90 (by decide +kernel)
  have p92 := p91.mul p43
  have p93 := p78.scale 200
  have p94 := p93.add p92 (by decide +kernel)
  refine p94.yes (m:=48) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 213
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 3 (B 2).1 (B 2).2
  let a16 := Pack.aff b 15 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 15 1 1)
  let a24 := a23.times (Pack.aff b 3 1 1)
  let a25 := a24.plus a21
  let a26 := Pack.const gH
  let a27 := a26.times a3
  let a28 := Pack.const gS
  let a29 := a28.times a3
  let a30 := Pack.const gB
  let a31 := a30.times a3
  let a32 := Pack.const 1
  let a33 := a31.times a32
  let a34 := a29.times (Pack.const 2)
  let a35 := a34.plus a33
  let a36 := Pack.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (Pack.const 2000000000000000)
  let a42 := a41.times (Pack.aff b 3 1 1)
  let a43 := a42.plus a40
  let a44 := Pack.const 53
  let a45 := Pack.aff b 45 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := Pack.const 59
  let a48 := a47.times a15
  let a49 := a48.times a15
  let a50 := a46.times (Pack.const 200000)
  let a51 := a50.times (Pack.aff b 3 1 1)
  let a52 := a51.times (Pack.aff b 3 1 1)
  let a53 := a49.times (Pack.aff b 45 1 1)
  let a54 := a52.plus a53
  let a55 := a54.times a4
  let a56 := a43.times (Pack.aff b 45 1 1)
  let a57 := a56.times (Pack.aff b 3 1 1)
  let a58 := a55.times (Pack.const 4000)
  let a59 := a57.plus a58
  let a60 := a1.times a29
  let a61 := Pack.const rX
  let a62 := a61.times a3
  let a63 := a60.times a62
  let a64 := Pack.const rY
  let a65 := a64.times a3
  let a66 := a31.times a65
  let a67 := a63.plus a66
  let a68 := Pack.const gV
  let a69 := a68.times a3
  let a70 := a67.times a69
  let a71 := a70.times (Pack.const 200000)
  let a72 := a71.times (Pack.aff b 45 1 1)
  let a73 := a72.times (Pack.aff b 3 1 1)
  let a74 := a73.times (Pack.aff b 3 1 1)
  let a75 := a59.minus a74
  let a76 := a17.times a75
  let a77 := Pack.const rI
  let a78 := a77.times a3
  let a79 := a78.times a11
  let a80 := a76.times (Pack.aff b 1 1 1)
  let a81 := a79.times (Pack.const 200000000000000000000)
  let a82 := a81.times (Pack.aff b 45 1 1)
  let a83 := a82.times (Pack.aff b 15 1 1)
  let a84 := a83.times (Pack.aff b 3 1 1)
  let a85 := a84.times (Pack.aff b 3 1 1)
  let a86 := a85.times (Pack.aff b 3 1 1)
  let a87 := a80.minus a86
  let a88 := a25.times a87
  let a89 := Pack.const rP
  let a90 := a89.times a3
  let a91 := a6.minus a90
  let a92 := Pack.const rO
  let a93 := a92.times a3
  let a94 := a32.times a93
  let a95 := a32.times (Pack.const 100000)
  let a96 := a95.plus a94
  let a97 := a91.times a96
  let a98 := a97.times a25
  let a99 := a90.times a21
  let a100 := a99.times (Pack.const 200000)
  let a101 := a98.plus a100
  let a102 := a101.times a54
  let a103 := a102.times a17
  let a104 := a88.times (Pack.const 50)
  let a105 := a103.times (Pack.aff b 1 1 1)
  let a106 := a104.plus a105
  Pack.pass b 90 a106

lemma cash3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 100000 (cash3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.12*u 0+1.18*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.12*u 0+1.18*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![45,15,3,3,1]
  let b := 213
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := Cert.atom (x:=t) (s:=s) (b:=b) 53 25 2.12 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := Cert.atom (x:=t) (s:=s) (b:=b) 59 50 1.18 (by norm_num)
  have p48 := p47.mul p15
  have p49 := p48.mul p15
  have p50 := p46.scale 200000
  have p51 := p50.lift 2
  have p52 := p51.lift 2
  have p53 := p49.lift 0
  have p54 := p52.add p53 (by decide +kernel)
  have p55 := p54.mul p4
  have p56 := p43.lift 0
  have p57 := p56.lift 2
  have p58 := p55.scale 4000
  have p59 := p57.add p58 (by decide +kernel)
  have p60 := p1.mul p29
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p62 := p61.mul p3
  have p63 := p60.mul p62
  have p64 := Cert.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p65 := p64.mul p3
  have p66 := p31.mul p65
  have p67 := p63.add p66 (by decide +kernel)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p69 := p68.mul p3
  have p70 := p67.mul p69
  have p71 := p70.scale 200000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p73.lift 2
  have p75 := p59.sub p74 (by decide +kernel)
  have p76 := p17.mul p75
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p78 := p77.mul p3
  have p79 := p78.mul p11
  have p80 := p76.lift 4
  have p81 := p79.scale 200000000000000000000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.lift 2
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p80.sub p86 (by decide +kernel)
  have p88 := p25.mul p87
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p90 := p89.mul p3
  have p91 := p6.sub p90 (by decide +kernel)
  have p92 := Cert.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p93 := p92.mul p3
  have p94 := p32.mul p93
  have p95 := p32.scale 100000
  have p96 := p95.add p94 (by decide +kernel)
  have p97 := p91.mul p96
  have p98 := p97.mul p25
  have p99 := p90.mul p21
  have p100 := p99.scale 200000
  have p101 := p98.add p100 (by decide +kernel)
  have p102 := p101.mul p54
  have p103 := p102.mul p17
  have p104 := p88.scale 50
  have p105 := p103.lift 4
  have p106 := p104.add p105 (by decide +kernel)
  refine p106.yes (m:=90) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def cash4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
  let b := 165
  let a0 := Pack.const 1
  let a1 := Pack.const 2
  let a2 := Pack.const gY
  let a3 := Pack.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (Pack.const 100000)
  let a7 := a6.plus a5
  let a8 := Pack.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := Pack.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := Pack.const rT
  let a14 := a13.times a3
  let a15 := Pack.aff b 2 (B 2).1 (B 2).2
  let a16 := Pack.aff b 8 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (Pack.const 10000000000)
  let a23 := a22.times (Pack.aff b 8 1 1)
  let a24 := a23.times (Pack.aff b 2 1 1)
  let a25 := a24.plus a21
  let a26 := Pack.const gH
  let a27 := a26.times a3
  let a28 := Pack.const gS
  let a29 := a28.times a3
  let a30 := Pack.const gB
  let a31 := a30.times a3
  let a32 := Pack.const 1
  let a33 := a31.times a32
  let a34 := a29.times (Pack.const 2)
  let a35 := a34.plus a33
  let a36 := Pack.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (Pack.const 2000000000000000)
  let a42 := a41.times (Pack.aff b 2 1 1)
  let a43 := a42.plus a40
  let a44 := Pack.const 53
  let a45 := Pack.aff b 16 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := Pack.const 59
  let a48 := a47.times a15
  let a49 := a48.times a15
  let a50 := a46.times (Pack.const 200000)
  let a51 := a50.times (Pack.aff b 2 1 1)
  let a52 := a51.times (Pack.aff b 2 1 1)
  let a53 := a49.times (Pack.aff b 16 1 1)
  let a54 := a52.plus a53
  let a55 := a54.times a10
  let a56 := a43.times (Pack.aff b 16 1 1)
  let a57 := a56.times (Pack.aff b 2 1 1)
  let a58 := a55.times (Pack.const 4000)
  let a59 := a57.plus a58
  let a60 := Pack.const rI
  let a61 := a60.times a3
  let a62 := a61.times (Pack.const 2000000000000000)
  let a63 := a62.times (Pack.aff b 16 1 1)
  let a64 := a63.times (Pack.aff b 2 1 1)
  let a65 := a64.times (Pack.aff b 2 1 1)
  let a66 := a59.minus a65
  let a67 := a25.times a66
  let a68 := Pack.const rP
  let a69 := a68.times a3
  let a70 := a69.times a10
  let a71 := a70.times a17
  let a72 := a71.times a54
  let a73 := a72.times (Pack.const 400000000)
  let a74 := a73.times (Pack.aff b 1 1 1)
  let a75 := a67.minus a74
  Pack.pass b 32 a75

lemma cash4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 100000 (cash4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.12*u 0+1.18*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.12*u 0+1.18*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![16,8,2,2,1]
  let b := 165
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := Cert.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := Cert.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := Cert.atom (x:=t) (s:=s) (b:=b) 53 25 2.12 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := Cert.atom (x:=t) (s:=s) (b:=b) 59 50 1.18 (by norm_num)
  have p48 := p47.mul p15
  have p49 := p48.mul p15
  have p50 := p46.scale 200000
  have p51 := p50.lift 2
  have p52 := p51.lift 2
  have p53 := p49.lift 0
  have p54 := p52.add p53 (by decide +kernel)
  have p55 := p54.mul p10
  have p56 := p43.lift 0
  have p57 := p56.lift 2
  have p58 := p55.scale 4000
  have p59 := p57.add p58 (by decide +kernel)
  have p60 := Cert.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p61 := p60.mul p3
  have p62 := p61.scale 2000000000000000
  have p63 := p62.lift 0
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p59.sub p65 (by decide +kernel)
  have p67 := p25.mul p66
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p69 := p68.mul p3
  have p70 := p69.mul p10
  have p71 := p70.mul p17
  have p72 := p71.mul p54
  have p73 := p72.scale 400000000
  have p74 := p73.lift 4
  have p75 := p67.sub p74 (by decide +kernel)
  refine p75.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Fare where
  gS : ℕ
  gB : ℕ
  gM : ℕ
  gH : ℕ
  gY : ℕ
  gW : ℕ
  gV : ℕ

structure Move where
  rJ : ℕ
  rP : ℕ
  rO : ℕ
  rT : ℕ
  rX : ℕ
  rY : ℕ
  rI : ℕ

def Move.read (i : ℕ) : Move :=
  ⟨Bits.field20 i 0, Bits.field20 i 1, Bits.field20 i 2, Bits.field20 i 3,
   Bits.field20 i 4, Bits.field20 i 5, Bits.field20 i 6⟩

def Fare.accept (p : Fare) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 100000 ∧ m.rO ≤ 100000 ∧
    m.rX ≤ 100000 ∧ m.rY ≤ 100000) &&
    cash0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    cash1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    cash2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    cash3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    cash4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B

def height (T : ℝ) := 1.044-1.625*T
def lever (T : ℝ) := 7.44-6.39*T-2.7*T*T-6.5*T*T*T
def short (z T : ℝ) := height T-z*lever T
def fee (δ z T : ℝ) := δ*(1.78+12*z+0.81*T)
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,zero_add,half]
  · exact cash0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact cash1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact cash2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact cash3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact cash4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,100000)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0 s b m M Y w v

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
  let r := p.fare
  refine ⟨cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  have d : Inside 100000 (extend B) ![y 0,y 1,y 2,y 3,f] := by
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    norm_num [extend]
    constructor <;> linarith
  exact Tree.good (P:=fun x => r.goal (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound p.pick) p.tree d t

def run (ps : ℕ → Page) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 100000 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Page) (t : Tree 4) (B : Block 4)
    (z : run ps t B = true) : Covers B :=
  fun _ h => Tree.good (P:=fun x => Ready (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good x b h) t h z

lemma Covers.join {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers (Tree.lower B i m)) (r : Covers (Tree.upper B i m)) : Covers B := by
  intro y hy
  rcases le_total ((100000 : ℕ) * y i) m with e|e
  · refine l y (fun j => ?_)
    by_cases k : j = i
    · subst j
      simpa [Tree.lower] using And.intro (hy i).1 e
    simpa [Tree.lower,k] using hy j
  refine r y (fun j => ?_)
  by_cases k : j = i
  · subst j
    simpa [Tree.upper] using And.intro e (hy i).2
  simpa [Tree.upper,k] using hy j



def wave1Page0 : Page :=
  ⟨⟨84594,0,6990,17,12452,21947,1524⟩,Move.read,
  (Bits.readTree 5 0x7b9186260056a18626000000c0000010cfc61a800000061a8000000001f80493e17dd20b5f981c9c0b5f98000007261870538004e070538008304000004461c25a9c0000025a9c0abbc280000025414079920000007992004441de0000013ccc03aec0000001b030000000085000c355013200186a501db0030d45026b0061a8502fa00c3505)⟩

def wave1List : ℕ → Page := fun _ => wave1Page0

def wave1Tree : Tree 4 :=
  (.leaf 0)

theorem wave1 : Covers ![(1428,2174),(210000,400100),(5000,7800),(0,62000)] :=
  cover wave1List wave1Tree _ (by decide +kernel)



def wave0LPage0 : Page :=
  ⟨⟨79202,0,12900,46,0,12383,626⟩,Move.read,
  (Bits.readTree 5 0x1af861a7c61a8061a7c0000022c80bef98c3500bef9800000003180927c2c200000139242b58e30d402b58e0000017c000002e810448f800980448e0000002d4000003934c3303c000003303c00000002100124f96ac00000210ec1156200000115620000018580000091630258000000025800000007480000014724033c4000000153b0000000087000c355013900186a501ea0030d4503490061a8503f700c3505)⟩


def wave0LPage1 : Page :=
  ⟨⟨84251,189,10654,344,0,16409,1710⟩,Move.read,
  (Bits.readTree 4 0xc3500144d8c350000000c350000000780000026ac0c350000000c350000000004000927c2f0d784a428ae498003f0ae49800000500776057f40b73f000210b73e000000004000493e2e941d1ca2722c000002722c000001861a80431fc3ae3c000003ae3c00000001fc0124f970d40255e013ebc0000013ebc00000186a014e04034730000002d27000000007900186a5011e0030d4502670061a8503b700c3505)⟩


def wave0LPage2 : Page :=
  ⟨⟨56350,18815,57049,4545,0,8368,5053⟩,Move.read,
  (Bits.readTree 9 0x49d186a000000186a00000008dba007f78c350000000c350000000003c80b71b2cc6f806bc061a800000061a8000000001e405573164128096f030d400000030d4000000000f20249f0b9c13bc208ad5161970000416197000000ad44e60437cdc5a21c000005a21c00000002180249f165c8b5df8727e8ad78800000ad7880000055f17c140eef912fd10000012fd10000000087005573581a309e81f5b621d360000421d3600000192461a80412fc3d4bc000003d4bc000000021c010c8d7360c3500887f86b3a8000006b3a8000006a6186a011c060bb93000000bb9300000000870036ee5013a003d09502a000493e5df030d4024d26144be00000144be00000100030c4a261a60ced0000000ced0000000011000493eb4b0303a0293ba0a048000000a04800000101818216090027ac00018027ac000000c498c0048b35980a800000000a800000006083c59e44036bc000c8036bc00000314c305ae2d12a00a800000000a8000000184a1840e1691d00199000000010a00000000890000c35013e000186501e300030d5029800061a50345000c35503f900186a505600030d4509920061a850af500c3505)⟩


def wave0LPage3 : Page :=
  ⟨⟨72193,1484,5897,7275,0,8899,4793⟩,Move.read,
  (Bits.readTree 7 0x1215806b8061a800000061a8000000316c0eccc61a800000061a8000000001d005573162600000029078c350000000c350000000004380927c2d46007e707db617aad0000017aad000000815000000c96b1746b000001746b000000008800927c5b7b17c9e0f3191139c000001139c000000e32186a01132b0ea8f000000ea8f00000088c8c35008c65068e400000068e40000004a3461a804861c308940000030894000000022400dbb9404f800f425407c80124f968a030d40246721803c000001803c00000167e186a0134be09d090000009d090000000089002ab95cbc8c35009ee783d0a0000003d0a000000004480124faee3061a80536701247000000124700000023d2186a015dc70245700000024570000008eac619e459f3004ca40000004ca40000025a4186a0172e00090300000004a6000000008a00030d5014000061a501f6000c35502ab00186a504ca0030d45079c0061a85090300c3505)⟩


def wave0LPage4 : Page :=
  ⟨⟨80693,0,8531,929,0,17147,2298⟩,Move.read,
  (Bits.readTree 5 0x4f2a30d400000030d40000001ac0000011b4461a800000061a80000000020c0493e17000000489e0aa230004e8aa2300000071000000ad8216ab9055c416ab9000000008300927c5b8000001c5b0257900000025790000001480000085f6071080000007108000000004100249f2cab6024d840000024d84000002771005ece0000005ece000001428701f4c00000012330000000065000c35500f600186a501870030d4502e40061a85043e00c3505)⟩


def wave0LPage5 : Page :=
  ⟨⟨73252,126,5867,9263,0,7139,4929⟩,Move.read,
  (Bits.readTree 5 0x1919186a000000186a000000094a0aac83014a0b6923014a00000000e60249f0b1ba000001591229ca606cd429ca6000001d8e30d4021ffc1e988000001e988000001bdb186a01383108a4b0000008a4b000000ac5c61a80552cc10d780000010d78000002cc9186a01613702592000000143a000000008a000c355014000186a501f50030d4502a90061a85035d00c3505)⟩

def wave0LList : ℕ → Page :=
  Bits.lookupD (wave0LPage5)
    [wave0LPage0,
     wave0LPage1,
     wave0LPage2,
     wave0LPage3,
     wave0LPage4]

def wave0LTree : Tree 4 :=
  (Bits.readTree 4 0xa100001c00bc48f080001800791920000a005e24600d2007918800010025e43)

theorem wave0L : Covers ![(1428,2174),(135000,210000),(5000,14400),(0,31000)] :=
  cover wave0LList wave0LTree _ (by decide +kernel)


def wave0RPage0 : Page :=
  ⟨⟨79666,0,7924,165,0,24400,1671⟩,Move.read,
  (Bits.readTree 7 0x596061a800000061a8000000392417d950004a17d95000000c000000395c186a000000186a0000000008000f4245010e0124f85d0000005d0b1759a1866c1759a000000d000000982514ea4185a614ea4000000f000000a06515396186a0153960000000080007a125012c00927c5880000059508a70a0ba060a70a00000048000002e1844e2a83221c4e2a800000260000017d80245880f5e8245880000000102009eb0a025c00aae6b4000000c60e10c4e04f8a10c4e000000a00000066cc07ac081a3107ac08000000040802191ad40000034d94373c406b30373c4000002a000001b37817fc600f2217fc60000000102006ddca025c007a12a051000927cb5000000ec1109adc00ec209adc000000b8000007d7d839ae002a1039ae000000004080124faec000004332c1127000000112700000023000001181702ab600000026d100000093cb807940044e00794000000690000012a3e00ea700000004ef000000008300030d5011400061a501c2000c355026f00186a503c90030d4508840061a850a8800c3505)⟩


def wave0RPage1 : Page :=
  ⟨⟨73106,0,5307,6666,0,19903,4140⟩,Move.read,
  (Bits.readTree 7 0xe408c2f5800888c2f58000005a00000016930c350000000c350000000004200aae62c370000003c06186a000000186a000000000870124f85bd8000000ce583008830d40300880000017e800000587c097b780000097b78000004188000005e048a5d1000000a5d10000000044003d092809d00493e2ccb0000006f6c0915280000091528000005390000007b3887ded0000007ded0000000044002ab9ade48000008347073d580000073d580000064b800000883406b308000006b308000000044002191aeca0000008ca806236000000623600000076c8000009067058e200000058e20000000044001b772809e001e84a815200249f2c1b8000004a448247300000024730000002a8e00000269740cece000000cece000000011200493ebef00000014202047710000003fc000000088ac0000053f6c0904c000000904c000003bc00000574780484c000040484c00000241500000166ae007e00000000380000000008a00030d5013a00061a501f0000c35502a500186a5040f0030d4508470061a850a6000c3505)⟩

def wave0RList : ℕ → Page :=
  Bits.lookupD (wave0RPage1)
    [wave0RPage0]

def wave0RTree : Tree 4 :=
  (Bits.readTree 1 0x2000010025e43)

theorem wave0R : Covers ![(1428,2174),(135000,210000),(5000,14400),(31000,62000)] :=
  cover wave0RList wave0RTree _ (by decide +kernel)

theorem wave0 : Covers ![(1428,2174),(135000,210000),(5000,14400),(0,62000)] := by
  refine Covers.join 3 31000 ?_ ?_
  · rw [show Tree.lower ![(1428,2174),(135000,210000),(5000,14400),(0,62000)] 3 31000 = ![(1428,2174),(135000,210000),(5000,14400),(0,31000)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(1428,2174),(135000,210000),(5000,14400),(0,62000)] 3 31000 = ![(1428,2174),(135000,210000),(5000,14400),(31000,62000)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R



def tilt (B : Block 1) : Bool :=
  let b := 119
  let a0 := Pack.const 46
  let a1 := Pack.const 261
  let a2 := Pack.const 13
  let a3 := Pack.aff b 1 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (Pack.const 3200)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.minus a4
  let a8 := a0.times a7
  let a9 := Pack.const 186
  let a10 := Pack.const 639
  let a11 := a10.times a3
  let a12 := a9.times (Pack.const 400000)
  let a13 := a12.times (Pack.aff b 1 1 1)
  let a14 := a13.minus a11
  let a15 := Pack.const 27
  let a16 := a15.times a3
  let a17 := a16.times a3
  let a18 := a14.times (Pack.const 10000)
  let a19 := a18.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a17
  let a21 := Pack.const 13
  let a22 := a21.times a3
  let a23 := a22.times a3
  let a24 := a23.times a3
  let a25 := a20.times (Pack.const 20000)
  let a26 := a25.times (Pack.aff b 1 1 1)
  let a27 := a26.minus a24
  let a28 := a8.times (Pack.const 2500000000)
  let a29 := a28.times (Pack.aff b 1 1 1)
  let a30 := a29.times (Pack.aff b 1 1 1)
  let a31 := a30.plus a27
  let a32 := a3.times (Pack.const 20000000000)
  let a33 := a32.times (Pack.aff b 1 1 1)
  let a34 := a33.times (Pack.aff b 1 1 1)
  let a35 := a27.plus a34
  let a36 := a35.times a35
  let a37 := a31.times (Pack.const 2000000000000000)
  let a38 := a37.times (Pack.aff b 1 1 1)
  let a39 := a38.times (Pack.aff b 1 1 1)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.minus a36
  Pack.pass b 7 a41

lemma tilt_ok : Proves 1 100000 tilt (fun u => 0 ≤ 46*(height (u 0))+lever (u 0)-(lever (u 0)+u 0)*(lever (u 0)+u 0)) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 119
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 46 1 46 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 3200
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := p0.mul p7
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p11 := p10.mul p3
  have p12 := p9.scale 400000
  have p13 := p12.lift 0
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p16 := p15.mul p3
  have p17 := p16.mul p3
  have p18 := p14.scale 10000
  have p19 := p18.lift 0
  have p20 := p19.sub p17 (by decide +kernel)
  have p21 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p22 := p21.mul p3
  have p23 := p22.mul p3
  have p24 := p23.mul p3
  have p25 := p20.scale 20000
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p8.scale 2500000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.add p27 (by decide +kernel)
  have p32 := p3.scale 20000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 0
  have p35 := p27.add p34 (by decide +kernel)
  have p36 := p35.mul p35
  have p37 := p31.scale 2000000000000000
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 0
  have p41 := p40.sub p36 (by decide +kernel)
  refine p41.yes (m:=7) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def angles : Tree 1 := (.leaf 0)
lemma tilt_good : angles.run (fun B _ => tilt B) ![(0,62000)] = true := by decide +kernel

lemma lever_good {T : ℝ} (nt : 0 ≤ T) (ut : T ≤ 0.62) :
    0 ≤ 46*(height T)+lever T-(lever T+T)*(lever T+T) := by
  have h : Inside 100000 ![(0,62000)] ![T] := by
    intro i
    fin_cases i
    norm_num
    constructor <;> linarith
  exact Tree.good (P:=fun u => 0 ≤ 46*(height (u 0))+lever (u 0)-(lever (u 0)+u 0)*(lever (u 0)+u 0))
    (fun u B _ => tilt_ok u B) angles h tilt_good


variable {A H m T z a : ℝ}

lemma range (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) : z ≤ 0.144 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.range]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,d] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.9) h.nd.le, d,
    mul_lt_mul_of_pos_left x h.pz,x]

lemma high (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) :
    H+m*z ≤ height T := by
  unfold height
  linarith only [h.av,d,h.safe]

lemma low (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) :
    H ≤ short z T := by
  unfold short
  rcases le_total (lever T) m with l|l
  · linarith only [high h d,mul_le_mul_of_nonneg_right l h.pz.le]
  have p : 0 ≤ (m+T)^2-m := nonneg_of_mul_nonneg_right
    ((add_nonneg h.nh (mul_nonneg h.pm.le h.pz.le)).trans h.pal) h.nd
  have k : 0 ≤ m-1+2.31*T := by linarith only [h.bm,h.nt]
  have b : 46*z ≤ m+lever T+2*T-1 := by
    linarith only [h.small,mul_le_mul_of_nonneg_right d k,l,h.bm,h.ut]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr l),
    lever_good h.nt h.ut,mul_le_mul_of_nonneg_right d p,h.pal]

end Bay.Reef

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

namespace Bay.Reef
open Bits

def wave2LLLLPage0 : Page :=
  ⟨⟨0xf2a2,0x2b41,0x93e4,0,0x874,0x6d76,0x7dd⟩,Move.read,
  (Bits.readTree 6 0xc2928c3500c292800000480640a8145c7f0000005c7f000000001e40493e1675a81117a2ddc630d402ddc605470161620e9da0e7b8000000e7b802eff0cc30d40228b6105a600000105a60000019461a804b3a412640000001264000000309022763005570000000557000000186a014969012c50000000b57000000007900061a5011e000c35501cd00186a5027c0030d4503210061a8503c600c3505)⟩

def wave2LLLLList : ℕ → Page := fun _ => wave2LLLLPage0

def wave2LLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0,0x3c8c)] :=
  cover wave2LLLLList wave2LLLLTree _ (by decide +kernel)


def wave2LLLRLPage0 : Page :=
  ⟨⟨0x6560,0xd64f,0x2b23a,595,0,0x5986,0x972⟩,Move.read,
  (Bits.readTree 4 0x2729005e0c61a800000061a800000021d444074b82ec74000702ec6400000000fa0249f0b17db205c0a124a3000001249b000000d86160c3b3bc2ef7c005702e7e800000304612ec4e6f01c14c005d01c14c00000327186a01537c0208e000000208e000000008600186a501360030d4501e40061a85028d00c3505)⟩


def wave2LLLRLPage1 : Page :=
  ⟨⟨0x13554,0x1d78,0x7970,0,0xfd2,0x63fc,0x77b⟩,Move.read,
  (Bits.readTree 5 0x20e5e04f1430d400000030d400000011b9d04de2186a000000186a000000000790124f859fa8049688c0c50b3620c0c5022dd862307e01d288234d000000234d0000001d8c350080e6080f680000080f6800000004100249f2e461a80488fc27a6c0000027a6c000003430d4025606089a600000089a600000186a0137b1029420000001b620000000079000c355012600186a501d30030d45032f0061a8503d400c3505)⟩


def wave2LLLRLPage2 : Page :=
  ⟨⟨0x138ca,0x2430,0x9d5f,0x8fb,1,0x5dab,0x778⟩,Move.read,
  (Bits.readTree 4 0x435780c0bc61a800000061a800000037e266040b02030d400000030d40000000010a0249f0b8107a74862620c350000000c350017348709152150fc1e186a000000186a002be009fd17c6e10d0d0f125000000f125000000008800493e5f161846c11aba0970b000000970b000000f3f186a01342d03fc90000002eed000000008800186a5013c0030d4502a30061a85035500c3505)⟩


def wave2LLLRLPage3 : Page :=
  ⟨⟨0x7234,0xd779,0x2e9ad,385,0,0x6f21,0x86f⟩,Move.read,
  (Bits.readTree 5 0xd17000000186a000000186a0000000ad64000000c1768c3500c176800000003c80927c2d87e0235405cf00237c45cf000fa0037a2face1fde81bf62000001bf62000001380619c444f1c1f5f0000001f5f00000026b061a804b90410ae80000010ae800000333186a014ab6011eb00000011eb0000000086000c355013a00186a501ed0030d45029e0061a85034300c3505)⟩


def wave2LLLRLPage4 : Page :=
  ⟨⟨0x9d6c,0xa1c3,0x26719,0x126c,0,0x6636,0x1518⟩,Move.read,
  (Bits.readTree 6 0x1d7b00000030d400000030d40000001599300000186a000000186a000000000790155cc5d6c543200be3861a800000061a8000000002180493e16a314a450cf6c186a000000186a005c4d0c942eca41f0dc2902000000290200764011fa30b68209001bb1c000001bb1c000000011000927cb80c30d4024164136640000013664000001e6c30d402587c0e54c000000e54c000000011000493eb0231864613a7704b9a0000004b9a000000ea830d40290a4065c600000065c60000016de186a014abb00a3b000000087c000000008900061a5013c000c35501f100186a503590030d4504c00061a85057200c3505)⟩


def wave2LLLRLPage5 : Page :=
  ⟨⟨0x91b7,0xafbf,0x2066c,0xdbf,0,0x6804,0x140d⟩,Move.read,
  (Bits.readTree 5 0x3cce00000061a800000061a8000000247145f4024fe186a000000186a000000000860124f85980a13506aaa0c350000000c3500300804c71757c0e33d147fe00000147fe0355d0c3830be81dd861bd900001c1bd90000000010e00927cb23030c50226ac1011e000001011e00000174a30d40254680a606000080a6060000014d1186a01404b017d100000011470000000089000c355013d00186a501f10030d4503570061a85040800c3505)⟩

def wave2LLLRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRLPage5)
    [wave2LLLRLPage0,
     wave2LLLRLPage1,
     wave2LLLRLPage2,
     wave2LLLRLPage3,
     wave2LLLRLPage4]

def wave2LLLRLTree : Tree 4 :=
  (Bits.readTree 5 0xa100001c001c24700006002d6948000180e4488a0000a004fb060001001e464)

theorem wave2LLLRL : Covers ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0,0x3c8c)] :=
  cover wave2LLLRLList wave2LLLRLTree _ (by decide +kernel)


def wave2LLLRRLPage0 : Page :=
  ⟨⟨0x4007,0xff08,0x314db,285,0x4c2,0x883b,0x9f7⟩,Move.read,
  (Bits.readTree 4 0x1074209d4230d400000030d400000010d62010de17ae60692117ad500000000790124f85b9be01d56099d580941899cd806bf0480c0ce07ef106d39002a006d3080edf0680619b4497f81e6f0006b41e6f0014bc21c1869813270020b600057020b6000000008600186a501370030d4501e70061a85028c00c3505)⟩

def wave2LLLRRLList : ℕ → Page := fun _ => wave2LLLRRLPage0

def wave2LLLRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLRRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x1e46)] :=
  cover wave2LLLRRLList wave2LLLRRLTree _ (by decide +kernel)


def wave2LLLRRRLPage0 : Page :=
  ⟨⟨0xbdaf,0x6517,0x15f3f,0,610,0x78b5,0xa11⟩,Move.read,
  (Bits.readTree 9 0xc3460c3500c34600000050e1406e245a1c4000005a19000000001e40493e16aef80dee62fec230d402fec20935416dc40ca87169ab00000169ab04e200baad874790c076800000c07684e2004c181e11039414fa20000014fa20a28f00083003d095012800493e5d430d40226e016bdc0000016bdc0000213061a8046e5c28e040000028e0400000200c35008f4004b498000004b4980000000418013d62809900155cada30d402444011acc0000011acc00000130c350091b8043a200000043a2000000004100118c2c030d4024930102380000010238000001b186a01256507a940000007a94000000008100200a5012f0021915d186a01276d076f100000076f1000000c186a0127930737100000073710000000080001dc0580c3500938a8372580000037258000000040800e7ead0c350093ff8344a000000344a0000007186a0128bc0633e000000633e000000007f0019f05012b001b7750330001e84505e700249f59c61a80499fc161a000000161a00000035186a0126c404c760000004c76000000008200155c5d430d40249e6075920000007592000000010600249eb857512a43023af00000023af000000c2b3895d60090f000000090f000000616e84aaa401d080000001d080000030a88258d4009260000000926000001858712daa0004c000000003f00000000790000c35011e000186501c300030d5026800061a5030d000c355051800186a50d380030d450f310061a850fd600c3505)⟩


def wave2LLLRRRLPage1 : Page :=
  ⟨⟨0x527b,0xe278,0x2f2b5,0,0,0x8b0a,0xa51⟩,Move.read,
  (Bits.readTree 5 0x327a000000c350000000c3500000006e08800000c350000000c35001e728003c00927c2dd2e4176f851f8c61a8051f8c1e6382f678194a81a5cc000001a5cc0bee41161850c10996072ba00000072ba0000009fc61a8049b04137d800000137d800000230186a01357700f3f0000000f3f0000000086000c355013800186a501e90030d45028e0061a85033300c3505)⟩


def wave2LLLRRRLPage2 : Page :=
  ⟨⟨0x6739,0xc880,0x2e0e1,27,609,0x9196,0xb5f⟩,Move.read,
  (Bits.readTree 6 0x3d28800000c350000000c3500000007a5f000000c350000000c350021a08003c00927c2dad1006e4c56a641092056a640753c2e212084a82f49630d402f4960e958000f20124f8b85fa542d7b8394a8003b03948800018302d61bd9830d400000030d401e566000f200927cb1c30d4021324138320000013832024c611630d40232640ccde000000ccde000000010800493eb1030d4024d3407f860000007f8600000141861d12cf4021b50000b021b3000000a6186a0138eb009480000000859000000008400061a50131000c35501e100186a503410030d4504910061a8505db00c3505)⟩


def wave2LLLRRRLPage3 : Page :=
  ⟨⟨0x44ab,0xf996,0x2d330,505,761,0x9578,0xe60⟩,Move.read,
  (Bits.readTree 5 0x6126800000c350000000c350000000404300000061a800000061a8011a10001e40493e1681ca0000030b3430d4030b3409c4010b6ff82c6f8a1a5000010a1a501b5d8003f00493e2defac2e0203c988000343c900000002bc607b8381bc31f740002031f080002c002100124f97d230a92208860e8d4000000e8d4000001f28c350095ed0288a000008288a0000005b7186a014707013bf00000010860000000087000c355013900186a501ea0030d45033f0061a85048e00c3505)⟩

def wave2LLLRRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRRRLPage3)
    [wave2LLLRRRLPage0,
     wave2LLLRRRLPage1,
     wave2LLLRRRLPage2]

def wave2LLLRRRLTree : Tree 4 :=
  (Bits.readTree 3 0x30800018001c2460000a005ad280001044ac72)

theorem wave2LLLRRRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x1e46,0x3c8c)] :=
  cover wave2LLLRRRLList wave2LLLRRRLTree _ (by decide +kernel)


def wave2LLLRRRRLPage0 : Page :=
  ⟨⟨0x594b,0xdc3e,0x2e5ad,0x7ee,10,0x7dff,0x1151⟩,Move.read,
  (Bits.readTree 5 0x4c360257e8c350000000c35000000050b980c54861a800000061a8000000001e40493e16ab96191242d2ee000002d2ee09c46129173c80e984123bd0000d123bd03e670da46087c3ec1831abc0000031abc00000002180124f96b68c3278848e84c7a0000004c7a0000006d11869f12025080b600007080b6000000008700249f5a321866711b3803cc80000003cc8000000a0b186a013a2d00eb00000000eb00000000088000c355013c00186a502a20030d4504050061a8504aa00c3505)⟩


def wave2LLLRRRRLPage1 : Page :=
  ⟨⟨0x7dab,0xbad5,0x2b93f,0x1627,200,0x72e2,0x1d3e⟩,Move.read,
  (Bits.readTree 7 0x30d400000030d400000010c9600000186a000000186a000000000790155cc581a2a27402bba30d400000030d40000000010e0249f0b890a92c855a00c273000000c27303c0004a7171a40f97316a5e0000016a5e0784708091811c0ec6314d170000014d170895308ad186a0102f7127df00000127df0958e00088003d095013c00493e5946186a01195d0a250000000a250000000a2f186a011e5b08ce20000008ce20000000088002ab95b7d186a012283079440000007944000000d59186a01265e065d100000065d10000000088001e845013c00249f5a041865812e2804ff30000004ff30000009d60c2ee0992601d388000001d388000000044800927aeeb8614644de0407e080000007e08000003d4a3084c2872201fb40000001fb40000019f1184a6146700046700000003e7000000008900030d5013e00061a501f3000c355035c00186a5062c0030d4508470061a8508f900c3505)⟩


def wave2LLLRRRRLPage2 : Page :=
  ⟨⟨0x63ae,0xd2fe,0x267c1,0x1438,0,0x7002,0x1e3b⟩,Move.read,
  (Bits.readTree 6 0xc350000000c350000000770e000000c350000000c350000000003c00aae62d1dcc0454061a800000061a8000000001e40493e172451b9c3c22460f600000060f601c7682ad0bc6f067450a803800000a80382685061a783ff043d14c000003ce78000003938c35008189872980000007298016fd00043801e84a809600249f2c158c350088c28490d800000490d8000004ef8c35008f8d035150000003515000000004400124fae8d1868e1409e047ea00000047ea000000e8c30d40289f804fee0000004fee0000019fb186a014968009a100000007a3000000008900061a5013c000c35501ef00186a503570030d4505620061a85061200c3505)⟩

def wave2LLLRRRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRRRRLPage2)
    [wave2LLLRRRRLPage0,
     wave2LLLRRRRLPage1]

def wave2LLLRRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a000e1220001002d694)

theorem wave2LLLRRRRL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x1e46,0x3c8c)] :=
  cover wave2LLLRRRRLList wave2LLLRRRRLTree _ (by decide +kernel)


def wave2LLLRRRRRLPage0 : Page :=
  ⟨⟨0x1f78,0x11235,0x39ed5,0xbe1,508,0x87ed,0x19ee⟩,Move.read,
  (Bits.readTree 6 0x1690e0000030d400000030d4000000137f900000186a000000186a000000000790124f85ad9b800000c350000000c35004e2005eb3c3c5f43710c000003710c1aa203aa30be41f6060dd2e000000dd2e000001078c343898b50240f800040240f80000044630d32276ca0458c000040458c000001869f14af300bfd0000000bfd000000007900061a5012b000c35501dd00186a5028e0030d4503330061a8503d800c3505)⟩

def wave2LLLRRRRRLList : ℕ → Page := fun _ => wave2LLLRRRRRLPage0

def wave2LLLRRRRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLRRRRRL : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x2d69)] :=
  cover wave2LLLRRRRRLList wave2LLLRRRRRLTree _ (by decide +kernel)


def wave2LLLRRRRRRLPage0 : Page :=
  ⟨⟨0x6160,0xd1ed,0x306a0,0xb28,538,0x8f8a,0x1512⟩,Move.read,
  (Bits.readTree 7 0xee7600000186a000000186a0000000a3bd815570c350000000c350009560003c80927c2d43e43f32c5a93c000005a93c14508358176850dbf812c000000612bfd04bfa0ade2fdd41d25c231ba00000231ba0c2e01ab06141c3e88046b140000046b142031c0021c00f425404e80124f97a58c2ed084d20512b800038512b8000e043b8c35008bd2847d680000047d6800000004400155cacd78c35008db103bf60000003bf60000005c30c35008ea70307f800000307f8000000044000f422809e00124faf3c8c35008e8a024fd00000024fd00000047dc61748498800cce0000000cce0000000022400493d692a30a42263da03d220000003d22000001494184fb137f300f660000000f66000000f1b185851386f0041600000003cc000000008800030d5013d00061a501f2000c355035b00186a5062a0030d4508420061a8508e700c3505)⟩


def wave2LLLRRRRRRLPage1 : Page :=
  ⟨⟨0x58a0,0xd720,0x31696,0xf83,0x4a2,0x912d,0x1a51⟩,Move.read,
  (Bits.readTree 8 0x1d7b40000030d400000030d400000014a1600000186a000000186a0046bf000790124f85cc14fba0dd4f17349000001734905fa90d945d8743cffc49e5c0004c49e5c116702f08c240072b5865868001a065860002207261837f101800f9b5000000f9b506dc000087003d095013a00493e589c186a0110230eafe000000eafe08bf40974186a0116fd0978c000000978c02dc900088002ab95a43186a0121e6076500000007650000000b0c186a0123eb06b860000006b8600000000880021915c79186a01209105c000000005c000000000088001e84501f000249f5f8c186a0121650478d000000478d000000a078c332892d70199900000019990000000044800927ae424616384ce740762c000000762c00000320830b3626fd001de20000001de20000014616444e2a402530000000253000000234918683138cb01b6a0000000000000000008a0001865013500030d501ea00061a5029f000c355040800186a5078c0030d4509a40061a850a5400c3505)⟩


def wave2LLLRRRRRRLPage2 : Page :=
  ⟨⟨0x61bc,0xd037,0x305ac,0x156c,303,0x912b,0x1d98⟩,Move.read,
  (Bits.readTree 7 0xf4fe00000186a000000186a0000000a6e7000000c350000000c3500258c0003c80927c2f9c2ae201644a30d060000030d060cf2610442ee741c6e22934000004293400c7341718302a21d28a277840000027784105ea19e230b60202b022b2c0000022b2c122be00110007a12a027800927cbda230d4022eb215ab40000015ab4056621065186a011fde08e480000008e48005ba08b68c350090f403fd70000003fd700000000448013d62809f00155cacbc861a80482d01bee8000001bee8000002d8630d40241c00b636000000b6360000000112003d08a027c00493ebc37186a0122e20484c000000484c000000fde8c2aa099cf818d680000018d68000000044800927afc4c615a84e028076fc00000076fc00000306430b3a275b401f380000001f38000001987185a113f7c0040200000003bb000000008900030d5013e00061a501f3000c355035d00186a506e50030d4509010061a8509b300c3505)⟩


def wave2LLLRRRRRRLPage3 : Page :=
  ⟨⟨0x4927,0xd5c7,0x30fa9,0x1477,312,0x8449,0x21f3⟩,Move.read,
  (Bits.readTree 8 0x9d0807e4c186a000000186a0000000a027009aa8c350000000c350027100003c80927c2c742a6bc1445c2d634000002d6340dac018f8ba2507d01892d880000092d882a8186f1180230e66a1110e000001110e05f580ee2309341ff4222fea0000022fea131c80010e007a12a027400927cb0da30d40223361b2c0000001b2c01028812a230d4022d4a0fe62000000fe620000000110005572b45230d4023efc0df7e000000df7e00000159430d40245620cc42000000cc420000000110004322b81e30d402413e0aeb6000000aeb60000000110003d08a03e000493ebc6a30d4024ee808c0c0000008c0c00000132b186a01268c02fcb0000002fcb000000008900124f5df28c342094ed00d9b0000000d9b0000007644618584dc700370000000037000000030c6827a7e0130600000013060000017801864c13b47001c400000001ad00000000890001865012e00030d501e300061a50298000c355040100186a507850030d45099d0061a850a4f00c3505)⟩

def wave2LLLRRRRRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLLRRRRRRLPage3)
    [wave2LLLRRRRRRLPage0,
     wave2LLLRRRRRRLPage1,
     wave2LLLRRRRRRLPage2]

def wave2LLLRRRRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x3080001811e4c0a00001047930200320029683)

theorem wave2LLLRRRRRRL : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] :=
  cover wave2LLLRRRRRRLList wave2LLLRRRRRRLTree _ (by decide +kernel)


def wave2LLLRRRRRRRPage0 : Page :=
  ⟨⟨0x3a52,0xf59f,0x2c01c,0xdbe,0x851,0x8b13,0x1cee⟩,Move.read,
  (Bits.readTree 7 0x6133000000c350000000c350000000507340000061a800000061a80006a8001e40493e16ad3c169942d8d8000002d8d809c40117f240bbdf0fe93000170fe4e0000008545fd0c3e978384c000000384c013168002180124f960f8c35008185848de00000048de0000004f9186a010ffc062990000006299000000008700249f5be230d4024c0e0796c000000796c00000131830d4026fae03d7a0000003d7a0000012a30d1e297fe01ed20000001ed2000001350186a014dd20043a000000038e000000008900030d5013900061a501ed000c35502a000186a504060030d4505610061a85060600c3505)⟩

def wave2LLLRRRRRRRList : ℕ → Page := fun _ => wave2LLLRRRRRRRPage0

def wave2LLLRRRRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLLRRRRRRR : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] :=
  cover wave2LLLRRRRRRRList wave2LLLRRRRRRRTree _ (by decide +kernel)

theorem wave2LLLRRRRRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] 0 0x709 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] 0 0x709 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRRR

theorem wave2LLLRRRRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 3 0x2d69 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 3 0x2d69 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x2d69)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 3 0x2d69 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRRR

theorem wave2LLLRRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 1 0x44ac7 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 1 0x44ac7 = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 1 0x44ac7 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRRR

theorem wave2LLLRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 2 0x27d8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] 2 0x27d8 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] 2 0x27d8 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRRR

theorem wave2LLLRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 3 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x1e46)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRRR

theorem wave2LLLR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 1 0x3edf5 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 1 0x3edf5 = ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] 1 0x3edf5 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLRR

theorem wave2LLL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 2 0x24b8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] 2 0x24b8 = ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] 2 0x24b8 = ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLLR


def wave2LLRLPage0 : Page :=
  ⟨⟨0x14a32,493,0,0,0x33c1,0x7158,0x808⟩,Move.read,
  (Bits.readTree 6 0x61a800996461a800000061a800000034da81336861a800000061a8000000001e00493e1650000004bf50b8c68c3500b8c68025904c000001cd44224b000000224b005b7e1e0c35008cba84d288000004d2880730861a804bd98141ec00000141ec0000030d4026b06061ee00000061ee00000186a0142840208b0000000fde000000007900061a5011e000c35501c300186a502710030d45031f0061a8503ce00c3505)⟩

def wave2LLRLList : ℕ → Page := fun _ => wave2LLRLPage0

def wave2LLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0x3c8c,0x7918)] :=
  cover wave2LLRLList wave2LLRLTree _ (by decide +kernel)


def wave2LLRRLPage0 : Page :=
  ⟨⟨0x162a8,110,0x19a5,2,0x1284,0x69a8,0x74c⟩,Move.read,
  (Bits.readTree 4 0x5f4230d400000030d400000010c000001520061a800000061a80000000020c0493e1703dc1281e2d844000002d844000001068a10c401154c100000154c1000000007d00927c5b230cce1b3c42c0fe000002c0fe06d681b000001054f1008700000100870409d0008100493e5e30d4024a8a13ec40000013ec400000186a013d6a0475b00000032c5000000007900186a501240030d4502800061a8503ce00c3505)⟩


def wave2LLRRLPage1 : Page :=
  ⟨⟨0x12c40,0x12e6,0x42b3,0x198e,0x1412,0x5a29,0x15b4⟩,Move.read,
  (Bits.readTree 8 0x1c5dc066d230d400000030d400000010c4d04b77186a000000186a0000000de61f6480ca2030d400000030d40000000010e01e848a02580249f0b6b01b40831b7461a800000061a8009fd8288c3cd303b9206176800000617681f204354057cf0401cc5f4a8000005f4a81edb43d6c61a804336c4fec8000004fec816dcc202630d4022f201f170000001f17003d5610b3186a011ae00e471000000e4710145f08920c35008dc1069530000006953005720004480192d2809f0019f0a80f9801b7728153801e84a81ad80249f2c66061a804712c30790000003079000000240e30d4023b161786a000001786a0000000112005e9ab28d186a011e430b34c000000b34c0000000089002dc659dd0c35008fc1050a180000050a1800000004480155cada9461a80489142255c000002255c00000357230a32249c20e184000000e1840000000112003d08a027c00493ebf5e1799c12d2004761000000476100000089d851d9451c6c0954000000095400000023bd146ca1540d016f60000000c46000000008a00061a50140000c35501f500186a506330030d450a6e0061a850b2100c3505)⟩


def wave2LLRRLPage2 : Page :=
  ⟨⟨0x13159,0,0x129e,0x2558,774,0x5c9d,0x18cd⟩,Move.read,
  (Bits.readTree 5 0x16d9186a000000186a00000008ad00000046a9186a000000186a000000000880124f85a8168110876e177a900000177a9000000f6c5a0442ffd05466c000005466c00000002180249f17e1061a803e4a84853c000004853c000082686000002198e1c6b0000001c6b005d660011200927cb8570000013392089b500000089b500000081f861a804ee0c137700000013770000002f89000001533b02f4f00000015ac000000008a000c355014000186a501f50030d45035e0061a8504c000c3505)⟩

def wave2LLRRLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRLPage2)
    [wave2LLRRLPage0,
     wave2LLRRLPage1]

def wave2LLRRLTree : Tree 4 :=
  (Bits.readTree 2 0x82000010027d830032005ad24)

theorem wave2LLRRL : Covers ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0x3c8c,0x7918)] :=
  cover wave2LLRRLList wave2LLRRLTree _ (by decide +kernel)


def wave2LLRRRLLLPage0 : Page :=
  ⟨⟨0x132e2,0xf5c,0x2976,215,0x21aa,0x741b,0x9dd⟩,Move.read,
  (Bits.readTree 6 0x616861a800000061a80000002000000063a0186a000000186a000000000820124f85accc1494630c6a0000030c6a090301b8c81ce1c30d400000030d4009c441109a70883c789749000000974903e318004100249f2f30c35008b3a85a4e8000005a4e811a38538c3500928f0463780000046378000d85f0c3500930d8389b000000389b0000000042000f422809a00124fac6134c49f301180000028118000000023088e25a68027fa00054027fa000001c6186a012f220185b0000000d37000000008500061a5012e000c35501d700186a503e70030d4505390061a8505dc00c3505)⟩

def wave2LLRRRLLLList : ℕ → Page := fun _ => wave2LLRRRLLLPage0

def wave2LLRRRLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRRRLLL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] :=
  cover wave2LLRRRLLLList wave2LLRRRLLLTree _ (by decide +kernel)


def wave2LLRRRLLRLLPage0 : Page :=
  ⟨⟨0xdc8b,0x2f0f,0x9d1c,0x3fe,0x4f0,0x88ab,0xbed⟩,Move.read,
  (Bits.readTree 6 0xcbe0094f62c606000002c6060000010a13a780fd662c670000002c67000000001080249f0b521b3f819cf429172000002917209c401300a3a40846687c8b8000007c8b835e98745186a010fd20b776000000b77604842090b186a011d64066950000006695000000008800249f5d09186a0124e903be50000003be5000000d65181441317601ed80000001ed8000000e3b186a0135f3014820000000b25000000008800061a5013c000c35501f000186a503570030d4504090061a8504b900c3505)⟩


def wave2LLRRRLLRLLPage1 : Page :=
  ⟨⟨0x120af,0x189d,0x2bf3,106,0x3460,0x822a,0x919⟩,Move.read,
  (Bits.readTree 7 0x23ff1830700000183070000009a41d01c61a800000061a8000000001c80493e16081868c302705bdfc000005bdfc0f8103341d2fc1bd102beb2000002be9c0abe01e90a23f082070b4a9000000b4a905bcc8004300249f2eea186a0112d00cbcb000000cbcb050ae091a186a01202e0a0e2000000a0e202a2009c6186a0121ff08809000000880901ab5000880021915a8d186a0124f1072c400000072c4000000b72186a0127e90674200000067420000000088001b775013c001e84502a400249f5cc9186a01288c054e300000054e3000000d0b186a012a6f03bcc0000003bcc000000008800124f5c6f186a012d16022470000002247000000cb7181b3130df0103e000000103e000000dda1867f1334200e0c0000000717000000008800030d5013c00061a501f0000c355035800186a506db0030d45083e0061a8508ee00c3505)⟩

def wave2LLRRRLLRLLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLLRLLPage1)
    [wave2LLRRRLLRLLPage0]

def wave2LLRRRLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010026483)

theorem wave2LLRRRLLRLL : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLLRLLList wave2LLRRRLLRLLTree _ (by decide +kernel)


def wave2LLRRRLLRLRPage0 : Page :=
  ⟨⟨0xba85,0x7dc5,0x17b59,0,0xe2e,0x8e1a,0xa02⟩,Move.read,
  (Bits.readTree 7 0x3be100000061a800000061a80000002599e06f2830d400000030d4000000000f20249f0b3f7e0aa1d167c800000167c804e200c68b3488663389c010000009c0102af806b82f3b61f1ac2317400000231740c0c00010c00927cb80061a8043c4c2ab04000002ab04000003e48c35008e1c8445c000000445c0000004a48c35008f41836b600000036b60000000044000f422809d80124fadca8c35008fbb0291d000000291d0000006040c3428911301d0e0000001d0e0000000044000927ad940c2bf8947c811a280000011a28000005dc186a012ac9010a600000010a6000000abc185751300b008b2000000056d000000008800030d5013b00061a501ef000c355035700186a505710030d4506d40061a85077900c3505)⟩


def wave2LLRRRLLRLRPage1 : Page :=
  ⟨⟨0x41fc,0xfb12,0x2f6e8,552,0,0x9979,0xf22⟩,Move.read,
  (Bits.readTree 7 0x18a5c0000030d400000030d40000001f3780000030d400000030d40036f6115cc00000186a000000186a00494d0007900f4245011d0124f859f0d800000c31a0c3500c31a0271005a3700465c61a800000061a80223c0001e40249f16e59213cea30d400000030d40106801798c0e13417ee30000017ee3116310007900493e58c8c28207bd184e448000004e4480000046230d4021b7a17616000001761608c600010c005572bc9186a010c7e078d800000078d8000000b8861a804636c19afc0000019afc0000000218007a11404dc00927d7a2186a01196d04d860000004d8600000092e30cdc23da206b960000006b96000000010e00249ebf40c3488980581717800000171780000047f8c3378923780d518000000d518000000044000493ae540c3188948e007a000000007a00000007dc1869112d5a004a100000003ea000000008700030d5013b00061a502a1000c355040600186a506cc0030d4508160061a85096000c3505)⟩


def wave2LLRRRLLRLRPage2 : Page :=
  ⟨⟨0x12db2,0x1a64,0x2645,32,0x3a26,0x8057,0x97b⟩,Move.read,
  (Bits.readTree 6 0x904061a800000061a800000039780d94e30d400000030d4000000000ea0249f0b900782862470c056000000c0560271004e2208bc1fcf825d9c0000025d9c10ae61ea061a8044cc83c20c000003c20c1e07826cc61a8048a441e93c000001e93c000000022000927d76f861a804a5bc11bb00000011bb000000325186a012daa02e640000002e64000000f19186a0135fc019370000000cff000000008800061a5013a000c35501ee00186a503550030d4504070061a8504b500c3505)⟩


def wave2LLRRRLLRLRPage3 : Page :=
  ⟨⟨0x12b7e,0x2a70,0x47ef,0x48c,0x4e26,0x7fd5,0xd55⟩,Move.read,
  (Bits.readTree 7 0xc95b02df7186a000000186a0000000f2a3056a4186a000000186a000000000780124f85d605a6c862df0c350000000c35000000045f2343289c48d040000048b84000043828b68f07c1e0a776000000a77603b170004380249f2d068c350088f286e428000006e428240086390c35008fda04c190000004c1900b5d873f8c3500927003b980000003b980000000044000f422809e00124fac78061a8049dc4170a800000170a800000286a30d40254c6083440000008344000000011200249eb392186a012e91024d400000024d40000009c030c6e2640c0263a000000263a000001520186a0135d200f0e00000007ae000000008900030d5013c00061a501f1000c355035b00186a505770030d4506d30061a85078400c3505)⟩

def wave2LLRRRLLRLRList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLLRLRPage3)
    [wave2LLRRRLLRLRPage0,
     wave2LLRRRLLRLRPage1,
     wave2LLRRRLLRLRPage2]

def wave2LLRRRLLRLRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a00883a80001047930200640026483)

theorem wave2LLRRRLLRLR : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLLRLRList wave2LLRRRLLRLRTree _ (by decide +kernel)

theorem wave2LLRRRLLRL : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLRLR


def wave2LLRRRLLRRPage0 : Page :=
  ⟨⟨0x121f5,0xdb6,0,0x12aa,0x3ad0,0x72a4,0x16b7⟩,Move.read,
  (Bits.readTree 7 0x617b861a80617b8000002ee000000243b8c350000000c350000000004380927c2d53000000b02317b590000017b59014fb08a496872a80870d00297886d7000000462096640830889dee0000009dee0384b8004400249f2e040c35008ae305ea58000005ea5816cb86c68c350091ef047a300000047a300de007cf8c350093ba836c680000036c68000000044000f422809e00124fac87461a804b0d8158600000015860000002e6630d4025dd2079520000007952000000011200249ebe4c17b8c135920215a000000215a000000e9c2edce27786023a600000023a6000001f84177ae13f8000cf60000000662000000008900030d5013c00061a501f1000c355035b00186a505770030d4506d40061a85078700c3505)⟩

def wave2LLRRRLLRRList : ℕ → Page := fun _ => wave2LLRRRLLRRPage0

def wave2LLRRRLLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRRRLLRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x4baf,0x5ad2)] :=
  cover wave2LLRRRLLRRList wave2LLRRRLLRRTree _ (by decide +kernel)

theorem wave2LLRRRLLR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLRR

theorem wave2LLRRRLL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 1 0x44ac7 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 1 0x44ac7 = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 1 0x44ac7 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLLR


def wave2LLRRRLRLLLPage0 : Page :=
  ⟨⟨0x120a5,0x31f0,0xa31d,0x10a0,0x2d00,0x6e52,0x1171⟩,Move.read,
  (Bits.readTree 9 0x43b880aea861a800000061a80000002552e0a9fa30d400000030d4000000000f20249f0b4d4425ec2d6cc61a800000061a801391421e4508303be305df74000005df6c1846435c45c2d83baac5f814000005f814257683d0061a80411b05f47c000005f47c303040022000f425404f00124f962f230d4022cd226c900000026c90150e01245186a011a340fb12000000fb1205d65095b8c35008e0d8640d000000640d0028f0004480161fa809f0016e32cd1c61a80474842fe10000002fe1000000272630d4023b50178ae00000178ae00000001120053eab3e3186a011e270b92a000000b92a000000a1b0c35008f4f05afd8000005afd8000000044801437a809f0014992d29061a80478dc2bf40000002bf40000002ac230d4023dfe152c800000152c80000000112004c4aa027c004f58a0824005572b631186a011fab0a2ed000000a2ed000000b8b0c3500902004e370000004e37000000004480118c2e13461a8047be423eb00000023eb00000000224008645762a30d40238ec0eaba000000eaba0000000112003d08a055000493ebc42182c81232c05cac0000005cac000000dfd0bfee094068212300000021230000000044800927aed6c5f0244b4c80986800000098680000036742e2c227358027280000002728000001bf31705c13f8600bf700000006cd000000008900030d5013e00061a501f3000c355035d00186a50c8e0030d450eaa0061a850f5d00c3505)⟩


def wave2LLRRRLRLLLPage1 : Page :=
  ⟨⟨0x13156,0x1b39,0x5123,0x2220,0x2b35,0x5bc7,0x1a7b⟩,Move.read,
  (Bits.readTree 6 0x696001ba10c350000000c350000000428933982e208c350000000c350000000004200927c2d9187a3c059ad8c350000000c350023c104ccc53464387e85eff8000005eff81cb7c2bec30d402088823366000002336600186184e186a0115e9186a000000186a00dded0d9e0c35008d0107fc68000007fc68189300044801b772809f001e84a80f980249f2f6a461a8047a542f0fc000002f0fc0002420db186a0123400a4ea000000a4ea000000008a002ab958a2c61a804bf4c208100000020810000000022800927d6c4b186a01347104a200000004a20000000b224617304de3808e440000008e44000002dc2186a0140c5019af0000000d83000000008a00061a50140000c35501f600186a504170030d4506eb0061a85079f00c3505)⟩


def wave2LLRRRLRLLLPage2 : Page :=
  ⟨⟨0x11452,0x2356,0x65c8,0x2558,0x2875,0x5d5a,0x2004⟩,Move.read,
  (Bits.readTree 9 0x11e660813e30d400000030d40000001bb180d44a30d400000030d4000000000f00249f0b60c1aba41807830d400000030d400dac01e1428a0a1f8622e794000002e7940ab6a1944186a00f2fc17a4c0000017a4c09c400c080c35008b9209a148000009a1484e4100044801e84a809f00249f2fdac61a8045f7c3b008000003b0080ca3c2043186a01187c0fb56000000fb56068c90008a002f4d585f861a80462403b188000003b188141602210186a0118cf0d0b3000000d0b3018df0008a002d02588bc61a80467e02fffc000002fffc023e82294186a011aa10ba81000000ba81006990008a002b7c50140002c3f502ac002dc658b3c61a804700c2dba4000002dba40146c233b186a011cbb0b122000000b1220000b0008a0029f558d9861a80479902bb0c000002bb0c001e023c0186a011f6e0ab38000000ab38000000008a00286f50140002932590c461a80481002a084000002a0840000024e6186a0120590a52a000000a52a000000008a0026e85927061a8048cd427b100000027b100000000228009895407d8009eb14133800aae565a2186a0124b80988c000000988c0000009ac461a804997c2491800000249180000000228008c6166cd186a012a45085910000008591000000008a0021915a46c61a804b6401bffc000001bffc0000000228007a1140ab000927d7033186a0133630563a000000563a000000c05861a804d5bc0f2e0000000f2e0000000022800493d6f831829613b7a022c600000022c6000000beb05fe344fd84043b000000043b000000307202807800bbc0000000bbc0000017ff81457500002000000000000000000790001865011e00030d501d400061a5028a000c35503f600186a5100b0030d4512290061a8512dd00c3505)⟩

def wave2LLRRRLRLLLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRLLLPage2)
    [wave2LLRRRLRLLLPage0,
     wave2LLRRRLRLLLPage1]

def wave2LLRRRLRLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0838bc400010029683)

theorem wave2LLRRRLRLLL : Covers ![(0x594,0x709),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRLLLList wave2LLRRRLRLLLTree _ (by decide +kernel)


def wave2LLRRRLRLLRPage0 : Page :=
  ⟨⟨0x11a05,0x3c58,0xa02c,0x115d,0x2984,0x6f5a,0x11c7⟩,Move.read,
  (Bits.readTree 6 0x250940448630d400000030d4000000133ab051ab186a000000186a000000000790124f85bd022174167a830d400000030d400ab5414882884c1e4b62f98a000002f98a0ce401f1e2e0841e6ca2fa52000002fa5212482121f186a0105d317d440000017d440cc7100089003d095013d00493e5a918c35008c0e867308000006730809d885fbc61a8046a68294040000029404000000022400aae5775830d4023a4e1185e000001185e000001eca186a011f3b072c100000072c10000000089001e845013e00249f5f538c350090e302cb30000002cb300000079b861a8048d700fb4c000000fb4c000000022400493d7b8c302be25546047640000004764000001ed817e1e137ff018920000000d5a000000008900061a5013e000c35502a800186a5057c0030d4507990061a85084c00c3505)⟩


def wave2LLRRRLRLLRPage1 : Page :=
  ⟨⟨0x10ffd,0x350e,0x7c55,0x20a5,0x31dd,0x5ccc,0x1ec9⟩,Move.read,
  (Bits.readTree 7 0xfe8502d4e186a000000186a0000000928982b728c350000000c350000000003c80927c2c998835985d220c350000000c35001e5907f10af5d06f8e8bacb000000bacb02b5c0572061a803aae8578d800000578d81e604291e30d4021fa02766600000276661130c00112007a12a027c00927cb8df186a0118df0fecf000000fecf061340d130c35008d8905f550000005f550015f000448016e32ed1c61a80478782bd94000002bd940000038de30d40243801459000000145900000000112004f58a027c005572bdd2186a01249608d280000008d28000000832061a804b4181d55c000001d55c0000000228007a11404fc00927d688a186a012e05059920000005992000000b53860b484d224101580000010158000000022800493d6cc3182601396d024030000002403000000b3ac605e44f3e4046b800000046b8000002ba9184de13f2100b8f0000000639000000008a00030d5014000061a501f6000c355036200186a507a10030d4509bf0061a850a7300c3505)⟩

def wave2LLRRRLRLLRList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRLLRPage1)
    [wave2LLRRRLRLLRPage0]

def wave2LLRRRLRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010029683)

theorem wave2LLRRRLRLLR : Covers ![(0x709,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRLLRList wave2LLRRRLRLLRTree _ (by decide +kernel)

theorem wave2LLRRRLRLL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRLLR


def wave2LLRRRLRLRPage0 : Page :=
  ⟨⟨0x12a68,0x589,0,0x2362,0x1db6,0x6438,0x1c82⟩,Move.read,
  (Bits.readTree 6 0x3043430d403043400000165800000080ca30d400000030d4000000001100249f0b8ba000001407c305f430d40305f4075ec146b186a00d955178f300000178f304e200aa48c350084bb88bc58000008bc5840778004480249f2f4f861a804783027dec0000027dec0289c2222186a012f0e072a000000072a0000000008a00249f5b52c61a804ea101048c000001048c0000036060114515000a5a8000000a5a8000002f17186a01483a01a830000000ce1000000008a00061a5013a000c35501f000186a5035b0030d4504c50061a85057900c3505)⟩

def wave2LLRRRLRLRList : ℕ → Page := fun _ => wave2LLRRRLRLRPage0

def wave2LLRRRLRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRRRLRLR : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x4baf,0x5ad2)] :=
  cover wave2LLRRRLRLRList wave2LLRRRLRLRTree _ (by decide +kernel)

theorem wave2LLRRRLRL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRLR


def wave2LLRRRLRRLLLLPage0 : Page :=
  ⟨⟨0xfe96,0x5637,0x1204b,0x1469,0x3859,0x7105,0x160a⟩,Move.read,
  (Bits.readTree 7 0x13c00018b4186a000000186a0000000a3c8024640c350000000c350000000003c80927c2df0132220b688186a000000186a004e200cf62bc9a1dff42c34e000002c34a09c401cf42f1241e0142a93a000002a93a0bb80106c184360ffe4186a000000186a00e66a00089003d095013d00493e59020c35008add88b2f0000008b2f0476d0508861a8046368296d800000296d8000000022400aae56db430d40239a211ae00000011ae0000001b05186a011ef2073b500000073b50000000089001e845013e00249f582a8617ec4855c165300000016530000002067184f01260703f900000003f90000000008a00124f5fd00c02789914812c580000012c58000007eb85fc644d9d004aa80000004aa8000002068180331399e00bc7000000068f000000008a00030d5013f00061a501f4000c355036000186a506340030d4508500061a85090300c3505)⟩


def wave2LLRRRLRRLLLLPage1 : Page :=
  ⟨⟨0x10414,0x5891,0x103e2,0x1674,0x3f71,0x720c,0x1797⟩,Move.read,
  (Bits.readTree 6 0xaad30082a8c350000000c35000000058bc00b44061a800000061a80000002bf0809f3a30d400000030d4000000000f201e848a023c0249f0bd3c4f72429d4061a800000061a801943826285806c3a95c59f7c0000059f7c157c03ed8612303d70051eb40000051eb41fb5c002200124f965f430d40230861a20e000001a20e005061547186a011fb30af06000000af06004da00089002ab95c170c350091b10497b800000497b8000006e8c61a804a2c01e3e4000001e3e40000000224007a11404f800927d60ff186a012ca404bd00000004bd00000008bd861a1c4c3d0096080000009608000002422186a013d0a019730000000dc5000000008a00061a50140000c35501f600186a504ca0030d4506320061a8506e500c3505)⟩


def wave2LLRRRLRRLLLLPage2 : Page :=
  ⟨⟨0x125fd,0x15c2,0x32c9,0x20b2,0x2819,0x69ca,0x1c4b⟩,Move.read,
  (Bits.readTree 8 0x3e25186a000000186a00000009f50a19505ed7186a000000186a000000000880124f8599a06e880c7d7186a000000186a004e200a5c8c350068028c296000000c29602710054dc60ae4401a858cb80000058cb832160002240124f9763c30d40238a41ec84000001ec8411c261f6c186a011d3c0d86d000000d86d07335087c461a80476582cc88000002cc880c4d822d01869f11ec70a0d3000000a0d30239f0008a002625501400027ac501f5002ab958c8861a804868c212740000021274008682534186a0124cb078b600000078b6000000008a0021915975c61a804b1b41aa0c000001aa0c0000000228007a11407d800927d6b18186a013211044b200000044b2000000b830b0227662048b800000048b8000001e50186a013e5d018180000000cde000000008900061a50138000c35501ee00186a506e60030d4508500061a85090400c3505)⟩

def wave2LLRRRLRRLLLLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRRLLLLPage2)
    [wave2LLRRRLRRLLLLPage0,
     wave2LLRRRLRRLLLLPage1]

def wave2LLRRRLRRLLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000100064e1003200441d4)

theorem wave2LLRRRLRRLLLL : Covers ![(0x594,0x709),(0x44ac7,0x47930),(0x27d8,0x2968),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRRLLLLList wave2LLRRRLRRLLLLTree _ (by decide +kernel)


def wave2LLRRRLRRLLLRPage0 : Page :=
  ⟨⟨0x38d1,0xff4d,0x3e60e,0x5dc,62,0x9d78,0x124f⟩,Move.read,
  (Bits.readTree 8 0x33e780000061a800000061a8000000269860000030d400000030d40039d6000f20249f0b61aa01f41186a000000186a009c400bb75080d18b2ec800000b2ec8271005485fd2c3dee83d7d0000043d7d01c47c002140124f9738186a010dd10fb45000000fb45096500e3861a8044c5c26348000002634808c500021800aae57ca186a01205807868000000786800000081230d40249200de8a000000de8a0000010c461a80496981a9ac000001a9ac000000021c008029404e800864562d8c350093bf832a980000032a9800000477186a0129c505ec70000005ec70000000087001cfd595c30d40255bc0b32e000000b32e00000139c61a804b108153380000015338000000021c0067c1404e8006ddd40a80007a11412e000927d6ae0c3500946b8268f000000268f000000617186a0129e40432b000000432b000000008700155c5e4e30d40252da071e000000071e00000010f030d40256b605f820000005f820000000110001e84a027600249eb59030d0c2504403c3c0000003c3c000001ede30c5a2684e01de80000001de80000012185a214615008550000100851000000c2118660136690026f00000001f500000000880001865013500030d501e900061a5029d000c355056a00186a50bb20030d450d080061a850dad00c3505)⟩


def wave2LLRRRLRRLLLRPage1 : Page :=
  ⟨⟨0xf978,0x58be,0x1264e,0x18e0,0x3bcf,0x730e,0x1924⟩,Move.read,
  (Bits.readTree 8 0x9a2c80ded0c350000000c35000000050dac1334c61a800000061a8000000001e40493e17de099f405ca10c350000000c3500271005ad8b196872df0b368800000b36882af8043b05e9ac3fe2452470000005247026b80002240124f96eb230d402267426b760000026b761d7c41948186a011cfe0ec22000000ec220810f0dda0c35008e2b86d790000006d7903a350738061a8047038322880000032288199f800224009895404f8009eb1407cc00aae57c0830d402394615dc40000015dc4068301f25186a011d6809c310000009c3101076000890023185f7e8c350090f9043fe00000043fe00000000448010c8ac25e30d40248aa0e962000000e9620000000114003d08a055200493eb2980c3500929302d050000002d0500000049ee30d4024d5407f4a0000007f4a000000011400249eb2200c1e80978781291000000129100000048ac3057026560024b200000024b200000107a184a8134c200d2c000000076e000000008900030d5013f00061a501f5000c355036100186a5090a0030d450a730061a850b2600c3505)⟩


def wave2LLRRRLRRLLLRPage2 : Page :=
  ⟨⟨0x108bc,0x3cc2,0x8d34,0x1524,0x471e,0x6fb3,0x19b5⟩,Move.read,
  (Bits.readTree 8 0x70eb8176a8c350000000c3500000006e6110b304e9f186a000000186a000000000870124f85b0e1f1ee183fa30d400000030d4009c40176c59908396544ff28000004fbd00bb802fb05d5343fdc85a374000005a3742b6a0002200124f97bd861a8045d744ef70000004ef703bc50210430d40239ea1871c000001871c0831800112005572b375186a011e0c09c4b0000009c4b015250a978c35008f5e845f680000045f6803c38570861a80480802089800000208980000000224008029404f80086456bec30d40245780f126000000f12600004174f186a0125f106c660000006c660000000089001b775013e001e845035d00249f5c058c3500956a82c830000002c83000000760461a804be700fb94000000fb94000000022400493d622e186a0131bd022ff00000022ff00000089f061a804ced8042ec00000042ec0000023b8186a0139b000d6800000006d5000000008a00030d5014000061a501f6000c355036000186a508520030d4509b90061a850a6c00c3505)⟩


def wave2LLRRRLRRLLLRPage3 : Page :=
  ⟨⟨0x1349a,0x10b3,5,0x21ce,0x5198,0x6794,0x1fb4⟩,Move.read,
  (Bits.readTree 8 0x73b030d400000030d40000001311a0bd9e30d400000030d4000000000f00249f0b5aa0af4a167d230d400000030d4009c4015ec186a00c14418386000001838604e2009248b7d8081198b8c4800000b8c4860148004480249f2dc6461a8046678484f800000484f829d0832b030d4023dae1ab76000001ab7609cda00112005572bd81186a011f730a43a000000a43a02706080cc61a8047f94258340000025834075182151186a0120b40828c000000828c000450008a00200a501400021915870461a8048c801e0ec000001e0ec0000022dc186a01282806c480000006c48000000008a001b7750140001e845036100249f5890461a804c17016df80000016df800000266a186a0139610407d000000407d000000008a00124f5b8e861a804feb408e980000008e98000002eae186a0141300108c000000108c0000008619a85148c01c380000001c38000003b90186a014645000020000000000000000008a0001865013400030d501ea00061a502a0000c355040c00186a509030030d450a6d0061a850b2100c3505)⟩

def wave2LLRRRLRRLLLRList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRRLLLRPage3)
    [wave2LLRRRLRRLLLRPage0,
     wave2LLRRRLRRLLLRPage1,
     wave2LLRRRLRRLLLRPage2]

def wave2LLRRRLRRLLLRTree : Tree 4 :=
  (Bits.readTree 3 0x3082000010028a03003200064e1006400441d4)

theorem wave2LLRRRLRRLLLR : Covers ![(0x594,0x709),(0x47930,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRRLLLRList wave2LLRRRLRRLLLRTree _ (by decide +kernel)

theorem wave2LLRRRLRRLLL : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] := by
  refine Covers.join 1 0x47930 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] 1 0x47930 = ![(0x594,0x709),(0x44ac7,0x47930),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] 1 0x47930 = ![(0x594,0x709),(0x47930,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLLLR


def wave2LLRRRLRRLLRLPage0 : Page :=
  ⟨⟨0x107a4,0x4ec7,0x117a5,0x2639,0x2c0d,0x6813,0x1e12⟩,Move.read,
  (Bits.readTree 10 0x14f9c01825186a000000186a0000000b26f817fb0c350000000c350000000597b81084461a800000061a8000000001e40432396d60b35182b290c350000000c3500000000043807a12280e880927c2ed00a36d0523a8c350000000c3500469e85c8c5cde43721c61a800000061a801fb003bd630d401d2702a670000002a670132241f37186a0106c3186a000000186a0140f900089003d095013e00493e5934c61a80458104315800000431582b1742736186a0118070ff0a000000ff0a09e000a53861a80457f83bb3c000003bb3c22bbc0022800b0fd4050000b7196a6d186a01180e0dc08000000dc08063f90ace461a80460b4369e800000369e8199702b9e186a0118480d1ac000000d1ac055010008a002993501400029f55af7c61a804633c2c634000002c634026082c4a186a011a310aae0000000aae00000d0008a00286f501400029325af3461a8047728279ec00000279ec0000000228009eb14106000aae56da7186a0122d708c210000008c21000000c5c061a804c15c1d3c0000001d3c00000000228007a114050000927d7070186a01300504a460000004a46000000c26861a804c3c0090980000009098000002e891862b13a96017110000000d20000000008a00061a50140000c35501f600186a509c80030d450be70061a850c9b00c3505)⟩


def wave2LLRRRLRRLLRLPage1 : Page :=
  ⟨⟨0x1083f,0x4ced,0xe25e,0x261c,0x34a8,0x667b,0x1f75⟩,Move.read,
  (Bits.readTree 7 0xa43e00c058c350000000c35000000056bbc0e94861a800000061a80000002bd0b0b282a390c350000000c3500000000043807a122809600927c2ebe09ef38527b0c350000000c350040c606530603843218c5de40000005de4018240398a30d401dcda30d400000030d40148301e77186a01067b186a000000186a012f3e00089003d095013e00493e58e1861a8045c6039f6c0000039f6c19dc0286f186a0119f60b8ba000000b8ba0189c0ab7461a8046f082720400000272040000000228009eb14050000aae56bae186a01239a08afc0000008afc000000c80861a804a5901c650000001c6500000000228007a114050000927d719a186a013056048e800000048e8000000c75c61a804cc1008d400000008d4000000330b186a013d760180c0000000d10000000008a00061a50140000c35501f600186a505840030d4507a30061a85085700c3505)⟩


def wave2LLRRRLRRLLRLPage2 : Page :=
  ⟨⟨0x1093c,0x1cd2,0x4f42,0x288b,0x1a4a,0x64a0,0x21e0⟩,Move.read,
  (Bits.readTree 6 0x21898c194800000c19480000062ae0808b186a000000186a000000000770124f85b2907cce0e149186a000000186a004e200d8c8c350067eb0b6c3000000b6c3027100713461a80409dc4f828000004f8282c2d8002240124f9668c186a0117a00d590000000d5900723c0a6d861a80480f4252540000025254049ec0022800aae56f5a186a012413078450000007845000000ccb061a804c30818f7c0000018f7c0000000228007a114050000927d722f186a0133e0040230000004023000000c9a460ba04e1c007b280000007b28000003380186a013f27015b00000000b87000000008a00061a50140000c35501f600186a504ce0030d4506380061a8506ec00c3505)⟩

def wave2LLRRRLRRLLRLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRRLLRLPage2)
    [wave2LLRRRLRRLLRLPage0,
     wave2LLRRRLRRLLRLPage1]

def wave2LLRRRLRRLLRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000100064e1003200441d4)

theorem wave2LLRRRLRRLLRL : Covers ![(0x594,0x709),(0x44ac7,0x47930),(0x2968,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRRLLRLList wave2LLRRRLRRLLRLTree _ (by decide +kernel)


def wave2LLRRRLRRLLRRPage0 : Page :=
  ⟨⟨0x10f3a,0x4456,0xced7,0x29f0,0x4a1b,0x6736,0x2439⟩,Move.read,
  (Bits.readTree 10 0x52af00469c61a800000061a80000002b3e80739630d400000030d40000001b715dfa0575d186a000000186a0000000008500f4245012a0124f85f1b13cf709dd9186a000000186a008d3d08c40aeff878aa0b97a800000b97a82af9867d4605943eba458eac0000058eac30f34002240124f96039186a011817107db00000107db0914e0941061a804665838a4c0000038a4c1ab14285a186a0118f60d13d000000d13d05e520a8e861a8046354332f400000332f416e502b53186a01184f0c5f2000000c5f2054260af1461a804618c2d12c000002d12c092800022800940140500009589407d800989540ab0009eb140d8800aae56bef186a0119250b1d2000000b1d20209c0b06461a80467742b044000002b0440510c002280090f56c00186a011b430a983000000a98300e830b0b461a8046fe029da40000029da40351000228008de540500008f6d6c27186a011cdd09e020000009e020009d0b2d461a8047748268e400000268e4000100022800895140500008c616cab186a011fe9093870000009387000000b78061a80487482336000000233600000000228008029405000086456df9186a0125b407f5c0000007f5c000000c53461a804a3201c668000001c6680000000228006ddd40500007a1141bc000927d7545186a012bba05b160000005b16000000d96c61a804cc5c103c000000103c0000000022800493d75c6186a0135bb024ba00000024ba000000d810618b04df80046c800000046c8000003719186a013c8000ce000000006e0000000008a00030d5014000061a501f6000c355036200186a50ec20030d45102c0061a8510e000c3505)⟩


def wave2LLRRRLRRLLRRPage1 : Page :=
  ⟨⟨0x10ded,0x47d2,0xb928,0x2a1a,0x4e83,0x6570,0x2561⟩,Move.read,
  (Bits.readTree 7 0x29dea021d430d400000030d400000015f930357c186a000000186a0000000b09802a9a8c350000000c350000000003c807a122808f00927c2f8b09f1e04ea80c350000000c35003d6d0502c5c61c372505a0d8000005a0d8119443272306a01f95c2d0fa000002d0fa171320011200927cbf99186a01181710894000001089408de1091f461a80465903928c000003928c1958c2721186a0119f30ba3e000000ba3e02fb50008a0027ac50140002ab95a20c61a80479cc2718c000002718c012982abb186a01218f08bbb0000008bbb000000008a0021915b3bc61a80494b41d8bc000001d8bc0000000228007a11407d800927d73f7186a012ba205b3f0000005b3f000000de8461a804d6f4103c400000103c4000000022800493d7702186a0138c7024940000002494000000dd5061a804e960045ec00000045ec000003889186a01400400d580000000707000000008a00030d5014000061a501f6000c355036200186a507a50030d45090f0061a8509c300c3505)⟩


def wave2LLRRRLRRLLRRPage2 : Page :=
  ⟨⟨0x11d75,0x1002,0,0x2ba5,0x3c54,0x60d1,0x2740⟩,Move.read,
  (Bits.readTree 6 0x613cc61a80613cc000002e740000018af861a800000061a8000000002200493e17658000003060061a800000061a801388038a830d4018f782e31c000002e31c09c401adc182ec0fc7c155d900000155d90c6420008900493e583a461a804611441bf40000041bf42b1a423d9186a011dd60b066000000b0660345a0008a002ab95a1e861a804840021000000002100004bdc2d8e186a012680067da00000067da000000008a001e845014000249f5a75861a804e970148000000014800000003791186a01385f039110000003911000000008a00124f5dc4461a804ed9007f900000007f90000003828186a0145bf016110000000b88000000008a00061a50140000c35502ac00186a505840030d4506ee0061a8507a200c3505)⟩

def wave2LLRRRLRRLLRRList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRRLLRRPage2)
    [wave2LLRRRLRRLLRRPage0,
     wave2LLRRRLRRLLRRPage1]

def wave2LLRRRLRRLLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000100064e1003200441d4)

theorem wave2LLRRRLRRLLRR : Covers ![(0x594,0x709),(0x47930,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRRLLRRList wave2LLRRRLRRLLRRTree _ (by decide +kernel)

theorem wave2LLRRRLRRLLR : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 1 0x47930 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x44ac7,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] 1 0x47930 = ![(0x594,0x709),(0x44ac7,0x47930),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLLRL
  · rw [show Tree.upper ![(0x594,0x709),(0x44ac7,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] 1 0x47930 = ![(0x594,0x709),(0x47930,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLLRR

theorem wave2LLRRRLRRLL : Covers ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 2 0x2968 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLLR


def wave2LLRRRLRRLRLPage0 : Page :=
  ⟨⟨0xf952,0x35c1,0x755a,0x10bd,0x27a9,0x6e37,0x16ae⟩,Move.read,
  (Bits.readTree 7 0xaade0935c30d400000030d400000010fc2a1181c17c61a800000061a80000000021c0493e171f0b5480e17718350000001835004e200e84268141cb402e796000002e7900abe016b02ed661f9ee274bc00000274bc102a40011000927cbd0630bf22281e16bea0000016bea00000104d186a011af6099410000009941001c900089002ab959038c350090ca045ab80000045ab8000004db461a8048c3c1fe74000001fe7400000002240086456b0a30d402443e0d602000000d6020000000112003d08a03e600493ebab0186a01232e0523c000000523c000000ecc0c328092cc01d110000001d110000000044800927af3fc611344ac18083580000008358000003a40302cc260080204c000000204c000001df918397132d500b0500000005e8000000008900030d5013e00061a501f3000c355035d00186a506e50030d45084c0061a8508fe00c3505)⟩


def wave2LLRRRLRRLRLPage1 : Page :=
  ⟨⟨0xffe8,0x5960,0xccd7,0x1465,0x5397,0x73e2,0x1a03⟩,Move.read,
  (Bits.readTree 7 0x13e490113a186a000000186a0000000a45f01f9e0c350000000c350000000003c80927c2e1712ad30ad64186a000000186a004e200ab61644f0dae015a450000015a4504e200c5d17df30f711161f700000161f7088130008800493e5e78186a01156c0ca76000000ca760310f08d98c35008fcf04abb0000004abb0059704f9061a80493901e254000001e2540000000224007a11404f800927d6d6c30d402557a0bbce000000bbce000001d63186a012cc6041f300000041f3000000008900124f58c8861a804bd5c091780000009178000002386075c4f3c003e600000003e60000002462186a0137c300cc000000006b3000000008a00030d5013a00061a501f0000c355035a00186a505780030d4506e00061a85079300c3505)⟩


def wave2LLRRRLRRLRLPage2 : Page :=
  ⟨⟨0xfc48,0x5155,0x9c44,0x1440,0x4e98,0x721d,0x1a56⟩,Move.read,
  (Bits.readTree 8 0x87af00f838c350000000c35000000072612d1103fdd186a000000186a000000000870124f85ba221e801757c30d400000030d4009c401d305f168332344d0fc000004d0d007d0028dc60414412d03a8d0000003a8d000008002200124f97f5c61a80465e43187c000003187c0d580295e30d4023fd21207a000001207a01ac6179d186a0124e80738b000000738b0000000089001e845013e00249f5d378c3500969d02d270000002d27000000414630d40264f807f3c0000007f3c000000011400249eb1cf8c35009afb011ac00000011ac0000004571869513b600125f000000125f000000911061a804e4680209c000000209c000003487186a013ed7000020000000000000000008a0001865014000030d501f300061a502a9000c355041400186a506320030d4507990061a85084c00c3505)⟩


def wave2LLRRRLRRLRLPage3 : Page :=
  ⟨⟨0x11aec,0x18fd,0x945,0x1cc1,0x4759,0x667d,0x2064⟩,Move.read,
  (Bits.readTree 7 0x380a30d400000030d400000011fc08b060bd5230d400000030d4000000001100249f0bcdc0606432c9c61a800000061a8013880360c12f86fea88716000000870180000042885f3ac3d72060a780000060a7836988002240124f97ee461a80481fc2f51c000002f51c0df482c0c30d4024224111d000000111d001a741835186a0126ce06db80000006db80000000089001e845013e00249f5d7c0c3500968e02b220000002b220000006f1c61a804e0c80f638000000f638000000022400493d6543186a013c58021810000002181000000ac8061a804f68803df00000003df0000002c64186a01437d00df100000006d5000000008a00030d5014000061a501f6000c355036000186a5057e0030d4506e20061a85079500c3505)⟩

def wave2LLRRRLRRLRLList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRRLRLPage3)
    [wave2LLRRRLRRLRLPage0,
     wave2LLRRRLRRLRLPage1,
     wave2LLRRRLRRLRLPage2]

def wave2LLRRRLRRLRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a000f862006e00883a800010479302)

theorem wave2LLRRRLRRLRL : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRRLRLList wave2LLRRRLRRLRLTree _ (by decide +kernel)


def wave2LLRRRLRRLRRPage0 : Page :=
  ⟨⟨0x105f9,0x3f97,0x9973,0x25b3,0x3272,0x6298,0x225a⟩,Move.read,
  (Bits.readTree 9 0xf4fd03025186a000000186a0000000ff1218e05a18186a000000186a000000000840124f85c3e10fa20af57186a000000186a009c900ae98b40906cc98bc97800000bc97833a80721061a8038e9461a800000061a802af84377430d4020e1a2f69c000002f69c2099600112007a12a027c00927cbf8a186a0118301243000000124300b198086fc61a80460f037b440000037b44154f40022800b719648f186a0118130db81000000db81061820980c61a80461a831e0c0000031e0c0db5426c6186a01186b0c215000000c215031770008a00286f50140002932594a861a80479cc28b9c0000028b9c0000000228009eb140ab000aae566b5186a0122eb097a300000097a3000000a39061a804986822280000002228000000002280086456b93186a012896072c100000072c1000000008a001e84501f600249f5cb7861a804a2b815da80000015da80000032981865b12b8503e0c0000003e0c000000008a00124f5c7e060ef44c6a808c700000008c7000000321a1822a13538011480000001148000000c8e8604a04dc0c021e800000021e8000003305183881364f0058c000000030c000000008a0001865014000030d501f600061a502ac000c355041800186a50a7d0030d450c9c0061a850d5000c3505)⟩


def wave2LLRRRLRRLRRPage1 : Page :=
  ⟨⟨0x111bb,0x3356,0x58b3,0x2913,0x492f,0x6245,0x26e8⟩,Move.read,
  (Bits.readTree 8 0x1a8220650030d400000030d400000010cb205ab2186a000000186a000000000790124f85df20f6150a9bf186a000000186a009c4009780b16586e648b5e8800000b5e402328862e85ecec3e5b8619b000000619b040ec4002240124f97c3e30d4022ec42038e000002038e1081e114a8c35008cb98734080000073408354a84bf230d402304c195ac00000195ac091f413a60c35008c4e85bff8000005bff818a680045001312a80a00013d6280fb00155cacfdc30d40235ca1500a000001500a030c014550c35008e7584d060000004d06005130004500118c2d1c630d4023f2c10dfa0000010dfa002e800114004322b5c58c3500912b83cf50000003cf50000005d4630d4024a820da5c000000da5c00000001140036eea0280003d08a06c400493eb7520c350096b882ca78000002ca78000006e9830d40269b007c460000007c46000000011400249ebb5c0c35009c1f8115c000000115c0000006e2c30d40273d002112000000211200000138c23c89f8e004b880000004b880000046a9186a013f42000020000000000000000008b0001865013900030d501ef00061a502a5000c355041100186a50a760030d450be00061a850c9400c3505)⟩


def wave2LLRRRLRRLRRPage2 : Page :=
  ⟨⟨0x11e2d,0x187b,0x6e8,0x2c82,0x4bac,0x5d52,0x2a12⟩,Move.read,
  (Bits.readTree 6 0x30f1186a000000186a0000000dcdc0d02030d400000030d4000000000ee0249f0bb7e0c5a417c3c30d400000030d4009c401585f50c3c5c04b0ac000004aba40000c352e30d401f12a30d400000030d401ee0e0011200927cbbf0186a011fec0b5a6000000b5a6028660964c61a804868821a240000021a24005d4296f186a01280506f2d0000006f2d000000008a001e845014000249f5b61061a804c138159640000015964000003632186a01369503bbc0000003bbc000000008a00124f5e96861a80500980848c000000848c000003ba4186a014be9017390000000c16000000008a00061a50140000c35502ac00186a504cd0030d4506310061a8506e500c3505)⟩

def wave2LLRRRLRRLRRList : ℕ → Page :=
  Bits.lookupD (wave2LLRRRLRRLRRPage2)
    [wave2LLRRRLRRLRRPage0,
     wave2LLRRRLRRLRRPage1]

def wave2LLRRRLRRLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00883a800010479302)

theorem wave2LLRRRLRRLRR : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LLRRRLRRLRRList wave2LLRRRLRRLRRTree _ (by decide +kernel)

theorem wave2LLRRRLRRLR : Covers ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 2 0x2968 ?_ ?_
  · rw [show Tree.lower ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLRL
  · rw [show Tree.upper ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLRR

theorem wave2LLRRRLRRL : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRLR


def wave2LLRRRLRRRPage0 : Page :=
  ⟨⟨0x11d10,0xbb0,0,0x29d0,0x31a2,0x6348,0x2521⟩,Move.read,
  (Bits.readTree 6 0x307b030d40307b0000001a52000000a47630d400000030d4000000001100249f0bb4e0000015bd430d400000030d4009c40193e186a00ca1f18312000001831204e200ba30bd740820f89f8c0000009f8c04b768004480249f2ee5061a80487882b678000002b6780b2802419186a01259e0874e000000874e014a60a88c61a804a1581a030000001a0300000000228007a114050000927d6811186a013cb5044f900000044f9000000d28c61a804fc8c07eac0000007eac00000360d186a014adf019580000000cc5000000008a00061a50140000c35501f600186a504170030d4505810061a85063500c3505)⟩

def wave2LLRRRLRRRList : ℕ → Page := fun _ => wave2LLRRRLRRRPage0

def wave2LLRRRLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRRRLRRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x4baf,0x5ad2)] :=
  cover wave2LLRRRLRRRList wave2LLRRRLRRRTree _ (by decide +kernel)

theorem wave2LLRRRLRR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRRR

theorem wave2LLRRRLR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 1 0x44ac7 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 1 0x44ac7 = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 1 0x44ac7 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLRR

theorem wave2LLRRRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 2 0x27d8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] 2 0x27d8 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] 2 0x27d8 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRLR


def wave2LLRRRRPage0 : Page :=
  ⟨⟨0x13519,0x3f1,0,0x2bc9,0x2f16,0x649b,0x22ae⟩,Move.read,
  (Bits.readTree 6 0xb45461a800000061a80000003a70f290055f8186a000000186a000000000860124f85d23000000a1c9186a000000186a0016250e660000010c3d1388a000001388a095730c898c3500928705cef8000005cef8191287b4461a804bb741ec38000001ec38001940022400927d6103186a01488e04b200000004b20000000d8385a974537340879000000087900000037c7186a01587c01a720000000cd6000000008a00061a50140000c35501f600186a503600030d4504140061a8504c800c3505)⟩

def wave2LLRRRRList : ℕ → Page := fun _ => wave2LLRRRRPage0

def wave2LLRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LLRRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x5ad2,0x7918)] :=
  cover wave2LLRRRRList wave2LLRRRRTree _ (by decide +kernel)

theorem wave2LLRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] := by
  refine Covers.join 3 0x5ad2 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] 3 0x5ad2 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] 3 0x5ad2 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x5ad2,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRRR

theorem wave2LLRR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] := by
  refine Covers.join 1 0x3edf5 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] 1 0x3edf5 = ![(0x594,0x87e),(0x33450,0x3edf5),(0x24b8,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] 1 0x3edf5 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRRR

theorem wave2LLR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0x3c8c,0x7918)] := by
  refine Covers.join 2 0x24b8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0x3c8c,0x7918)] 2 0x24b8 = ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x24b8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0x3c8c,0x7918)] 2 0x24b8 = ![(0x594,0x87e),(0x33450,0x4a79a),(0x24b8,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLRR

theorem wave2LL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x7918)] := by
  refine Covers.join 3 0x3c8c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LLR


def wave2LRLLPage0 : Page :=
  ⟨⟨0xc42f,0x3b6c,0xaa64,0,0xe18,0x807d,0xa22⟩,Move.read,
  (Bits.readTree 6 0x1280d0000011daf000000ea9200bcf16cb50000016cb504e20000780124f859447841138995780000099578271005455033bd845aa80000045aa8337c036c61a80421fc1c02c000001c02c0189c24461a80491240fbc8000000fbc8000002a30d40260a005b140000005b1400000186a01381f00f5b00000009f0000000007900061a50126000c35501d600186a502860030d45032b0061a8503d000c3505)⟩


def wave2LRLLPage1 : Page :=
  ⟨⟨0xd097,0x3b5c,0x8752,0,0x37aa,0x90fa,0xc07⟩,Move.read,
  (Bits.readTree 6 0x1166700000112bd000000832800edc88a980000008a39000000003c80927c2c1f6c259a84a8a0000004a8a013880292de1c6881c872000001c87209c4017a2eaf4204ee0fc4a000000fc4a11ef8186a0119a50497d000000497d000000f430d4024e6406016000000601600000186a012eed010d80000000a7c000000007900061a50128000c35501cd00186a5027d0030d4503220061a8503c700c3505)⟩

def wave2LRLLList : ℕ → Page :=
  Bits.lookupD (wave2LRLLPage1)
    [wave2LRLLPage0]

def wave2LRLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000105613f2)

theorem wave2LRLL : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x24b8),(0,0x3c8c)] :=
  cover wave2LRLLList wave2LRLLTree _ (by decide +kernel)


def wave2LRLRLLPage0 : Page :=
  ⟨⟨0x5cb,0x129b4,0x37df8,0x554,0xd7c,0xaa45,0x1334⟩,Move.read,
  (Bits.readTree 4 0x5890800000c350000000c3500000007aed843b58c277000000c271003670003c00927c2c5eb40000061a800000061a804309025185720ded60f8bb0387a0f8af028bb0c830d0c1de3010c840000010c84031b8113185d30e6eb01fdd0000701fdd000000008500186a501340030d4501e20061a85028700c3505)⟩

def wave2LRLRLLList : ℕ → Page := fun _ => wave2LRLRLLPage0

def wave2LRLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRLRLL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0,0x1e46)] :=
  cover wave2LRLRLLList wave2LRLRLLTree _ (by decide +kernel)


def wave2LRLRLRLPage0 : Page :=
  ⟨⟨0x3e10,0xe984,0x2f86f,0,0x978,0x98d2,0xc74⟩,Move.read,
  (Bits.readTree 5 0x14ed40000061a800000061a80000002f9640000061a800000061a8013ec4001e00493e16eba20570227cd230d4027cd215c7217dc709ebc0c787000000c7870458e0e30c38206640dcca000000dcca001f212630d40240860972a000000972a00000186931332b00ea70000000ea70000000079000c355012900186a501d40030d4502790061a85031e00c3505)⟩


def wave2LRLRLRLPage1 : Page :=
  ⟨⟨0x4773,0xe586,0x33e6a,953,0xd17,0x9b2e,0x10b6⟩,Move.read,
  (Bits.readTree 7 0x249081bb7c61a800000061a8000000221580000030d400000030d4009c40000f20249f0b5f3f00d27186a000000186a009c400bb2c85eff08cd30000008cd306654842c6151c41fb833ca40000033ca41b61434430d402207810e900000010e90058ec1fd186a0112c905cd70000005cd70000000085001e845013600249f589c61a8046e44127240000012724000002b1186a012054033530000003353000000008600124f5e7c61a80499dc07b080000007b08000003630c35009536007ac80000007ac80000077b186a013337003e500000003aa000000008700030d5013a00061a501ec000c355035000186a505630030d4506080061a8506ad00c3505)⟩


def wave2LRLRLRLPage2 : Page :=
  ⟨⟨0x470b,0xedd7,0x29a08,0x40c,0x1332,0x9a76,0x12ea⟩,Move.read,
  (Bits.readTree 6 0x4692831dd8c350000000c350000000442a40000061a800000061a8013880001e40493e16b9e6033462f8dc30d402f8dc128e0175950b56b117a400000117a40bbe209e8c2be07cd2838f500000038f50000006d861a8045cac0f5f4000000f5f40000023630d3e261760594e000020594e0000018186a013ced00ae800000008a9000000008100061a50132000c35501e300186a502940030d4503390061a8503de00c3505)⟩


def wave2LRLRLRLPage3 : Page :=
  ⟨⟨0x2cd7,0x113d3,0x37e8f,150,0x22a7,0xa3f7,0xdf6⟩,Move.read,
  (Bits.readTree 5 0xb6be00000186a000000186a0000000d86200000186a000000186a00d6dc000780124f85a437000000ad100c3500ad100b63c85f3181e324428e40cb78428e42efe421061a203ec3c1d144000001d144000bc25430d3c23b9e09f6c0000009f6c0205a1101869c1393d00ef10000000ef10000000085000c355013600186a501e60030d45028b0061a85033000c3505)⟩


def wave2LRLRLRLPage4 : Page :=
  ⟨⟨0x709d,0xc689,0x2b7bc,8,0x25b7,0x9cdb,0xcc8⟩,Move.read,
  (Bits.readTree 6 0x2a45803fc061a800000061a800000020a680000030d400000030d4009c6c000f20249f0b6341043fc15d190000015d1904e200baa7061fd091aa80000091aa84e4284d06129c41b441e1ec000001e1ec0660420f186a011ecc040e500000040e5000000a5461a804b1e00b3d0000240b3d00000038d186a0138c800a8800000008c6000000008600061a50138000c35501ea00186a5029b0030d4503400061a8503e500c3505)⟩


def wave2LRLRLRLPage5 : Page :=
  ⟨⟨0x6d86,0xadde,0x258b2,0x876,0x1a62,0x9681,0x160a⟩,Move.read,
  (Bits.readTree 8 0xc11304552186a000000186a00000009745020918bc37800000bc37827118003c80927c2d2fac3312051b300000051b3013ba830c2eab41f1981c098000001c0980a86e13e4616a43fe94339d800000339d8210982898c35008b790311f800000311f8016f8004380124fae6d186a01275504e020001704e02000500d1230d4025e240693e000000693e000000010e00249eb26230d402637603e7a0000003e7a000001ce30d0e25efe01c360000601c36000001ce30d0e25efe01c360000601c36000001dbd186a013f6700002000000000000000000890001865013900030d501e900061a5029d000c355040300186a505690030d45061a0061a8506bf00c3505)⟩


def wave2LRLRLRLPage6 : Page :=
  ⟨⟨0x6f88,0xa394,0x22000,0xbf9,0x240f,0x913b,0x1bd9⟩,Move.read,
  (Bits.readTree 7 0x334e00ec3060d6c0000060d6c000002442c08d9827f3600000278c40000c000f20249f0b41ae0d2bd151bf00000151bf04e200cd0b779875aa077cd00000077cd0402e84a1182a90f6320cf18000000cf1808bd80a30d4020d000d9d2000140d9d200052000fe00493eb52461a80453fc0eb50000000eb50000003b08c35008f6f80f238000000f2380000073030d3c252640238a000020238a000001125186a012853004ee00000003c9000000008900030d5013b00061a501ee000c35502a100186a503ff0030d4504b00061a85055500c3505)⟩


def wave2LRLRLRLPage7 : Page :=
  ⟨⟨0x3d43,0xf45e,0x2a063,0x574,0x1eca,0xa491,0x15ae⟩,Move.read,
  (Bits.readTree 6 0x44af83c748c350000000c3500000004690c0000061a800000061a8013880001e40493e16b1b2065282edec000002edec09c6c171740bea01277e000001277e0d1600e80c24787d5083880800000388080837062c61a64483fc13254000001325400b8c24d8c34f896a5015780000001578000000433186a013ef100a7c000000084d000000008700061a5013a000c35501eb00186a5029c0030d4503410061a8503e600c3505)⟩

def wave2LRLRLRLList : ℕ → Page :=
  Bits.lookupD (wave2LRLRLRLPage7)
    [wave2LRLRLRLPage0,
     wave2LRLRLRLPage1,
     wave2LRLRLRLPage2,
     wave2LRLRLRLPage3,
     wave2LRLRLRLPage4,
     wave2LRLRLRLPage5,
     wave2LRLRLRLPage6]

def wave2LRLRLRLTree : Tree 4 :=
  (Bits.readTree 5 0x3860a0000e0a65aa500001c009920c01b4001c24700006002d694820000a000e1220001002d694006405046c2)

theorem wave2LRLRLRL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x27d8),(0x1e46,0x3c8c)] :=
  cover wave2LRLRLRLList wave2LRLRLRLTree _ (by decide +kernel)


def wave2LRLRLRRLPage0 : Page :=
  ⟨⟨0x1536,0x118c7,0x3ab19,0xf54,0x832,0x95d6,0x1f80⟩,Move.read,
  (Bits.readTree 6 0x5b0d800000c350000000c350000000508100000061a800000061a80000ec001e40493e16c2d00745e2dd00000002dd0009c401760d0f0fb1098b000001098b0e0d50950615ac40e341b738000001b7380177c3de186a0133bc045010000004501000000a3430d4025ed804650000000462800000101186771551d00b320000000b32000000008500061a50138000c35501ea00186a5029c0030d4503410061a8503e600c3505)⟩


def wave2LRLRLRRLPage1 : Page :=
  ⟨⟨0x47b6,0xd7e9,0x30ef9,0xf7c,0x5f0,0x9e7b,0x1e1a⟩,Move.read,
  (Bits.readTree 9 0x4dbd03e6d8c350000000c3500000004f938051c061a800000061a8013880001e40493e16a8d41f1302b61c000002b61c09c401e5175420e8ca11aa90001711a98046500964301a21dac81a402000001a402083b40010e00927cb99461a804220c40e1c0000040e1c2e00c33e8c35008ad585bde8000005bde83d6d8004380155caeff186a011ece07c230000307c2301b4d0ef430d40240dc0dadc000000dadc037060010e004322b0d030d402413c0c86e000000c86e0293e11fa30d40240ac0bfee000000bfee022b4127230d40240880b704000000b70401a1800110003874a02780039fab27e30d40242840a6e6000000a6e600106001100036eea0548003d08a081400493eb3fa30d40249b80943000000094300000014d430d4025780082f800000082f80000000110002ab8b9d030d4024dc6061aa00000061aa000000011000249eb273186791273e024260000002426000000c520c350095b680bef0000000bef0000000044800493ae554618e04d594037a000000037a00000032a630c9826e9200df80000000df800000138918681138a7001d100000001b000000000890001865013e00030d501f300061a5035d000c355057900186a50b150030d450c790061a850d1e00c3505)⟩


def wave2LRLRLRRLPage2 : Page :=
  ⟨⟨0x4233,0xd30d,0x30114,0x18d3,630,0x9560,0x289b⟩,Move.read,
  (Bits.readTree 9 0x9f0f08f3c186a000000186a00000009e1d012128c329800000c329827100003c80927c2d2e2afcc14cc42c01e000002c01e0abe012c45da54380944b2f4000004b2c41568026c4609f435e5c42a400000042a40156042618614703f820482f400000482f42aa1c0022000f425404f00124f969ec61a8044d743272400000327241c09c2c8861a8047384284e800000284e81cb8c0022000aae574c461a8047fd41ed84000001ed840a31439e461a8047c3018db80000018db80303400220008645792061a804aad0155fc00000155fc0000000220007a11407c000927d60a630d402682c085da00000085da000001471186a0139de02f7f0000002f7f000000008900124f5ef20c35009e0980d7c0000000d7c000000449630d402831601a960000001a960000011248c3500a27e003570000000357000000449430d4028d16006b200000006b2000001c64186a014964000dc00000000d000000000890000c35013f000186501f500030d502ab00061a50360000c35504ca00186a5084e0030d450a690061a850b1b00c3505)⟩


def wave2LRLRLRRLPage3 : Page :=
  ⟨⟨0x327f,0xe606,0x2848f,0xbf0,0x6b4,0x9b50,0x1d3e⟩,Move.read,
  (Bits.readTree 7 0x247c02bda061a800000061a8000000254d006df030d400000030d4009c40000f20249f0b51da0b7b2170d600000170d604e2009485c0182ead8589c000000589c01b58039e17f770d8d60d3fd000000d3fd054750008600493e5a4830d401fefc1595a000001595a08afe1b1c61a804166c165b800000165b8000000021c00927d61a061a8047f480dbd4000000dbd4000002f2c61a784d2d008acc0000008acc0000033230d3c27e5801b720000001b72000001236186a01449700406000000034e000000008900030d5013a00061a501ee000c35502a200186a504080030d45056c0061a85061100c3505)⟩

def wave2LRLRLRRLList : ℕ → Page :=
  Bits.lookupD (wave2LRLRLRRLPage3)
    [wave2LRLRLRRLPage0,
     wave2LRLRLRRLPage1,
     wave2LRLRLRRLPage2]

def wave2LRLRLRRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a0052d06006e000e1220001002d694)

theorem wave2LRLRLRRL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x1e46,0x3c8c)] :=
  cover wave2LRLRLRRLList wave2LRLRLRRLTree _ (by decide +kernel)


def wave2LRLRLRRRPage0 : Page :=
  ⟨⟨0x364c,0xe7b9,0x2e027,0xc8e,0x1d79,0xa578,0x1dc1⟩,Move.read,
  (Bits.readTree 6 0x121bc111b630d400000030d4001edc1359e042f11595100000157c200f6c000790124f85aa3f060b60b130800000b1308271006785dc7c3a1583738800000373881a3642478c27987cb686108800000610883a8484101869b10bf006dea0000006dea000000008700249f58061869911070037ee00000037ee000000b92186a012daa027820000002782000000fa3186a01364a006b200000006b2000000008800061a5013c000c35501f000186a503560030d4504070061a8504ac00c3505)⟩


def wave2LRLRLRRRPage1 : Page :=
  ⟨⟨0x4c65,0xbd17,0x2917a,0xc4a,0xf5f,0xacef,0x1ed6⟩,Move.read,
  (Bits.readTree 8 0x12da60034e15540000001523d022bc0a77f065fc8a700800000a700828f184a17236109080e395000000e395080210f8060fb83f13433cd00000033cd02a1542e8c33c88648036a180000036a180217842a186a0116580598800000059880000000087001e845013600249f5fa861a804816c12c840000012c84000082298c350090c08204e000000204e0000000043800aae2cf3186a012231036390000003639000000c0230d40244280582e000000582e000000010e001e84a027400249eba0861a8049c6c099e000000099e000000290c61a80486d805e740000005e74000000022000249d7d6461a80487dc036a400000036a4000002de830c742513e00d4c0000000d4c0000012371862a12e4a001e500000001a100000000890001865013e00030d501f200061a50359000c355062400186a508380030d4508e70061a85098c00c3505)⟩


def wave2LRLRLRRRPage2 : Page :=
  ⟨⟨0x34f0,0xded9,0x2f45a,0xd93,0x1297,0xad30,0x1f72⟩,Move.read,
  (Bits.readTree 6 0x4b51849018c350000000c3500187d07ad502d148aa3c800000aa1100cda0003c00927c2d561838f1055d2c0000055d2c13880227178000f8a80d23c000000d23c064f20b9630a1620b4e0cfc8000000cfc802684140e30d4023a0e06cb40000006cb40000017ec30d3026da4049d000000049d0000001273186a0143160075100000006b7000000008900061a5013d000c35501f100186a502a40030d4503560061a8503fb00c3505)⟩


def wave2LRLRLRRRPage3 : Page :=
  ⟨⟨0x1169,0x10fe0,0x3ec05,0xf11,0x87f,0xaca4,0x1f00⟩,Move.read,
  (Bits.readTree 6 0x66f5000000c350000000c350000000524240000061a800000061a8014384001e40493e16be782719c2dc8c000002dc8c09c401a58bc438727686fe88000006fe804d6684798c23287dac03369000000336901218048146197444c640d090000000d0900000027a630d2028860045b400000045ae00000150d186a0147a8007c3000000067d000000008900061a5013e000c35501f300186a502a70030d4503590061a8503fe00c3505)⟩


def wave2LRLRLRRRPage4 : Page :=
  ⟨⟨0x1116,0x1162a,0x37d3c,0xf70,0x11c6,0xa6ef,0x21b2⟩,Move.read,
  (Bits.readTree 5 0x6001000000c350000000c3500000004f79c0000061a800000061a8013880001e40493e16bad21262c2dbda000002dbda09c401f317ac40ea100c55a000000c55904e760ad4308c6211f60d5a2000000d5a2036de188a30d4024c8808a900000008a90000001229186a0142cb0124d0000000e160000000089000c355013d00186a501f00030d4502a10061a85034600c3505)⟩


def wave2LRLRLRRRPage5 : Page :=
  ⟨⟨0x5d31,0xd1f0,0x2cd6c,0x1f41,0x4084,0x865e,0x2fab⟩,Move.read,
  (Bits.readTree 6 0x9fe701ffa186a000000186a004e200a44e800000c350000000c350027100003c80927c2fdc2ab261808a2c6ba000002c6ba09c4018905da8c3b5543c138000003c1381bea834a8617643cc903373800000337381e5bc360c61a80422841be9c000001be9c09c000022000927d733c61a804899c105740000010574000002a4030d40255000415800000041580000014fd186a013cab00a2d0000000878000000008900061a5013e000c35501f200186a5035a0030d45040d0061a8504bf00c3505)⟩


def wave2LRLRLRRRPage6 : Page :=
  ⟨⟨0x1b50,0x112df,0x2fea0,0xe61,0x1f74,0xa241,0x217d⟩,Move.read,
  (Bits.readTree 6 0x167440000030d400000030d40000001411b00000186a000000186a004e20000790124f85ad2b03eb00b456800000b456827100678bb4987a92070f700000070f703cc384481854c0f47e0c9b4000000c9b40756c08dc30d3421ccc0e9c8000180e9c8006e40010e00493eb06c30d0e21b28072b200000072b200000147630cf42761804dec0000404dec0000014b9186a014aac0083b00000006f3000000008900061a5013d000c35501f100186a503570030d4504070061a8504ac00c3505)⟩

def wave2LRLRLRRRList : ℕ → Page :=
  Bits.lookupD (wave2LRLRLRRRPage6)
    [wave2LRLRLRRRPage0,
     wave2LRLRLRRRPage1,
     wave2LRLRLRRRPage2,
     wave2LRLRLRRRPage3,
     wave2LRLRLRRRPage4,
     wave2LRLRLRRRPage5]

def wave2LRLRLRRRTree : Tree 4 :=
  (Bits.readTree 6 0x60a1030000600064e180001800d3e9001ac14cb54a0000a0052d06019e000e1220001002d694)

theorem wave2LRLRLRRR : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x1e46,0x3c8c)] :=
  cover wave2LRLRLRRRList wave2LRLRLRRRTree _ (by decide +kernel)

theorem wave2LRLRLRR : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 1 0x5046c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 1 0x5046c = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x1e46,0x3c8c)] 1 0x5046c = ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRLRRR

theorem wave2LRLRLR : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x1e46,0x3c8c)] := by
  refine Covers.join 2 0x27d8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x1e46,0x3c8c)] 2 0x27d8 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x27d8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x1e46,0x3c8c)] 2 0x27d8 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRLRR

theorem wave2LRLRL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 3 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0,0x1e46)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRLR


def wave2LRLRRPage0 : Page :=
  ⟨⟨0x44b5,0x1034f,0x2c7ad,0x957,0x52a8,0x9b85,0x18f5⟩,Move.read,
  (Bits.readTree 4 0x102ea0263c30d400000030d4009c401491a00000186a000000186a004e7e000790124f85ac6803bc98b91f000000b91f0271006e45eb2c26df4340d400000340d413fdc27e30d401dbd0111e200046111e203db2186a01289d0205f000000205f000000007900186a5012a0030d4501db0061a85028000c3505)⟩


def wave2LRLRRPage1 : Page :=
  ⟨⟨0xb166,0x4bb8,0xb21b,0x8d4,0x3bb6,0x8b22,0x1857⟩,Move.read,
  (Bits.readTree 7 0x8eaa0000008aa300000066500136a891060000008e8f000098003c00927c2e184250c2d9544965000000496501388030c1561e0dc810f081000000f0810655608f62fda21fde60e8de000000e8de0f3be17b0c35008ed101eb48000001eb480000079861a8049c480812000000081200000034230d4025396020ea00000020ea00000186a012cdd0071d00000004be000000007900030d5012a00061a501db000c355028d00186a503400030d4503f20061a8504a300c3505)⟩


def wave2LRLRRPage2 : Page :=
  ⟨⟨0x588c,0xe0e8,0x29d7d,0x1764,0x5b69,0x8dd5,0x28dc⟩,Move.read,
  (Bits.readTree 6 0x9542012c4186a000000186a004e200a353000000c350000000c350027100003c80927c2e162aa76134542bb2e000002bb2e09c401e90ba9086e7487a4f8000007a4f83389046f182791038307df00000007df005a5b0ae430d4023346085a000000085a000000134230d402466805062000000506200000186a0134060085f000000085f000000007900061a5012d000c35501e000186a502930030d4503450061a8503f700c3505)⟩


def wave2LRLRRPage3 : Page :=
  ⟨⟨0x5c86,0xcd17,0x2b06c,0x1129,0x431c,0x9dcf,0x232c⟩,Move.read,
  (Bits.readTree 6 0x28eb80928861a800000061a8013880275680160830d400000030d4009c68000f20249f0b1429e6e19b022b1e2000002b1e209c401f5172dd0ec230f258000000f2580759b0a486015442ef41f89c000001f89c2656028d8c35008b2381f778000001f778000005ae30d4024eae056e600006056e600010186a01313200ae600000008dd000000007900061a5012b000c35501de00186a502900030d4503410061a8503f100c3505)⟩


def wave2LRLRRPage4 : Page :=
  ⟨⟨0x4e80,0xac41,0x23f5a,0xb1a,0x1d06,0xa21c,0x1f76⟩,Move.read,
  (Bits.readTree 7 0x11b180000014913000001423c0195c0a0ef05d870ab7d800000ab7d8271004c85c8243bd143463c000003463c1d9f820d0c28c87ca8836f900000036f9000408567185200fd81071a300000071a30812f0008700249f597461a5c46d7811a340000011a3402abc3090c35008c0c0166680000016668000000043800927afcd186a011c8a01ac40000001ac40000008c30d262486c0188000000018800000011e2186a0127990041a000000034e000000008900030d5013800061a501eb000c355035000186a504b60030d4505670061a85060c00c3505)⟩


def wave2LRLRRPage5 : Page :=
  ⟨⟨0x3ee6,0xdf39,0x251b4,0x710,0x281f,0x9b6b,0x1996⟩,Move.read,
  (Bits.readTree 6 0x4b31800000c350000000c3500271004349c00e8055ad8000005546400318001e40493e16a68a0f6522d94a000002d94a09c40171010f3000df5b000000df5b0a0a90f7c612f43b988315fc00000315fc215842810c33a87c4d839e300000039e302ee30004380124facd8186a011a5403962000000396200007084a186a01254001d4d0000001d4d000000f9e186a012e0500a2c00000007af000000008800061a5013c000c35501ef00186a503540030d4503f90061a85049e00c3505)⟩


def wave2LRLRRPage6 : Page :=
  ⟨⟨0x93ae,0x7f71,0x13d0d,0x1509,0x84f0,0x9303,0x2a8e⟩,Move.read,
  (Bits.readTree 6 0x1c9d2000002c9f6000002c9f609c4010b560357116baf0000016baf0633a000790124f85c1448bb03214c54a340000054a341388038856c1c42750380280000038028138803478bdb407fa703d798000003d79833f5061a8042d240fb64000000fb640000030d40231cc0479a000000479a00000186a0123be00bc000000008d8000000007900061a5011e000c35501c300186a502760030d4503260061a8503d800c3505)⟩

def wave2LRLRRList : ℕ → Page :=
  Bits.lookupD (wave2LRLRRPage6)
    [wave2LRLRRPage0,
     wave2LRLRRPage1,
     wave2LRLRRPage2,
     wave2LRLRRPage3,
     wave2LRLRRPage4,
     wave2LRLRRPage5]

def wave2LRLRRTree : Tree 4 :=
  (Bits.readTree 6 0x60a1030000600296830039000709180001800b5a50027816f844a0000a004fb060001001e464)

theorem wave2LRLRR : Covers ![(0x594,0x87e),(0x5613f,0x61ae4),(0x24b8,0x2af8),(0,0x3c8c)] :=
  cover wave2LRLRRList wave2LRLRRTree _ (by decide +kernel)

theorem wave2LRLR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 1 0x5613f ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0,0x3c8c)] 1 0x5613f = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0,0x3c8c)] 1 0x5613f = ![(0x594,0x87e),(0x5613f,0x61ae4),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLRR

theorem wave2LRL : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x3c8c)] := by
  refine Covers.join 2 0x24b8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x3c8c)] 2 0x24b8 = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x24b8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x3c8c)] 2 0x24b8 = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRLR


def wave2LRRLPage0 : Page :=
  ⟨⟨0x1397b,0xe27,1,1,0x60d4,0x7e1c,0xa5f⟩,Move.read,
  (Bits.readTree 7 0x1da7186a000000186a0000000a6000000acfe30d400000030d4000000001060249f0b262050378b7bc000000b7bc0271006f6e87593888b600000088b601e510690b990086f684d960000004d960101785e8c3500918982a120000002a1200919862186a012b140296a000000296a000000830d4025d06029d800000029d800000186a0131f900e4200000007a7000000007900030d5012400061a501d3000c355028300186a503330030d4503d70061a85047900c3505)⟩

def wave2LRRLList : ℕ → Page := fun _ => wave2LRRLPage0

def wave2LRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRL : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x24b8),(0x3c8c,0x7918)] :=
  cover wave2LRRLList wave2LRRLTree _ (by decide +kernel)


def wave2LRRRLLLLLLLPage0 : Page :=
  ⟨⟨0xc7a2,0x46cb,0xedca,768,0x12e6,0x8b51,0xdc7⟩,Move.read,
  (Bits.readTree 7 0x2eecc0fa3c591c000000591c000000375f81da6c57fdc0000057fdc00000001e00493e1701195a0bed113c490000013c4904e200fc158dc0fb97106be00000106be07cc408a030d40211c41a8fc000001a8fc0d2ce131c61a80462f4210b800000210b8060142b60c35008e74831d380000031d38000000043800f422809d00124fae63186a01212e04eef0000004eef000000848186a012314036940000003694000000008800124f5bfc186a012575020060000002006000000cd11844b12cc9010620000001062000000cec185c012f2500888000000050d000000008800030d5013c00061a501f0000c355035700186a505700030d4506200061a8506ce00c3505)⟩


def wave2LRRRLLLLLLLPage1 : Page :=
  ⟨⟨0x8b70,0x7c7d,0x1bdde,2,0x623,0xa412,0xc27⟩,Move.read,
  (Bits.readTree 10 0x1eb1401cc629390000002860c0745c150a108a8f1367e000001367e04e200b2c807241896eb80000096eb87973859430c0c20f7e1837e000001837e0db761928c35008e2f82fbb0000002fbb000ae8004300124faff630d402569008d160000008d1600000147061a804bb380cbf8000000cbf8000000021c00493d7c58c3500985b00f1d8000000f1d80000072061a7c4cd54038ac00000038ac00000276861a804ce0801e740000001e74000002b1c61a804d0040121c000000121c00000266830d4027292010f600000000ba0000000112000248b3ba186a0137b800002000000000000000000890000c3501f2000186502a600030d5035700061a5040a000c355056f00186a506d30030d4507780061a85081d00c3505)⟩


def wave2LRRRLLLLLLLPage2 : Page :=
  ⟨⟨0x11fb1,0x168d,0xe6d,389,0x4e05,0x8b1f,0xb3c⟩,Move.read,
  (Bits.readTree 7 0x43302e748000002e7480000011a00000061c717e3b0000017e3b00000000850124f85ca020100bb6a169e600000169e604e200adc41eac3dc745229400000522941b5883780c3500896b847f080000047f081b5c05d38c350095b20242d000000242d0000007600c3500983d8114e800000114e80000043a18683132be010610000101061000000fe4186a0137a900ca40000000670000000008800030d5013b00061a501ef000c35502a300186a503560030d4504080061a8504b800c3505)⟩

def wave2LRRRLLLLLLLList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLLLLLLPage2)
    [wave2LRRRLLLLLLLPage0,
     wave2LRRRLLLLLLLPage1]

def wave2LRRRLLLLLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00883a8000104d6032)

theorem wave2LRRRLLLLLLL : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x24b8,0x2648),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLLLLLLList wave2LRRRLLLLLLLTree _ (by decide +kernel)


def wave2LRRRLLLLLLRPage0 : Page :=
  ⟨⟨0x3d74,0xeab5,0x3859a,0x56a,715,0xa109,0x12f2⟩,Move.read,
  (Bits.readTree 8 0x6feb800000c350000000c3500007584c758038405868000000584c400000001e40493e16c5d4083622e12a000002e12a09c40171550b1ab161d000000161d0168ba0fd8c28b8835e85556000000555601ece856630d40226e00ebca000000ebca002281748c35008af483187000000318700000065230d4023d6a0b15a000000b15a000000010c0036eea0270003d08a03d400493eb7d0c3500947802b178000002b1780000074230d4024e4608bba0000008bba000000010c002ab8b0ec61a8049e480ead0000000ead00000028c0c350093ec017f980000017f980000000438007a12809d000927ae90186a0126490246d000000246d0000008a118684126d2018e100000018e100000000880009275c7d18671128f200e770000000e77000000f141862c130f9007350000000735000000bcd18657133190027400000001e400000000880001865013c00030d501f000061a50357000c355062100186a508e80030d45098d0061a850a3200c3505)⟩


def wave2LRRRLLLLLLRPage1 : Page :=
  ⟨⟨0x38e3,0xf9a0,0x34f07,0x423,764,0xa271,0x117a⟩,Move.read,
  (Bits.readTree 7 0x19d620000030d400000030d40015f41106000000186a000000186a004f1a000790124f85afe6000000bd700c3500bd700697805d064351bc4ac70000004ac703ba882e8185ea106060c66f000000c66f063e10e3061a80453e81eb48000001eb48002602408c35008c0f02e308000002e308000000043800f422809c80124fada5186a011923045ca00000045ca000000ebc30d4023adc063d800000063d8000000010e00249eb58630d28243c203ad40000003ad40000018e186151330f00ae20000000ae2000000c07186a0131db005790000000400000000008800030d5013900061a501ed000c355035300186a5056a0030d45060f0061a8506b400c3505)⟩


def wave2LRRRLLLLLLRPage2 : Page :=
  ⟨⟨0x12616,0x17b5,0x1a77,0x11e1,0x4611,0x7a26,0x1661⟩,Move.read,
  (Bits.readTree 7 0x14970c350000000c3500000006b4a0d52430d400000030d4000000000ec0249f0b3c41206030c5c602b400000602b4138803ac08ccd0801589662000000966203c7a87218c350088ef08927800000892787211870a8c34e894078567b800000567b825f304c4461a8048e581ba1c000001ba1c0000000224007a11404f400927d6b4a30d40252ac0ac80000000ac80000001c0c186a012afa03c630000003c63000000008900124f5f358c350096a7810d200000010d20000007b506176c4bb7003e900000003e90000002ae2186a01375f000020000000000000000008a00030d5013f00061a501f4000c355035e00186a5057b0030d45062e0061a8506e100c3505)⟩


def wave2LRRRLLLLLLRPage3 : Page :=
  ⟨⟨0x50ab,0xc3b8,0x2df5d,0xa96,914,0x9afe,0x1944⟩,Move.read,
  (Bits.readTree 7 0x2ae141d58061a800000061a8000000260ca000002b272000002ac840247a000f20249f0b4e370ad5c168ef00000168ef04e200ba171ef0f9370f526000000f5260b0c40edc614ec41d542ea0c000002ea0c181c02248c35008b38042e480000042e481e46053b186a0116380584400000058440000000087001e845013a00249f5bcc30d40239d808b120000008b12000001f2861a80477a40bfb0000000bfb0000000021c00493d6b3461a0c4896407164000000716400000281a30cb024c5201b500000001b500000011f818627132c20052000000003b0000000008900030d5013e00061a501f2000c355035800186a505700030d4506200061a8506c500c3505)⟩


def wave2LRRRLLLLLLRPage4 : Page :=
  ⟨⟨0x5168,0xd696,0x2c132,0xa75,0x10c2,0x9c98,0x1955⟩,Move.read,
  (Bits.readTree 7 0x271c0188fc61a800000061a8000000272c4029a230d400000030d4009e68000f20249f0b516d0b2411624b000001624b04e200ff173d80f2ca0f9e7000000f9e708a0d084a30abc202841af1e000001af1e10ec414d4618a042890185800000018580000000021c00927d72a8c35008dca0252400000025240000004338c35008e308196d000000196d0000000044000927ae66186a01304e0287d000000287d000000830d222579601b440000001b440000013a31869712cc7005f80000000409000000008900030d5013400061a501e7000c355034e00186a504b40030d4505640061a85060900c3505)⟩


def wave2LRRRLLLLLLRPage5 : Page :=
  ⟨⟨0x125e4,0x129b,113,0x1659,0x4c42,0x7b58,0x1a03⟩,Move.read,
  (Bits.readTree 6 0x38e4600c800000600c8000003e08000002c1d0c350000000c350027108004380927c2ed6000000bce0186a000000186a004e2009a0118dd0fd2a1181f000001181f06a0109280c3500859b893c200000093c209d3f87a18c342093ec852ab80000052ab822db85b6c61a8048fc41cf94000001cf9406d4400224007a11404f400927d75ee30d4024f640a96c000000a96c000001e52186a01305a03c6c0000003c6c000000008900124f58c3861a804cf400864800000086480000023db186a013e08015fa0000000bb7000000008a00061a50140000c35502aa00186a504c80030d45057c0061a85062f00c3505)⟩

def wave2LRRRLLLLLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLLLLLRPage5)
    [wave2LRRRLLLLLLRPage0,
     wave2LRRRLLLLLLRPage1,
     wave2LRRRLLLLLLRPage2,
     wave2LRRRLLLLLLRPage3,
     wave2LRRRLLLLLLRPage4]

def wave2LRRRLLLLLLRTree : Tree 4 :=
  (Bits.readTree 3 0xa1030000600064e1003900441d4820000100064e1003200441d4006404d6032)

theorem wave2LRRRLLLLLLR : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x2648,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLLLLLRList wave2LRRRLLLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLLLLL : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] := by
  refine Covers.join 2 0x2648 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 2 0x2648 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x24b8,0x2648),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 2 0x2648 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x2648,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLLLLR


def wave2LRRRLLLLLRPage0 : Page :=
  ⟨⟨0xb9f2,0x5cdd,0xf85f,879,0x14ea,0x8c8c,0x1040⟩,Move.read,
  (Bits.readTree 7 0x1716207d722e778000002e778000001c5160e5082d8d8000002d8d803e9c000f00249f0b1e160be4914588000001458804e200f415ff60f4aa10552000001055207808081630d4020e141c3b2000001c3b20f9c411f861a8044c6c1a138000001a138000000021c00927d6bb8c350090318281a000000281a000000705186a01224b037640000003764000000008700124f59f9186a0124f201fa20000001fa2000000898186a012aa300f850000000f85000000f21186a012ccf008c1000000050a000000008800030d5013c00061a501f0000c355035600186a504bc0030d45056c0061a85061100c3505)⟩


def wave2LRRRLLLLLRPage1 : Page :=
  ⟨⟨0xc17b,0x3a48,0x811e,0x48a,0x1048,0x8aac,0x11dc⟩,Move.read,
  (Bits.readTree 6 0x18ed0127e05303400000530340000022d202054c52de40000052de400000001e00493e16986fe0863b20963d800000963d8271006e852f043befc3fa74000003fa7420d782398c2ea88518837b380000037b380eae85fa186a012240038e500000038e5000000ae3186a01272701b960000001b96000000f37186a01336f012c80000000a18000000008800061a5013c000c35501ef00186a502a20030d4503530061a85040200c3505)⟩


def wave2LRRRLLLLLRPage2 : Page :=
  ⟨⟨0x117e2,0x3265,0x4b70,0x696,0x59a4,0x81a9,0x117b⟩,Move.read,
  (Bits.readTree 7 0x49c681a208c350000000c350000000630882f530c350000000c350000000003c00927c2e2c2c1683098c61a800000061a80138803331389b0fb6213a540000013a5407c8b0892186a010aaf115b500000115b50af12099a186a0118ca0839e000000839e0115a0008800249f5cac186a01230305d8d0000005d8d0000008138c3500930a020ef00000020ef0000000044800927ad7c061a804a4980908c000000908c0000021b830d1625a2a026ee00000026ee000001756186a01311500d80000000070c000000008900030d5013e00061a501f3000c355035c00186a504c40030d4505760061a85062700c3505)⟩

def wave2LRRRLLLLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLLLLRPage2)
    [wave2LRRRLLLLLRPage0,
     wave2LRRRLLLLLRPage1]

def wave2LRRRLLLLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000104d603200320026483)

theorem wave2LRRRLLLLLR : Covers ![(0x709,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLLLLRList wave2LRRRLLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLLLL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLLLR


def wave2LRRRLLLLRPage0 : Page :=
  ⟨⟨0x12df2,0xf26,5,0x1d73,0x4da5,0x78c3,0x1def⟩,Move.read,
  (Bits.readTree 8 0x12c60c350000000c3500000004c38328982a068c350000000c350000000004400927c2c540000005b990c350000000c35002710052386ce4881d509eeb0000009eeb04cb98494061a8045d7843d100000043d103763c2b3230d402471e12f980000012f9804a941a20186a0124150799d000000799d0182a00089001e845013e00249f5e680c350095c902c588000002c588000007e0c61a804d610102400000010240000000022400493d69dd186a013848022d700000022d7000000ccb1867d13d1a012760000001276000000a988614c04f19801fe40000001fe4000003661186a0140bd000020000000000000000008a0001865014000030d501f400061a502aa000c355041400186a506330030d4506e70061a85079b00c3505)⟩

def wave2LRRRLLLLRList : ℕ → Page := fun _ => wave2LRRRLLLLRPage0

def wave2LRRRLLLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLLLR : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x4baf,0x5ad2)] :=
  cover wave2LRRRLLLLRList wave2LRRRLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLLL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLLR


def wave2LRRRLLLRLLLPage0 : Page :=
  ⟨⟨0x5047,0xe330,0x35983,196,0x1634,0xa7f0,0xdd8⟩,Move.read,
  (Bits.readTree 6 0x24f0c0e83861a800000061a80138803fdd40000061a800000061a8013880001e00493e16cb88000002f47430d402f474177001755b0a03f130e000000130e00fb3b0a31827b10cbc0e4ab000000e4ab0ab5d0ba1864910f6f071cb00000071cb000210008400249f5b8061a5c45a640f360000000f360000002800c3500911200f9b0000000f9b0000006b5186a01372700bb40000000899000000008700061a5013a000c35501ec00186a5034c0030d4503f10061a85049600c3505)⟩


def wave2LRRRLLLRLLLPage1 : Page :=
  ⟨⟨0x5855,0xe949,0x2ff63,0,0x2222,0xa780,0xde6⟩,Move.read,
  (Bits.readTree 6 0xc0cd00000186a000000186a002368082a6000000c350000000c350027100003c80927c2da9980edf4564e85bd28564e830d402e914139a6268a600000268a6206e2159184931020d078530000007853015860b4c61a804607c100a800000100a80000021d8c3500974d816d880000016d88000005f4186a013ab700e1b000000099b000000008700061a5013a000c35501ec00186a5029d0030d4503420061a8503e700c3505)⟩


def wave2LRRRLLLRLLLPage2 : Page :=
  ⟨⟨0x126d0,0x1636,0,0x471,0x5ec0,0x89be,0xe19⟩,Move.read,
  (Bits.readTree 6 0x64805e758000005e7580000025600000051b1186a000000186a004e20000860124f85b2000000601d0bc368a4a10bc368271004881bdc0216022217800000221780a8c01ff061a804337024d500000024d50147cc2e6061a804a6fc128ec00000128ec00000249e30d4025c7e0464e000000464e000001302186a013a66016fb0000000c43000000008900061a5013e000c35501f200186a502a50030d4503570061a85040800c3505)⟩


def wave2LRRRLLLRLLLPage3 : Page :=
  ⟨⟨0x5780,0xe529,0x354db,800,0x2818,0xa916,0x1116⟩,Move.read,
  (Bits.readTree 6 0x124fa0588030d400000030d4009c401345500000186a000000186a004e20000790124f85b132027ee0aee0800000aee08271005d1c0305104c734000004c7342ee002f06093041e3c1e8a4000001e8a41a72c2a7186a01132503f640000003f6400000096c61a804ac400b918000000b9180000027a186a01343b00d160000000963000000008600061a50138000c35501ea00186a5029a0030d45033f0061a8503e400c3505)⟩


def wave2LRRRLLLRLLLPage4 : Page :=
  ⟨⟨0x5fac,0xee86,0x30143,651,0x3a3e,0xa852,0x112a⟩,Move.read,
  (Bits.readTree 6 0x5df6000000c350000000c350000000542200000061a800000061a8006fe4001e40493e16be120ab482d592000002d59209c7c171120c200131ca00000131ca0d2f008d0c1050854a040a000000040a002c3c05e061a684795014a480000014a480000026e0c3500956f0186800000018680000004c9186a013a5d00f6f0000000a4c000000008700061a5013a000c35501eb00186a5029c0030d4503410061a8503e600c3505)⟩


def wave2LRRRLLLRLLLPage5 : Page :=
  ⟨⟨0x1214b,0x17a0,0,0x672,0x5fae,0x897f,0x1061⟩,Move.read,
  (Bits.readTree 6 0x330e2e7d8000002e7d8000001cca40751227a26000002771e00000000f00249f0b9e000000c2c5175b600000175b604e200c9442c4c3ad5449fb80000049f80157c020345f908424fc24208000002420819f4c2bec61a80493c012270000001227000000287830d402513c0444e000000444e0000014b0186a0133fe0149a0000000b37000000008900061a5013e000c35501f200186a502a60030d4503580061a85040900c3505)⟩

def wave2LRRRLLLRLLLList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLLRLLLPage5)
    [wave2LRRRLLLRLLLPage0,
     wave2LRRRLLLRLLLPage1,
     wave2LRRRLLLRLLLPage2,
     wave2LRRRLLLRLLLPage3,
     wave2LRRRLLLRLLLPage4]

def wave2LRRRLLLRLLLTree : Tree 4 :=
  (Bits.readTree 3 0xa1030000600064e1003900441d4820000100064e1003200441d400640532d52)

theorem wave2LRRRLLLRLLL : Covers ![(0x594,0x709),(0x5046c,0x5613f),(0x24b8,0x2648),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLLRLLLList wave2LRRRLLLRLLLTree _ (by decide +kernel)


def wave2LRRRLLLRLLRPage0 : Page :=
  ⟨⟨0x4e24,0xcb0e,0x2f3c7,0x9d7,0x103d,0xa174,0x193d⟩,Move.read,
  (Bits.readTree 7 0x52a9039190c350000000c35000000051f7c070c856e580000056364001d0001e40493e16a3d2145362d9a2000002d9a209c401842eac81e9e21d35c000001d35c0eef61bc0c20087f2406b738000006b7385409842e1865310e05060370000006037000000008700249f59d230d4023a6e08964000000896400000178061a8048a600c538000000c538000000021c00493d60b861a804988c0752800000075280000029186a012fb000e390000000e39000000b64186a0132de0059e0000000403000000008800030d5013600061a501ea000c355035000186a504b50030d4505650061a85060a00c3505)⟩


def wave2LRRRLLLRLLRPage1 : Page :=
  ⟨⟨0x5294,0xc874,0x28604,0xb48,0x14dd,0x9d5f,0x1b8a⟩,Move.read,
  (Bits.readTree 7 0x53bc030bc0c350000000c350000000515a8032c8549ec0000053b4000018001e40493e169a80180522be66000002be6609c4013b173780f1730eae8000000eae807a4d085a309b02025a19bca0000019bca0f4da14a861a8042dec191180000019118000000021c00927d7040c35008d6681d170000001d170000004f00c3500929d00ec98000000ec980000065630d3e2616e01fe60000001fe60000014c6186a013257005f800000003f5000000008900030d5013b00061a501ef000c35502a200186a504080030d4504b90061a85055e00c3505)⟩


def wave2LRRRLLLRLLRPage2 : Page :=
  ⟨⟨0x118ff,0x19d3,3,0x1614,0x6711,0x7c5e,0x1d11⟩,Move.read,
  (Bits.readTree 8 0x316317ae90000017ae9000000ac8000000c94a30d400000030d40000000010e0249f0b6b0099f4317f45fdac000005fdac1388035107ce9082330912f000000912f0441107490c350085e50760e800000760e83c2686900c3500909f04234800000423481c9e8004400124fac84061a8049d0016284000001628400000280e30d4025ae607df40000007df4000000011200249eb780186a0133ed023b400000023b4000000c11858a137eb00cee0000000cee00000092ec61a804db4401e600000001e600000031c2186a013c3b000020000000000000000008a0001865014000030d501f000061a502a5000c355040f00186a505770030d45062a0061a8506dd00c3505)⟩


def wave2LRRRLLLRLLRPage3 : Page :=
  ⟨⟨0x115f7,0x1dcd,0x757,0xe3f,0x6a88,0x8315,0x17c7⟩,Move.read,
  (Bits.readTree 8 0x5a38070e02d98c000002d98c0000010e40178b05e7cc000005e7cc13880001dc0493e166e844728594d0b25f800000b25f82710078f123fc0e0ad13bd10002c13bcd08f700c53186a010416106cf00000106cf096e70d1d186a01122c09b930000009b930a3070008800249f5e59186a01227d05d630000005d63025c0083f0c350093f281f750000001f750000000044800927ad80861a804addc08dfc0000008dfc000003b6c61a804b9a8043b800000043b8000003a3830d4025b7a00f800000000f80000001c20186a01331b00002000000000100000000890001865013e00030d501f200061a502a7000c355041000186a505780030d45062b0061a8506de00c3505)⟩

def wave2LRRRLLLRLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLLRLLRPage3)
    [wave2LRRRLLLRLLRPage0,
     wave2LRRRLLLRLLRPage1,
     wave2LRRRLLLRLLRPage2]

def wave2LRRRLLLRLLRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000100064e1003200441d400640532d52)

theorem wave2LRRRLLLRLLR : Covers ![(0x594,0x709),(0x5046c,0x5613f),(0x2648,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLLRLLRList wave2LRRRLLLRLLRTree _ (by decide +kernel)

theorem wave2LRRRLLLRLL : Covers ![(0x594,0x709),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] := by
  refine Covers.join 2 0x2648 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 2 0x2648 = ![(0x594,0x709),(0x5046c,0x5613f),(0x24b8,0x2648),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLRLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 2 0x2648 = ![(0x594,0x709),(0x5046c,0x5613f),(0x2648,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLRLLR


def wave2LRRRLLLRLRPage0 : Page :=
  ⟨⟨0xa3ce,0x6450,0xff23,0x95d,0x1ed8,0x8dee,0x188d⟩,Move.read,
  (Bits.readTree 7 0x30ed00ea0c5a1f0000005a1f0000003d0601ed18539b400000539a000000001e00493e16542425617db826a540000026a5409c401d615d9a0f6580fe28000000fe2807bc70c350083fa03f7f0000003f7f000000578186a0112b6066cd00000066cd000000008700249f5b3430d402411007bbe0000007bbe0000010f630d40250ae03f340000003f340000010b630d4025aa601b660000001b5c0000014ec186a01311d007980000000480000000008900030d5013d00061a501f1000c35502a400186a503fc0030d4504ad0061a85055e00c3505)⟩


def wave2LRRRLLLRLRPage1 : Page :=
  ⟨⟨0x7fdc,0x8c9f,0x17b04,0xa3d,0x25d9,0x9647,0x1be0⟩,Move.read,
  (Bits.readTree 7 0x1bad0066de304420000030442000001c8a011b422fadc000002fadc04c9e000f00249f0bc897720647b89d838000009d838271006b85a0b839e343e018000003e0181feb83cb1809a0fe850e915000000e915094700c350086b5031be80000031be800000003c80124facc61a8048b6c11e7c0000011e7c000002d8186a0123b5034450000003445000000008600124f59bc61a804a40c07e800000007e800000028830d40255a8018a200000018a200000186a01315e0074b00000004bd000000007900030d5012a00061a501dc000c355033b00186a504920030d4505430061a8505f100c3505)⟩


def wave2LRRRLLLRLRPage2 : Page :=
  ⟨⟨0x11ab7,0x2f5c,0x2b12,0x677,0x731e,0x8564,0x12d4⟩,Move.read,
  (Bits.readTree 8 0x6420036d81866f000001866f0000009ced05fd1186a000000186a000000000780124f85b843378c2ab685bbb0000005bbb013880334128db0f44d13e320000013e3208bb0083a186a010aa309669000000966903a870a33186a01274404dd40000004dd400000094a0c35009604812b580000012b58000004ac461a644bd8404c480000004c48000002f8430d4025d58010d800000010d8000001869f12df000002000000000000000000790001865012e00030d501e300061a50298000c355034c00186a504000030d4504b20061a85056400c3505)⟩

def wave2LRRRLLLRLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLLRLRPage2)
    [wave2LRRRLLLRLRPage0,
     wave2LRRRLLLRLRPage1]

def wave2LRRRLLLRLRTree : Tree 4 :=
  (Bits.readTree 2 0x82000010532d5200320026483)

theorem wave2LRRRLLLRLR : Covers ![(0x709,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLLRLRList wave2LRRRLLLRLRTree _ (by decide +kernel)

theorem wave2LRRRLLLRL : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLRLR


def wave2LRRRLLLRRPage0 : Page :=
  ⟨⟨0x12ff7,0x14c8,0,0x1f88,0x68e2,0x7810,0x20a7⟩,Move.read,
  (Bits.readTree 6 0xbad01c210c350000000c35000000045de029a48c350000000c350027100003c00927c2ccb021e885bca0c350000000c35002710057d874d98802489f490000009f4904f9305cc461a8041598495b800000495b83a874293030d40245c6118320000011832063fc0011200493ebbae186a012a2904cef0000004cef000000b30061a804c57c091e800000091e8000002df2186a013df1017e40000000c84000000008a00061a50140000c35501f500186a5035f0030d4504130061a8504c700c3505)⟩

def wave2LRRRLLLRRList : ℕ → Page := fun _ => wave2LRRRLLLRRPage0

def wave2LRRRLLLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLLRR : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x4baf,0x5ad2)] :=
  cover wave2LRRRLLLRRList wave2LRRRLLLRRTree _ (by decide +kernel)

theorem wave2LRRRLLLR : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLRR

theorem wave2LRRRLLL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 1 0x5046c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 1 0x5046c = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] 1 0x5046c = ![(0x594,0x87e),(0x5046c,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLLR


def wave2LRRRLLRLLLLLLLLPage0 : Page :=
  ⟨⟨0x3812,0xf09e,0x3a0e7,0x589,0,0x9fed,0x1348⟩,Move.read,
  (Bits.readTree 10 0x351980000061a800000061a80078a023b800000030d400000030d4009c40000f20249f0b5f42010f4186a000000186a009c400b93f05dd90a43b000000a43b0ab2605c630d401fe5c1e220000001e22010b641758c350086608501900000050190174e0004300155cae0c30d40232960fb1a000000fb1a012ce1918c35008f1f03899000000389900008067c30d4023f1a0d712000000d712000000010c004014a0270004322bae0c3500906a8330500000033050000006de30d40246f40c36c000000c36c000001c18c350091f182f7b0000002f7b0000000043000e1d2809c000e7eaf2830d402495e0b92a000000b92a000001d48c3500929c82ce70000002ce70000000043000d59af8030d4024b220ae2c000000ae2c000001e80c3500936602a868000002a8680000078a30d4024ff20aa2c000000aa2c000000010c003196a027000325aa03d40033e0a069c0036eea0ac8003d08a0ef400493ebf50c350093990293900000029390000007f630d4024e400a262000000a262000000010c003010b04061a8049b5413d980000013d98000000021c005e9961a8c3500935a026688000002668800000452186a01275404a670000004a67000000008700161f5013a0016e358f030d4024f1a08f660000008f6600000127c61a8049f4c114c800000114c8000000021c0052616608c350094458217f800000217f8000004f8186a01284c04052000000405200000000870013125013a0013d5502a000155c5a4630d40251da07b3a0000007b3a00000167861a804a3680e1b8000000e1b8000000021c00432171f8c3500940e8198880000019888000006ff186a01279902de50000002de50000000087000dbb5013a000f42502a000124f5fc430d4024f3205222000000522200000124c30d4024cec047560000004756000000011000155cb51230c9424938030ea00000030ea000000011000124ebe1030c4e24f3801c5c0000001c5c000001861f12d4e007be00000007be000000c1f18614131320026500000001e100000000880001865012d00030d501e100061a503fc000c3550d1100186a5161b0030d4516c00061a85176500c3505)⟩


def wave2LRRRLLRLLLLLLLLPage1 : Page :=
  ⟨⟨0x3290,0x104fb,0x3dbf4,0x770,0xaab,0xa251,0x1475⟩,Move.read,
  (Bits.readTree 6 0x65af000000c350000000c35000000051a240000061a800000061a8000000001e40493e16c48e0cfd42e9e8000002e9e809c401ce2f56a203461a93a000001a93a0a44211b861734405f82d080000002d080136b82d58c32688761830c480000030c4800000004380124fac098c35008dd201d970000001d9700000060a1869e1365d0299a000010299a000000e28186a0144ec009e600000007e2000000008800061a5013b000c35501ef00186a503550030d4504050061a8504aa00c3505)⟩


def wave2LRRRLLRLLLLLLLLPage2 : Page :=
  ⟨⟨0x12c30,0x2965,0x5a85,0x1a84,0x5215,0x752f,0x1b73⟩,Move.read,
  (Bits.readTree 8 0xd46b03264186a000000186a00000008af5026f90c350000000c350027100003c80927c2c7387a21858f40c350000000c350027100501461a802d03c5cf84000005cf84138803e7c5c6ac3fa7c52ee80000052ee825284002200124f9682230d4022324223c600000223c61f6301886186a011dc50cd2e000000cd2e08bce0d710c35008f320575c800000575c825a706f7861a8047b78278a800000278a80fa9800224008029404f800864579dc30d4023eca11d540000011d54064301daf186a0120db07f6a0000007f6a0230600089001cfd5f4e8c350090fe8356780000035678008580044800dbba80f9800f422820900124fafb8061a804a160167b800000167b80000027d9186a0129d303e380000003e38000000008a00124f59df461a804adf408c8c0000008c8c00000288e186a0134e3017f40000000caf000000008a00061a50140000c35502ab00186a5079e0030d4509070061a8509bb00c3505)⟩

def wave2LRRRLLRLLLLLLLLList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRLLLLLLLLPage2)
    [wave2LRRRLLRLLLLLLLLPage0,
     wave2LRRRLLRLLLLLLLLPage1]

def wave2LRRRLLRLLLLLLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0080a88000104bece2)

theorem wave2LRRRLLRLLLLLLLL : Covers ![(0x594,0x64e),(0x4a79a,0x4d603),(0x27d8,0x28a0),(0x3c8c,0x441d)] :=
  cover wave2LRRRLLRLLLLLLLLList wave2LRRRLLRLLLLLLLLTree _ (by decide +kernel)


def wave2LRRRLLRLLLLLLLRPage0 : Page :=
  ⟨⟨0xf43c,0x4e91,0xebb2,0x19e7,0x475f,0x72a0,0x1dce⟩,Move.read,
  (Bits.readTree 8 0x83cd013f80c350000000c35000000048560160f861a800000061a8000000001e40493e174508caf062ae0c350000000c3500271005c915a4b0f5f714eaf0000014e9b03e800f2617de80f65114aaf0000014aaf08c7c0008800493e58db8c35008904862100000006210000040483461a804747c3a01c000003a01c2de900022400aae56c4e30d402391414f8e0000014f8e06026189a186a011c0a09a8c0000009a8c025fd0cab8c35008eb3845860000004586003c1800448010052809f0010c8ae3ec61a80483d41e86c000001e86c00008358030d40246ea0db8e000000db8e00000001120036eea027c003d08a06ba00493ebc60186a01269f059a300000059a30000008cc461a804aae40fc64000000fc64000000022800493d65d7186a012d350238f000000238f00000097e0616084c598045ec00000045ec0000026da186a0134ed00b830000000649000000008a00030d5014000061a501f6000c355036100186a508540030d4509bb0061a850a6e00c3505)⟩

def wave2LRRRLLRLLLLLLLRList : ℕ → Page := fun _ => wave2LRRRLLRLLLLLLLRPage0

def wave2LRRRLLRLLLLLLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLRLLLLLLLR : Covers ![(0x594,0x64e),(0x4a79a,0x4d603),(0x28a0,0x2968),(0x3c8c,0x441d)] :=
  cover wave2LRRRLLRLLLLLLLRList wave2LRRRLLRLLLLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRLLLLLLL : Covers ![(0x594,0x64e),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] := by
  refine Covers.join 2 0x28a0 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x64e),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] 2 0x28a0 = ![(0x594,0x64e),(0x4a79a,0x4d603),(0x27d8,0x28a0),(0x3c8c,0x441d)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLLLLL
  · rw [show Tree.upper ![(0x594,0x64e),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] 2 0x28a0 = ![(0x594,0x64e),(0x4a79a,0x4d603),(0x28a0,0x2968),(0x3c8c,0x441d)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLLLLR


def wave2LRRRLLRLLLLLLRPage0 : Page :=
  ⟨⟨0x10728,0x5b69,0xefb4,0x19ee,0x5e1b,0x74c2,0x1b92⟩,Move.read,
  (Bits.readTree 8 0x2abc6016f630d400000030d40000001635e026f8186a000000186a0000000b066824248c350000000c350000000003c807a122808f00927c2c9c89f43851570c350000000c3500271005d48b01106f5d8b462800000b46282af8047245f98c3d10c57954000005795423e64002240124f96b2a30d40226fa1ea8e000001ea8e11dd21ad5186a011dec09a350000009a35019f40fc68c3500905a83d3c0000003d3c0000000044800f422809f00124fac9ac30d4024d1e0be3a000000be3a0000014528c350095d5821b500000021b50000000045000927acfe230d4025e1a04c900000004c9000000185918670134fe014f000000014f0000000a1a861a804c924023ec00000023ec0000037a4186a0137cf000020000000000000000008a0001865014000030d501f500061a502ab000c355041700186a506360030d45079f0061a85085300c3505)⟩

def wave2LRRRLLRLLLLLLRList : ℕ → Page := fun _ => wave2LRRRLLRLLLLLLRPage0

def wave2LRRRLLRLLLLLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLRLLLLLLR : Covers ![(0x64e,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] :=
  cover wave2LRRRLLRLLLLLLRList wave2LRRRLLRLLLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRLLLLLL : Covers ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] := by
  refine Covers.join 0 0x64e ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] 0 0x64e = ![(0x594,0x64e),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] 0 0x64e = ![(0x64e,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLLLR


def wave2LRRRLLRLLLLLRPage0 : Page :=
  ⟨⟨0x11ba2,0x11e7,18,0x2075,0x40a9,0x6883,0x20dc⟩,Move.read,
  (Bits.readTree 8 0xb22fd70000002fd700000015ca000000ac7c30d400000030d4000000001100249f0b392000001803c30adc0000030adc09c401b15c410ec6912c580000012ae4000170a0a0b52507be98a928000000a92805c830004480249f2d90c61a80464043c7f4000003c7f435e743bae30d4023a9814bfa0000014bfa07cde1fe4186a011eaa0890b000000890b028d70008900219158a5061a8047ebc1c250000001c250042d424fb186a012276060760000006076000000008a001b7750140001e84502aa00249f593f461a804a870146240000014624000002b19186a0131e1039210000003921000000008a00124f5b0d061a804d40c07f680000007f68000002ca4186a01367f00ec30000000ec3000000b42061a804dbc001b780000001b780000038a9186a013b35000020000000000000000008a0001865014000030d501f600061a502ac000c355041800186a507a30030d4509050061a8509b900c3505)⟩

def wave2LRRRLLRLLLLLRList : ℕ → Page := fun _ => wave2LRRRLLRLLLLLRPage0

def wave2LRRRLLRLLLLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLRLLLLLR : Covers ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x441d,0x4baf)] :=
  cover wave2LRRRLLRLLLLLRList wave2LRRRLLRLLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRLLLLL : Covers ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x4baf)] := by
  refine Covers.join 3 0x441d ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x4baf)] 3 0x441d = ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x441d)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x4baf)] 3 0x441d = ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x441d,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLLR


def wave2LRRRLLRLLLLRPage0 : Page :=
  ⟨⟨0x4f72,0xc0fc,0x2d315,0xbec,0x42b,0x99ba,0x1b6d⟩,Move.read,
  (Bits.readTree 8 0x15be60fd8830d400000030d400000013b5d00878153ba0000015031002c7000790124f85a6aa861580b01c000000b01c0271005e85d8283dbf837df40000037de01c19825a0c2ae0821705d648000005d64836768526186a0116d207a870000007a87022330c6830d4022d980ad54000000ad54000000010e003d08a027400493eba9061a80483c4142400000014240000003990c350091ec8206200000020620000000043800aae2c2a8c3500922e01b4c8000001b4c8000007c4186a012b3902ff70000002ff70000000087000f425013b00124f5cdf186a0122f5021cd00000021cd0000008b30c34b8911b80b910000000b910000000044800493ad624618304ab440362c000000362c0000030c7e25b4601314000000131400000130a185f21336e0028900000001d200000000890001865012e00030d501e300061a5034c000c355061900186a508320030d4508e30061a85098800c3505)⟩


def wave2LRRRLLRLLLLRPage1 : Page :=
  ⟨⟨0x109f3,0x4895,0xc998,0x21f8,0x5c9d,0x7575,0x2249⟩,Move.read,
  (Bits.readTree 8 0x495bc0824861a800000061a8000000280260812e30d400000030d4009c40000f20249f0b6a4255e615d1c30d400000030d4009c401ce62b99e1ef96289c800000289c8183f41aad186a0109371562c000001562c197080f758c35008d1286e9f0000006e9f06662077e061a8047fa42ce6c000002ce6c1256c231c186a011c3209ae40000009ae4023d30008a00200a5013f0021915927461a80472a823ca40000023ca406c20267d186a011ca10820d000000820d00cc00008a001cfd59ac461a8047ebc1c750000001c7500000000228006ddd407d8007a114105800927d674d186a01260f05cd00000005cd0000000b85461a804b640106800000010680000000022800493d6ef3186a0130070250a000000250a000000bce061a804c6380474800000047480000020ae186a0136fc008b50000000518000000008a00030d5014000061a501f6000c355036200186a508590030d45090d0061a8509c100c3505)⟩


def wave2LRRRLLRLLLLRPage2 : Page :=
  ⟨⟨0xea51,0x7449,0x1430c,0x1e98,0x5fa5,0x782d,0x214c⟩,Move.read,
  (Bits.readTree 7 0x518fc0000061a800000061a80000002bf0805ba030d400000030d4000000000f20249f0b3a828ca8147a630d400000030d4009c5819242ce281b34c2ccb8004662cc8e0abe012fe1807c0ecb41440e000001440e081510008900493e5bae8c35008397891d400000091d4088540640461a8047a082733c000002733c095143c6c30d4023e100f2a0000000f2a00000000112003d08a027c00493eb0ae0c350093ee030450000003045000000530630d402582a086ec00000086ec000000011400249eb62c8c350097b68135880000013588000005a2861a284da54053e800000053e8000002d0f186a01384200b250000000655000000008a00030d5013f00061a501f5000c355036100186a505800030d4506e90061a85079d00c3505)⟩


def wave2LRRRLLRLLLLRPage3 : Page :=
  ⟨⟨0x1173f,0x1b6e,0x1b8e,0x23c9,0x4d56,0x6d7e,0x24bf⟩,Move.read,
  (Bits.readTree 7 0x71fc306ea00000306ea00000160b0192ec61a800000061a8013898001dc0493e166a014ac4331b8618c800000618c8138803cd84b6243da344c26c000004c26c2bedc37d030d4020ae629004000002900434b2c1c04186a0120000a7f4000000a7ec043560813061a80488601c1b8000001c1b803fe800228007a11404fc00927d62d7186a012a6c055ce00000055ce000000ab0461a804b9d40ee20000000ee20000000022800493d7017186a0130c3020dc00000020dc00000098460e284da0803f140000003f14000003175186a0137e800d9a00000006c2000000008a00030d5013c00061a501f2000c355035e00186a5057e0030d4506320061a8506e600c3505)⟩

def wave2LRRRLLRLLLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRLLLLRPage3)
    [wave2LRRRLLRLLLLRPage0,
     wave2LRRRLLRLLLLRPage1,
     wave2LRRRLLRLLLLRPage2]

def wave2LRRRLLRLLLLRTree : Tree 4 :=
  (Bits.readTree 3 0x3082000010028a03003200064e1006400441d4)

theorem wave2LRRRLLRLLLLR : Covers ![(0x594,0x709),(0x4d603,0x5046c),(0x27d8,0x2968),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRLLLLRList wave2LRRRLLRLLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRLLLL : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2968),(0x3c8c,0x4baf)] := by
  refine Covers.join 1 0x4d603 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2968),(0x3c8c,0x4baf)] 1 0x4d603 = ![(0x594,0x709),(0x4a79a,0x4d603),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2968),(0x3c8c,0x4baf)] 1 0x4d603 = ![(0x594,0x709),(0x4d603,0x5046c),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLLR


def wave2LRRRLLRLLLRLPage0 : Page :=
  ⟨⟨0xfc4e,0x4c12,0xdb36,0x27dc,0x5525,0x68cc,0x27f5⟩,Move.read,
  (Bits.readTree 8 0x496e407f9461a800000061a8000000277c609a7030d400000030d4000000000f20249f0b7c425b6e1657830d400000030d4009c401d702bcda1c60a2d2100001e2d1900abe0149c17db20f9831541e000001541e0a8fd0008900493e5bb70c35008a900930600000093060739a06c8861a8045da83acb8000003acb821cd039a030d402330c18614000001861407a4c00112004f58a027c005572bfc6186a0118cb0b140000000b14002aab0835861a804666028fec0000028fec069f800228008c61622d186a0119d0092a200000092a2000000887c61a804758c23c980000023c980000000228008029405000086457fd030d40248c41075000000107500000010428c350094a883aec8000003aec8000000045000dbba809f800f422820b00124fac4e030d40258bc0cc7c000000cc7c0000012840c350097b182ca90000002ca90000000045000aae2cf6830d40265a6085540000008554000000011400249eba0a8c35009a24812460000001246000000688c30d4026cee023a200000023a200000169f186a013db200cec0000000736000000008900030d5013f00061a501f5000c355041700186a50a780030d450be10061a850c9500c3505)⟩


def wave2LRRRLLRLLLRLPage1 : Page :=
  ⟨⟨0x11493,0x2f3b,0x57fa,0x2c71,0x4fb2,0x6238,0x28c3⟩,Move.read,
  (Bits.readTree 8 0x18f5606a1e30d400000030d400000010e6c0510c186a000000186a004e21000790124f85eb50fd590b64b186a000000186a004e200f628c35005d398bc4c000000bc4c02710070f45f43c3d3ec5dd04000005dd043e310002240124f960ba186a0116ee10efc0000010efc0aa7c099a461a8045778446c400000446c4405dc28a2186a0118f00d572000000d5720835d0008a0027ac50140002ab95ae1461a8046cd0300e400000300e4128c02d07186a011b8e0a7f2000000a7f202d990008a0023185b87861a804750c26e200000026e2008d702fcd186a011def08ccf0000008ccf0180d0008a00200a501400021915c64061a8047af41fabc000001fabc0335433b6186a011f50072c700000072c70029e0008a001cfd5cfb461a8048c701a2d4000001a2d40000000228006ddd407d8007a114133800927d737f186a012c15056ee00000056ee000000e83061a804d9e40f4c8000000f4c8000000022800493d7968186a0139f9022760000002276000000e78061a804ec88040680000004068000003b30186a01407d00d3000000006ba000000008a00030d5014000061a501f6000c355036200186a50a7e0030d450be80061a850c9c00c3505)⟩


def wave2LRRRLLRLLLRLPage2 : Page :=
  ⟨⟨0x11794,0x139e,500,0x2ba7,0x46f5,0x62ff,0x2a35⟩,Move.read,
  (Bits.readTree 6 0x3cf45fde8000005fde80000024280000036b78c350000000c350000000004380927c2e13803d8866870c350000000c350027100745461a802fc80589c400000589c41389033282f5fc1f0d829cfc0000029cfc17e540011200927cba73186a011cbc0d5a8000000d5a8098070883061a804871021acc0000021acc040bc2644186a01263e06b610000006b61000000008a001e845014000249f5abb061a804b21c14d980000014d98000003259186a0132f203a1a0000003a1a000000008a00124f5dde061a804e4b408120000000812000000388c186a0143ef016310000000bb5000000008a00061a50140000c35502ac00186a504cd0030d4506370061a8506eb00c3505)⟩

def wave2LRRRLLRLLLRLList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRLLLRLPage2)
    [wave2LRRRLLRLLLRLPage0,
     wave2LRRRLLRLLLRLPage1]

def wave2LRRRLLRLLLRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000100064e1003200441d4)

theorem wave2LRRRLLRLLLRL : Covers ![(0x594,0x709),(0x4a79a,0x4d603),(0x2968,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRLLLRLList wave2LRRRLLRLLLRLTree _ (by decide +kernel)


def wave2LRRRLLRLLLRRPage0 : Page :=
  ⟨⟨0x1045b,0x5206,0xf05c,0x2b45,0x5e57,0x6f9f,0x2846⟩,Move.read,
  (Bits.readTree 8 0x9ff280bf48c350000000c3500000005502c0f85061a800000061a800a0d0001e40493e17cf8502e8296b861a800000061a801388026982c7201cd6c2db68000002db640abe019221794e0fa1a1546b000001546b0c0e80008900493e588e461a8041dac548ec00000548ec7016827c5186a0118c50de56000000de560ec260ac8061a8046a442d044000002d0441b9bc2cb5186a011ba00a690000000a6900590e0008a00200a501400021915b6a861a804753420630000002063001b5030bc186a012049071370000007137000000008a001b7750140001e845036200249f5c77061a8049b1c178c000000178c00000038a6186a012e85042390000004239000000008a00124f5e01461a804c378095ec00000095ec00000231461a084dd40050e400000050e400000393a186a0137ad00c6900000006ce000000008a00030d5013e00061a501f4000c355036000186a507a40030d45090e0061a8509c200c3505)⟩


def wave2LRRRLLRLLLRRPage1 : Page :=
  ⟨⟨0xfb91,0x5350,0xcda4,0x292f,0x5a46,0x6d39,0x28c5⟩,Move.read,
  (Bits.readTree 7 0x24b1a03a0030d400000030d400000013f9003e08186a000000186a004e20000790124f85d7312e070b046186a000000186a004e2008de0b015872610b504000000b50402af8063445fafc3d24453c680000053c6829ea0002240124f96033186a01067714a440000014a441b35e08b5c61a80474cc2641c000002641c0b3a429df186a011db10743a000000743a000000008a001e845014000249f5b4f861a8049ef016e8c0000016e8c000003628186a012e0603fdb0000003fdb000000008a00124f5dabc61a804c3f808fa00000008fa0000002258617244e21404c780000004c780000037e4186a01381600b70000000063a000000008a00030d5013e00061a501f4000c355036000186a505820030d4506ec0061a8507a000c3505)⟩


def wave2LRRRLLRLLLRRPage2 : Page :=
  ⟨⟨0x1186a,0x1acf,0x181b,0x3215,0x51c1,0x654f,0x2e40⟩,Move.read,
  (Bits.readTree 6 0x10264616e800000616e8000003e6e831288c350000000c350027100003b80927c2fe503fbd861568c350000000c350027100567c4ecf43f07c46e100000046e1028010264a186a010bfa12fc30000012fc31989e0a54c61a804846028f540000028f5416254301f186a01234a06d220000006d22000000008a001e845014000249f5dad061a804a544151e000000151e0000003ed7186a01318803b210000003b21000000008a00124f5f91861a804d724084a800000084a8000003f5e186a014036016900000000c11000000008a00061a50140000c35502ac00186a504ce0030d4505830061a85063700c3505)⟩

def wave2LRRRLLRLLLRRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRLLLRRPage2)
    [wave2LRRRLLRLLLRRPage0,
     wave2LRRRLLRLLLRRPage1]

def wave2LRRRLLRLLLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000100064e1003200441d4)

theorem wave2LRRRLLRLLLRR : Covers ![(0x594,0x709),(0x4d603,0x5046c),(0x2968,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRLLLRRList wave2LRRRLLRLLLRRTree _ (by decide +kernel)

theorem wave2LRRRLLRLLLR : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x2968,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 1 0x4d603 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x5046c),(0x2968,0x2af8),(0x3c8c,0x4baf)] 1 0x4d603 = ![(0x594,0x709),(0x4a79a,0x4d603),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLRL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x5046c),(0x2968,0x2af8),(0x3c8c,0x4baf)] 1 0x4d603 = ![(0x594,0x709),(0x4d603,0x5046c),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLRR

theorem wave2LRRRLLRLLL : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 2 0x2968 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLLR


def wave2LRRRLLRLLRPage0 : Page :=
  ⟨⟨0x1197a,0x3067,0x47bb,0x1971,0x5646,0x6c7c,0x1e55⟩,Move.read,
  (Bits.readTree 8 0x2b9400ce5461a800000061a80000003a464169f861a800000061a8000000001e00493e179a8679c85dd60c350000000c35002710050e09e11070c80aed5000000aed482af807a08be3e879998b231800000b23184b1d8004400249f2c34061a804498853da40000053da43e5c0217630d402375e1f84e000001f84e1a9c600112005572b4cf186a011b610afd6000000afd602c900b940c35008d8c0515e000000515e0116e05f0c61a804700c2437c000002437c03ba400224008029404f800864570d230d4023a06106220000010622007bc1961186a011dc807b1e0000007b1e0006700089001cfd5cb70c350090288380f800000380f8000000044800dbba80f9800f422820900124fae75861a804960c18e300000018e300000036c830d40252100ae1a000000ae1a0000000112002ab8be97186a012a84040ba00000040ba000000008900124f5a00861a804aefc08e0c0000008e0c000002859186a012de2011060000001106000000a29c61a804bab8020a400000020a400000383c186a013361000020000000000000000008a0001865014000030d501f600061a502ac000c35504cb00186a50a730030d450bdb0061a850c8e00c3505)⟩


def wave2LRRRLLRLLRPage1 : Page :=
  ⟨⟨0x1168c,0x31c2,0x43be,0x1e03,0x5fd2,0x6f20,0x21b4⟩,Move.read,
  (Bits.readTree 8 0x569d019b40c350000000c3500000007762028078c350000000c350027108003c00927c2ca806ccb85d4a0c350000000c35002710043fc61a642deb851a6400000519f00dac02c2630d401c51c2e2be000002e2be174620011200927cb7a3186a010838137e500000137e5152630c958c35008ee384df58000004df580ec107a9861a80477601fb18000001fb180142821be186a011eae070cc00000070cc000000008a001b775013f001e84501f400249f5840461a8049954171a000000171a00000026ad186a012cc4040cf00000040cf000000008a00124f5b3f061a804bf2008fa40000008fa4000002d53186a0131e60113f000000113f000000b68461a804cab40211c000000211c000003de0186a0137b7000020000000000000000008a0001865014000030d501f600061a502ac000c355041800186a506ed0030d4508570061a85090b00c3505)⟩


def wave2LRRRLLRLLRPage2 : Page :=
  ⟨⟨0x113ec,0x1ec1,0x1375,0x29d6,0x493a,0x60fd,0x2a1d⟩,Move.read,
  (Bits.readTree 9 0xc51861a800000061a8000000312e837a58c350000000c350000000003b80927c2e0983b6a064700c350000000c350027100733c61a802eef85c13c000005c13c1388034a82fbd41e3982ded8000002ded81e28a0011200927cbbca186a01183710ca10000010ca10bb42085bc61a8045aa045d780000045d7843520237f186a0118e60dff7000000dff70aca90008a0027ac50140002ab95983061a8046b702dfb8000002dfb8101dc2755186a011b490a3c7000000a3c702a120008a0023185a57061a8046bd826740000002674007b102968186a011c75092b400000092b40184f0008a0020cd5a6d461a804764c236180000023618056742a96186a011db4086d200000086d2010690008a001f475014000200a502ac0021915ae0061a8047758200d000000200d002c982c7b186a011dfc07a740000007a74006d10008a001dc05b28461a8047d041c3b0000001c3b000000002280073f56a8e186a0125b0067ea00000067ea000000008a001b77502ac001e84506f000249f5b4d861a804a48816f480000016f48000002e55186a012cd8053a400000053a4000000008a00155c5cb6461a804c79c0ec14000000ec14000000022800493d7784186a013858020c300000020c3000000dff861a804e6ac03d700000003d7000000390b186a013f0f00d6600000006c5000000008a00030d5014000061a501f6000c355041800186a50d550030d450ebf0061a850f7300c3505)⟩


def wave2LRRRLLRLLRPage3 : Page :=
  ⟨⟨0x10a1e,0x4025,0x7223,0x27b3,0x6058,0x6924,0x28bf⟩,Move.read,
  (Bits.readTree 8 0xebd302b27186a000000186a00000008d0e824a58c350000000c350027140003c80927c2e88884e305a3a8c350000000c35002710051946197c2e6205580c000005580c0db5c35702fe561d4782e1a0000002e1a01adc40011200927cbd99186a010c29105da00000105da1050d08c8861a80466c024a300000024a3005d402719186a011f91077870000007787000000008a001e845014000249f5a8c061a804a2a817ba80000017ba80000033e1186a012ce0041c800000041c8000000008a00124f5d91c61a804c0cc092900000009290000003e5c308ba26ba6021ae00000021ae000001b5f8c3500994e80455800000045580000047f4186a0137c0000020000000000000000008b0001865014100030d501f600061a502ac000c355041800186a506390030d4507a30061a85085700c3505)⟩

def wave2LRRRLLRLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRLLRPage3)
    [wave2LRRRLLRLLRPage0,
     wave2LRRRLLRLLRPage1,
     wave2LRRRLLRLLRPage2]

def wave2LRRRLLRLLRTree : Tree 4 :=
  (Bits.readTree 2 0x3080001813580ca0000104d603200320029683)

theorem wave2LRRRLLRLLR : Covers ![(0x709,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRLLRList wave2LRRRLLRLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRLL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLLR


def wave2LRRRLLRLRPage0 : Page :=
  ⟨⟨0x11d43,0xf44,0,0x2c61,0x4675,0x6585,0x285c⟩,Move.read,
  (Bits.readTree 6 0x97c6180c000006180c000003a640869816a6861a800000061a8000000002200493e176d0000003023061a800000061a8013880278c271021f5c622e6c0000022e6c10f4c1e6a186a011c600d639000000d63909d1a0960c61a80496a41f05c000001f05c03c780022800927d6e70186a0133c2045df00000045df000000def861a8050d0c086d400000086d40000038dd186a014f23016740000000c0c000000008a00061a50140000c35501f600186a503610030d4504160061a8504ca00c3505)⟩

def wave2LRRRLLRLRList : ℕ → Page := fun _ => wave2LRRRLLRLRPage0

def wave2LRRRLLRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLRLR : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x4baf,0x5ad2)] :=
  cover wave2LRRRLLRLRList wave2LRRRLLRLRTree _ (by decide +kernel)

theorem wave2LRRRLLRL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRLR


def wave2LRRRLLRRLLLLPage0 : Page :=
  ⟨⟨0x4eea,0xbfb3,0x2c47b,0xaa1,0xe44,0xa078,0x1adc⟩,Move.read,
  (Bits.readTree 7 0x4e038000005658c00000557f804938297ae16bbe2d430000002d43009c401f62ea382018e1b3820000a1b3800d05013fc615643f1cc2f614000002f6141c57c29f8c35008962846ef00000046ef02f32858c186a011b170571800000057180000000087001e845013a00249f5cc830d4023ff20843c000000843c000001e9461a80497840bf18000000bf18000000021c00493d6ae861a804a51c0710c000000710c00000299a30d402560801b2a0000001b2a0000012ed186a01365c0055100000003bd000000008900030d5013e00061a501f2000c355035800186a505710030d4506210061a8506c600c3505)⟩


def wave2LRRRLLRRLLLLPage1 : Page :=
  ⟨⟨0x10757,0x32a7,0x61e5,0x2006,0x5ea1,0x7307,0x243a⟩,Move.read,
  (Bits.readTree 7 0x9e3b03903183570000018357000000d1f005b80186a000000186a004e20000780124f859510e2860c11f17fef0000017fef04e200dc915a370f1c51232d000001232d078a70c5f8c350080e588cc78000008cc788ea485e5c61a8046ed82d60c000002d60c24cc439b830d402397211c720000011c72082661e95186a011ef206dcd0000006dcd00fce00089001b775013e001e84501f300249f5843c61a8048440176580000017658000002374186a012424051330000005133000000008a00155c589d861a804ae680f868000000f868000000022800493d6d20186a012e090224e000000224e000000b5f061a804bf980411c000000411c0000020a1186a013583008b400000004df000000008a00030d5014000061a501f6000c355041800186a506ec0030d4507a00061a85085400c3505)⟩


def wave2LRRRLLRRLLLLPage2 : Page :=
  ⟨⟨0xf95a,0x4c44,0xa4ac,0x1f3b,0x6709,0x73f5,0x23eb⟩,Move.read,
  (Bits.readTree 7 0x7cd2012888c350000000c3500000004629c11cb061a800000061a8013888001e40493e16440432e42f2ac6178c000006178c138803a045a03c3a490497f400000497f4200b8316c30d402015a238060000023806220f41698186a011f9a083a300000083a301f4e0008900249f582ec61a8048e3c16ab40000016ab4000002668186a012a0d03fdf0000003fdf000000008a00124f5b5bc61a804cd1c090600000009060000003bb8619e44e56404c600000004c60000002ee5186a013cff00c9a00000006a4000000008a00030d5013e00061a501f4000c355036000186a504ca0030d45057e0061a85063200c3505)⟩


def wave2LRRRLLRRLLLLPage3 : Page :=
  ⟨⟨0x1264d,0x16de,7,0x2b38,0x5a3e,0x6acc,0x2993⟩,Move.read,
  (Bits.readTree 6 0x901461a800000061a8000000239602fbf8c350000000c350027128003b80927c2ecf0296905ed68c350000000c35002710045244a8dc3f09844cac0000044cac1a9bc22a4186a01001c11c1f0000011c1f1344c081a061a80470e031d800000031d8039ed822de186a01239b07a8c0000007a8c03b100008a001e845014000249f5a35861a8049d281584400000158440000033e2186a01297403b440000003b44000000008a00124f5e018617a44b018083640000008364000003951186a0135c5017680000000c12000000008a00061a50140000c35502ac00186a504ce0030d4505830061a85063700c3505)⟩

def wave2LRRRLLRRLLLLList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRRLLLLPage3)
    [wave2LRRRLLRRLLLLPage0,
     wave2LRRRLLRRLLLLPage1,
     wave2LRRRLLRRLLLLPage2]

def wave2LRRRLLRRLLLLTree : Tree 4 :=
  (Bits.readTree 3 0x3082000010028a03003200064e1006400441d4)

theorem wave2LRRRLLRRLLLL : Covers ![(0x594,0x709),(0x5046c,0x532d5),(0x27d8,0x2968),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRRLLLLList wave2LRRRLLRRLLLLTree _ (by decide +kernel)


def wave2LRRRLLRRLLLRPage0 : Page :=
  ⟨⟨0xe839,0x4cf3,0xb85c,0x2000,0x71f4,0x7701,0x287e⟩,Move.read,
  (Bits.readTree 7 0x1c6fa052c430d400000030d40000001fdaa09e4230d400000030d4009c40000f00249f0b34823dc215a162da82000002da8209c40188e2c3f21cf382496000000249601067a1044186a010a4608e4f0000008e4f0658509bf8c3500919782dc30000002dc3000000598461a8049eb0105380000010538000000022400493d6cd230d402609e04b740000004b74000001eb461a804eaa4040f000000040f0000002e8a186a01397300ac400000005da000000008a00030d5013d00061a501f2000c355035c00186a504110030d4504c50061a85057900c3505)⟩


def wave2LRRRLLRRLLLRPage1 : Page :=
  ⟨⟨0xf7e6,0x2775,0x1185,0x1ce4,0x65c7,0x75b5,0x26b5⟩,Move.read,
  (Bits.readTree 8 0x792021bb0b89c000000b89c000000515081c0789f7f8000009e27800048003c00927c2eac062800d68d177ec00000177ec04e200d28145fe0e8a1113c400000113c3075cc085d0c3500879a844cc00000044cc02e08063a861a804847c158b800000158b80894839fa30d4024cd4072dc00000072dc000000011200249ebe1c186a01308a020ff00000020ff0000008a68c31209cca007ec00000007ec000000589430d40270f600e580000000e5800000184951387a00003000000000000000000790001865012f00030d501e400061a50299000c355040300186a504b80030d45056c0061a85061f00c3505)⟩


def wave2LRRRLLRRLLLRPage2 : Page :=
  ⟨⟨0x1120b,0x1cd6,0,0x28bf,0x7489,0x707e,0x2c6a⟩,Move.read,
  (Bits.readTree 7 0x2f5f03a3b17795000001779500000092be0c2b030d400000030d4009c40000ee0249f0bb96123de164f82e68a000002e68a09c4010d1146fe0ede8113a800000113a3061ea0b308c3500899104b218000004b218491a0772c61a804a554127440000012744000002e3c186a01315c022d700000022d7000000910c61a804f8b0045100000004510000003837186a01430200cbb000000066d000000008a00030d5014000061a501f6000c35502ab00186a503600030d4504150061a8504c900c3505)⟩

def wave2LRRRLLRRLLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRRLLLRPage2)
    [wave2LRRRLLRRLLLRPage0,
     wave2LRRRLLRRLLLRPage1]

def wave2LRRRLLRRLLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000100064e1003200441d4)

theorem wave2LRRRLLRRLLLR : Covers ![(0x594,0x709),(0x532d5,0x5613f),(0x27d8,0x2968),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRRLLLRList wave2LRRRLLRRLLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRRLLL : Covers ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2968),(0x3c8c,0x4baf)] := by
  refine Covers.join 1 0x532d5 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2968),(0x3c8c,0x4baf)] 1 0x532d5 = ![(0x594,0x709),(0x5046c,0x532d5),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRLLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2968),(0x3c8c,0x4baf)] 1 0x532d5 = ![(0x594,0x709),(0x532d5,0x5613f),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRLLLR


def wave2LRRRLLRRLLRPage0 : Page :=
  ⟨⟨0x10279,0x2e4c,0x4b61,0x29dd,0x5de2,0x6a37,0x2c8f⟩,Move.read,
  (Bits.readTree 8 0x445c81db60bf09000000bf0900000059de830af0c350000000c350027108003c00927c2dec863e70642f8c145000000c1450271004c6c570f03b07c45fa40000045fa4212a0205f186a00ffdc12f1b0000012f1b165b80fbe0c35008c5a8595a000000595a05d33849be30d40238ea11baa0000011baa0813a133b0c35008fe38371c000000371c0000000045000dbba80a0000f42280fa80124fad0b430d40246a00c21e000000c21e0000015690c3500935b8299580000029958000000045000aae2db8630d402546e07b400000007b40000000011400249ebb448c350097438112880000011288000006d9030d4026124021340000002134000001b870c350098ad003fa00000003fa000000453d186a01368b000020000000000000000008b0001865014100030d501f700061a502ad000c35504cf00186a507a60030d45085b0061a85090f00c3505)⟩


def wave2LRRRLLRRLLRPage1 : Page :=
  ⟨⟨0x10ab2,0x1cd6,0xa46,0x2fac,0x6402,0x67f5,0x311c⟩,Move.read,
  (Bits.readTree 6 0x49e0102245e350000005e350000003d12011e1c52e100000052afc00000001e00493e1791c1c2fc31b7c606e000000606e0138802ab82954e1e23c221dc00000221dc0fc1a12f68c35007fb487afd8000007afd86a3407f7461a7c489141fe44000001fe440c0bc0022400927d68cd186a012b10046e900000046e9000000f2c061a804d8ac085600000008560000003d7f186a0146e8014980000000b31000000008a00061a50140000c35501f600186a503610030d4504160061a8504ca00c3505)⟩


def wave2LRRRLLRRLLRPage2 : Page :=
  ⟨⟨0x1087e,0x2086,0,0x2807,0x7779,0x6e2e,0x2e77⟩,Move.read,
  (Bits.readTree 7 0x11eb0000002dc60000002dc600000012e8418e40605d000000605d013880001dc0493e175f4269182d0685b2e0000005b2e0138803d644ce0c3d2c448630000004862c1f274366030d40204681cec8000001cec813dec16ac186a011b32084910000008491067ac0008900249f5f830c3500906f82b8f0000002b8f00000043fe30d4024e6207bb00000007bb0000000011400249eb37e8c350096f90118b800000118b800000643061a804d5d804510000000451000000218f186a0139a000aad00000005bf000000008a00030d5013f00061a501f5000c355036000186a504ca0030d45057e0061a85063200c3505)⟩

def wave2LRRRLLRRLLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRRLLRPage2)
    [wave2LRRRLLRRLLRPage0,
     wave2LRRRLLRRLLRPage1]

def wave2LRRRLLRRLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000100441d400320532d52)

theorem wave2LRRRLLRRLLR : Covers ![(0x594,0x709),(0x5046c,0x5613f),(0x2968,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRRLLRList wave2LRRRLLRRLLRTree _ (by decide +kernel)

theorem wave2LRRRLLRRLL : Covers ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 2 0x2968 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2968),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRLLL
  · rw [show Tree.upper ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 2 0x2968 = ![(0x594,0x709),(0x5046c,0x5613f),(0x2968,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRLLR


def wave2LRRRLLRRLRPage0 : Page :=
  ⟨⟨0x11020,0x2889,0x16b1,0x1d10,0x6584,0x727d,0x235f⟩,Move.read,
  (Bits.readTree 8 0x56c807f12303be00000303be000001de4c1807061a800000061a8013894001dc0493e17f6838b0865ea0c350000000c3500271007240a13e07513099d880000099d884ac785b7c61a8041dac4b298000004b298423782ea230b42234e01259c000001259c0415c1aa5186a011f57075ca00000075ca01b3900089001e845013e00249f5f938c350091a782b9d8000002b9d800000489e30d40252f807ad40000007ad4000000011400249eb6288c350096be01110000000111000000059c18661132640113d000000113d000000b4a461a804c3b001ebc0000001ebc000002e75186a0133be00692000000034d000000008a0001865014000030d501f300061a502a9000c355041400186a506330030d4506e70061a85079a00c3505)⟩


def wave2LRRRLLRRLRPage1 : Page :=
  ⟨⟨0xfe59,0x3daa,0x5cd7,0x2a29,0x6936,0x68b7,0x2d89⟩,Move.read,
  (Bits.readTree 8 0xb62e0339d186a000000186a0000000ed3c0535f186a000000186a004e29000780124f85cf40ee270bfed186a000000186a004e2009248b12c07a18889d900000089d90358b0402e30d4020b0821d780000021d782120a1f71186a011f110815000000081500099e0008900249f5a7a861a8049ae816ed80000016ed8000003509186a01295f040060000004006000000008a00124f5e2e061a804d7480915c000000915c00000312c30cbc276b2025fa00000025fa000001c958c35009c730045300000004530000004b30186a013ed3000020000000000000000008b0001865014100030d501f600061a502ac000c355041800186a505830030d4506380061a8506ec00c3505)⟩

def wave2LRRRLLRRLRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRLLRRLRPage1)
    [wave2LRRRLLRRLRPage0]

def wave2LRRRLLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010029683)

theorem wave2LRRRLLRRLR : Covers ![(0x709,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] :=
  cover wave2LRRRLLRRLRList wave2LRRRLLRRLRTree _ (by decide +kernel)

theorem wave2LRRRLLRRL : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x594,0x709),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] 0 0x709 = ![(0x709,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRLR


def wave2LRRRLLRRRPage0 : Page :=
  ⟨⟨0x135be,0x1584,0,0x333c,0x7105,0x6db1,0x2c98⟩,Move.read,
  (Bits.readTree 6 0x1a7c40d7ac61a800000061a80000003854413dbc61a800000061a8015000001e00493e166f01679814d9e30d400000030d4009c4016501300d0fab41225f000001225f089040890461a8045bb8495e800000495e838e8026d5186a01247b08dca0000008dca02f3c0008a00249f5d2b461a804adc01331800000133180000020428c35009ba38127a000000127a00000041b1186a014255017e70000000d01000000008b00061a50142000c35501f800186a503640030d4504190061a8504ce00c3505)⟩

def wave2LRRRLLRRRList : ℕ → Page := fun _ => wave2LRRRLLRRRPage0

def wave2LRRRLLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLLRRR : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x4baf,0x5ad2)] :=
  cover wave2LRRRLLRRRList wave2LRRRLLRRRTree _ (by decide +kernel)

theorem wave2LRRRLLRR : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 3 0x4baf ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x4baf)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 3 0x4baf = ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x4baf,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRRR

theorem wave2LRRRLLR : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 1 0x5046c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 1 0x5046c = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] 1 0x5046c = ![(0x594,0x87e),(0x5046c,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLRR

theorem wave2LRRRLL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] := by
  refine Covers.join 2 0x27d8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] 2 0x27d8 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x27d8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] 2 0x27d8 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x27d8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLLR


def wave2LRRRLRPage0 : Page :=
  ⟨⟨0x14236,0xa73,3,0x31d4,0x5b10,0x704b,0x27c1⟩,Move.read,
  (Bits.readTree 6 0xe803030ad186a000000186a0000000ba69828fb0c350000000c350000000003c80927c2c5fc29bd827cfc61a800000061a801388024501662a20e922863600000286361a31a1f22186a011d290dea8000000dea809d2509d9061a804964022ef40000022ef40ad500022800927d6c8a186a0139ed04edc0000004edc000000f74461a8051724094940000009494000003f8e186a01529601b830000000e2c000000008a00061a50140000c35501f600186a503610030d4504160061a8504cb00c3505)⟩

def wave2LRRRLRList : ℕ → Page := fun _ => wave2LRRRLRPage0

def wave2LRRRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave2LRRRLR : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x5ad2,0x7918)] :=
  cover wave2LRRRLRList wave2LRRRLRTree _ (by decide +kernel)

theorem wave2LRRRL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x7918)] := by
  refine Covers.join 3 0x5ad2 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x7918)] 3 0x5ad2 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x7918)] 3 0x5ad2 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x5ad2,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRLR


def wave2LRRRRPage0 : Page :=
  ⟨⟨0x11e38,0x1b31,2,0x14e4,0x74d3,0x7f5c,0x1cf0⟩,Move.read,
  (Bits.readTree 7 0x8ee40dce05d578000005d578000003f740bc9630968000003096809c40000ea0249f0ba8c1e3542c3785aadc000005aadc138803690836387c5108ecd8000008ecd8366086e98bc88881f284922000000492204c538465461a8046e9c1b41c000001b41c2426025bc30d402468a084920000008492000000011200249eba83186a012537025300000002530000000984614c44a97004ce00000004ce0000042394186a012c5500c50000000069d000000008a00030d5013c00061a501f1000c355035b00186a5040f0030d4504c20061a85057500c3505)⟩


def wave2LRRRRPage1 : Page :=
  ⟨⟨0x1067e,0x1ca8,0,0x2213,0x71d5,0x7568,0x2a2b⟩,Move.read,
  (Bits.readTree 7 0x953900000161760000016176000000a2fa0bdfe2e3f8000002e3f809c40000ee0249f0b78c13e4a15fdc2b884000002b88409c40179c24f441f44c2240e000002240e0ede0160f17f44103e7099060000009906103440e5f0c35008e29830d380000030d384b320478030d4023f7807b480000007b48000000011400249eb1468c350095c50120b000000120b00000060a061a804d850047600000004760000003092186a0139e400b3b000000061c000000008a00030d5013f00061a501f5000c355036000186a504150030d4504c90061a85057d00c3505)⟩


def wave2LRRRRPage2 : Page :=
  ⟨⟨0x1033f,0x1dc8,0,0x2845,0x76a1,0x777d,0x3192⟩,Move.read,
  (Bits.readTree 6 0x223b40000056bc00000056bc01388022c034da8bbf6800000bbf6827100003980927c2d6d82ac3864a28b7f8000000b7f802710043944b89439f703e468000003e4681b58036062faaa1f48410c620000010c621ab6e1cea181e7116bf05bbc0000005bbc054c20838461a80494e409a000000009a000e1cc3233186a012a76012e60000000ac6000000008a00061a50140000c35501f500186a502aa0030d45035f0061a85041300c3505)⟩


def wave2LRRRRPage3 : Page :=
  ⟨⟨0x13b40,0x1156,240,0x32a3,0x7af8,0x8321,0x2f3d⟩,Move.read,
  (Bits.readTree 5 0x44b3819320c350000000c3500000006124c13a385c448000005c44800088001e40493e164201516e147ca30d400000030d4009c40141514e990f039113970000011397059c60c368c35008a7b853770000005377047b3053ac61a804d04817cb80000017cb8186202cac186a01363002c650000001988000000008a000c355013f00186a501f40030d4502a90061a85035e00c3505)⟩

def wave2LRRRRList : ℕ → Page :=
  Bits.lookupD (wave2LRRRRPage3)
    [wave2LRRRRPage0,
     wave2LRRRRPage1,
     wave2LRRRRPage2]

def wave2LRRRRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a0b7c22400010027d830064005ad24)

theorem wave2LRRRR : Covers ![(0x594,0x87e),(0x5613f,0x61ae4),(0x24b8,0x2af8),(0x3c8c,0x7918)] :=
  cover wave2LRRRRList wave2LRRRRTree _ (by decide +kernel)

theorem wave2LRRR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0x3c8c,0x7918)] := by
  refine Covers.join 1 0x5613f ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0x3c8c,0x7918)] 1 0x5613f = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x24b8,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0x3c8c,0x7918)] 1 0x5613f = ![(0x594,0x87e),(0x5613f,0x61ae4),(0x24b8,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRRR

theorem wave2LRR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0x3c8c,0x7918)] := by
  refine Covers.join 2 0x24b8 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0x3c8c,0x7918)] 2 0x24b8 = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x24b8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0x3c8c,0x7918)] 2 0x24b8 = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x24b8,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRRR

theorem wave2LR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] := by
  refine Covers.join 3 0x3c8c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LRR

theorem wave2L : Covers ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] := by
  refine Covers.join 1 0x4a79a ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] 1 0x4a79a = ![(0x594,0x87e),(0x33450,0x4a79a),(0x1e78,0x2af8),(0,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] 1 0x4a79a = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2LR


def wave2RPage0 : Page :=
  ⟨⟨0x12871,0,0x18cc,0x1d2b,0xa3e,0x6761,0x1bd6⟩,Move.read,
  (Bits.readTree 6 0x27c000000b45061a800000061a800000029a80000023e28c350000000c350000000004380927c2eed00000067fd186a000000186a0000000f9e0000011e2a30d400000030d40095300010e0124f8b2360000017d662e83c000002e83c0f9521d6000000401d03d4fc000003d4fc17fa80021c0124f97ba000000912885a380000005a3801e818495800000951c83a3c8000003a3c800000004400124fafc4000001418004ed10000004ed1000000af00000014bf90263a000000263a0000008c20000015afa01f010000000e92000000008800061a5013c000c35501ef00186a503560030d4504bd0061a85062300c3505)⟩


def wave2RPage1 : Page :=
  ⟨⟨0x13ed9,0x50c,29,0x2471,0x655c,0x9ae5,0x21e5⟩,Move.read,
  (Bits.readTree 6 0x61a800a25861a800000061a800000030d40090f630d400000030d4000000000f20249f0b536000001393230d400000030d4009c40165a18b0a1fb2221f0a0000021f0a0aeb81067186a0120170a719000000a719067ae0e8b0c3500963502a0c0000002a0c013d7879286073052344060fc00000060fc00000328a186a014dfa014360000000ac3000000008a00061a5013f000c35501f400186a502a90030d45035d0061a85041100c3505)⟩

def wave2RList : ℕ → Page :=
  Bits.lookupD (wave2RPage1)
    [wave2RPage0]

def wave2RTree : Tree 4 :=
  (Bits.readTree 1 0x20000104a79a2)

theorem wave2R : Covers ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0x7918,0xf230)] :=
  cover wave2RList wave2RTree _ (by decide +kernel)

theorem wave2 : Covers ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0xf230)] := by
  refine Covers.join 3 0x7918 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0xf230)] 3 0x7918 = ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave2L
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0,0xf230)] 3 0x7918 = ![(0x594,0x87e),(0x33450,0x61ae4),(0x1e78,0x2af8),(0x7918,0xf230)] by
      funext i; fin_cases i <;> rfl]
    exact wave2R


def wave3LLLLLPage0 : Page :=
  ⟨⟨0x5d8f,0xd470,0x2a5fa,0x11d2,0,0x56f0,0x1b8d⟩,Move.read,
  (Bits.readTree 5 0x2ff840000061a800000061a800000028b860000030d400000030d4000000000f20249f0bc2b9d01a5b62b7e0000122b7e006d601ec181390f84d0d46b000000d46b000000aa861a80484441d6b0000001d6b00000029430cbc28cd008568000000856800000186a0162a700ca40002800ca40000000079000c355012a00186a501dc0030d45028d0061a85033900c3505)⟩


def wave3LLLLLPage1 : Page :=
  ⟨⟨0xf7e1,0x4e0a,0x12c06,0x1a26,0,0x4e35,0x132e⟩,Move.read,
  (Bits.readTree 5 0x139bf02283186a000000186a0000000a1a882ab58c350000000c350000000003c80927c2e7c12d9c0d4a6186a000000186a0039e00dd8176f40f20f16ea80000016ea802a5f08d98c1ba0847d06d678000006d67800000004480249f2e3a0615c047f1c23064000002306400000345630d4026aaa0ce8a000000ce8a000001f58181fe1417401bcc00000015550000000089000c355013e00186a501f30030d45035c0061a85040f00c3505)⟩


def wave3LLLLLPage2 : Page :=
  ⟨⟨0xc21a,0x764f,0x1b5cf,0x2298,0,0x5ab6,0x1d75⟩,Move.read,
  (Bits.readTree 7 0x273b60278a30d400000030d4000000142e905536186a000000186a000000000790124f85893140b40c53e186a000000186a008a8608038b69e079d38c2c6000000c2c60470e05a1061a803d2845ff38000005ff3828a20302230d402265c1b4ea000001b4ea0000019a4186a011d690ca59000000ca5900000000890036ee5013e003d09501f300493e5e350c3500907e858478000005847800000404a30d40246d61303800000130380000000114005572b08c8c34f896d704643000018464300000056d630aa6254a40d79a000000d79a0000000114003d08a028000493eb5d48c1a58984202724000000272400000056e6304de26b1006fbe0000006fbe000000011400249eb55a8bfd40a0f9010f580000010f580000055802fc402937e021d000000021d0000001e8417e7b14cef0051c0000000487000000008900030d5013f00061a501f5000c355036100186a506380030d45090c0061a8509c000c3505)⟩


def wave3LLLLLPage3 : Page :=
  ⟨⟨0x9e73,0x89a6,0x2072b,0x2f65,0,0x50c9,0x2c02⟩,Move.read,
  (Bits.readTree 6 0x1314000000186a000000186a0000000a60c8220b0c350000000c350000000003c80927c2cbc8a567868b20c350000000c350033898471c5dda83d03c561540002856154144e82f1630d401f70829ac60000029ac60dd7e186b186a011aaf0bcd6000000bcd60000000089003d095013e00493e5e520c350093b184af88000004af880000046fc30b5c25f320ddf4000220ddf4000000011400493eb86618571148aa053780000a05378000000de7c6065455f54076ac00000076ac0000032181840315bd8007aa00000006fb000000008a00061a50140000c35501f500186a503600030d45057f0061a85063300c3505)⟩

def wave3LLLLLList : ℕ → Page :=
  Bits.lookupD (wave3LLLLLPage3)
    [wave3LLLLLPage0,
     wave3LLLLLPage1,
     wave3LLLLLPage2]

def wave3LLLLLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a0722444006e005c9460001001e464)

theorem wave3LLLLL : Covers ![(0x594,0x87e),(0x33450,0x3edf5),(0x2af8,0x319c),(0,0x3c8c)] :=
  cover wave3LLLLLList wave3LLLLLTree _ (by decide +kernel)


def wave3LLLLRLPage0 : Page :=
  ⟨⟨0x493,0x125a0,0x3a226,0x1089,0,0x799b,0x2145⟩,Move.read,
  (Bits.readTree 4 0xa54500000186a000000186a0000000904e800000c350000000c350018098003c80927c2cfe480000061200000006120034bc0300b40612e17f320000017f320674c11c61a8034ba41a51c000501a51c0000026186a0137fc01b560000101b56000000008200186a501310030d4501d60061a85027b00c3505)⟩

def wave3LLLLRLList : ℕ → Page := fun _ => wave3LLLLRLPage0

def wave3LLLLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLLLRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0,0x1e46)] :=
  cover wave3LLLLRLList wave3LLLLRLTree _ (by decide +kernel)


def wave3LLLLRRLLPage0 : Page :=
  ⟨⟨0x4468,0xeba5,0x32947,0x1784,0,0x7e42,0x2356⟩,Move.read,
  (Bits.readTree 6 0x30d400000030d40000001c2340000030d400000030d4000000000f002ab98b4f7300000186a000000186a000000000790124f8580c571c02efbc5e6c0000005e6c0164fc26e0bdd686e8f097250000109725023548589183cf109580babc000020babb000000008700493e5f0a30d4023b220ecc8000000ecc80000014e630d4028e3a07e600000007e60000001a8030d3e2b81c0545c000040545c000001996186a0165ce007050000000705000000008900061a5013d000c35501f100186a502a40030d45040a0061a8504bc00c3505)⟩


def wave3LLLLRRLLPage1 : Page :=
  ⟨⟨0x597a,0xcec7,0x306f2,0x1899,0,0x77a8,0x240d⟩,Move.read,
  (Bits.readTree 7 0x7494000000c350000000c35000000052ae806eb861a800000061a8002c64001e40493e16b62a6501d72e30618005ac306160e1e6169c5eb70388f45016c000005016c140ec3e00c2018762609ba18000009ba18394b87f2186a0107bc0b740000000b7400000000087003d095013a00493e5879186a011b49094c400000094c4000000969186a011fd50834c000000834c0000000088002ab95a24186a012703066b900000066b9000000008800249f5b571866b13c0004af60000104af60000008720c35009c3881a190000001a190000000044800927ae57061a804e384076700000007670000003830b182ae6201fe60000001fe6000001b6e18669148ef003a60000000378000000008900030d5013600061a501eb000c355035400186a505700030d4507890061a85083a00c3505)⟩


def wave3LLLLRRLLPage2 : Page :=
  ⟨⟨0x568d,0xd9a8,0x27e7a,0x1cbf,154,0x69e6,0x269c⟩,Move.read,
  (Bits.readTree 6 0x36e400000061a800000061a800000028fac0213e30d400000030d40000d8000f20249f0be88aa8b85fc60c28b800000c28b82c2e07d31790a0ebb1148940000014894051d00a84184a80f8ee0bdc0000000bdc0000170008800493e5dc2186a01185608fbd0000008fbd0000008938c35009254833298000003329800000004480124fac43461a804e494129800000012980000003b8061a44526080b014000000b014000002208186a014ae6008db0000000738000000008a00061a5013e000c35501f300186a5035c0030d4504c30061a85057500c3505)⟩

def wave3LLLLRRLLList : ℕ → Page :=
  Bits.lookupD (wave3LLLLRRLLPage2)
    [wave3LLLLRRLLPage0,
     wave3LLLLRRLLPage1]

def wave3LLLLRRLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a000e1220001002d694)

theorem wave3LLLLRRLL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] :=
  cover wave3LLLLRRLLList wave3LLLLRRLLTree _ (by decide +kernel)


def wave3LLLLRRLRPage0 : Page :=
  ⟨⟨0x25c6,0x100ff,0x36a44,0x19ec,28,0x8460,0x2a20⟩,Move.read,
  (Bits.readTree 6 0x190aa0000030d400000030d400000014c8500000186a000000186a000000000790124f85d62b080205842fe68000002fe680e0601d18bdcd874a00909b800000909b81ee0853c181b40ee4e0c8ad000000c8ad046f90008700493e5f7a30c66200e6104e400000104e40000012e430d3e237640e220000000e220000000011000493eb69830d3e26f94089b400000089b40000016f830d40298e604e8a0000004e8a000001bf2186a01521e006480000000648000000008900061a5013d000c35501f100186a503580030d4504bd0061a85056c00c3505)⟩


def wave3LLLLRRLRPage1 : Page :=
  ⟨⟨0x3940,0xe793,0x36155,0x1acb,1,0x90bd,0x2a18⟩,Move.read,
  (Bits.readTree 7 0x6f39800000c350000000c35000000052d4c0000061a800000061a8006134001e40493e165e15a1b0b7bd178dd00001178dd06c710b422f7a81ce82255840000025584090fa10863061c1cb7021d920000021d920bdba11a230c321ff6420016000002001610c9e00110007a12a027800927cb45430d4021faa15d500000015d500a370169830d4022f9e0f612000000f6120000000110005572b7f630d40249fa0d410000000d41000000190430d4026b700b12e000000b12e0000000110003d08a027800493ebe5a30d402738208a1a0000008a1a00000149e186a01384c030480000003048000000008900124f5fc80c35009b4800d7f8000000d7f80000048c030cca2858c01aa40000001aa4000001df0186a014abb0034f0000000335000000008900030d5013f00061a501f4000c355035d00186a5062d0030d4508480061a8508fa00c3505)⟩


def wave3LLLLRRLRPage2 : Page :=
  ⟨⟨0x3220,0xf7e3,0x2cb99,0xfd5,505,0x9219,0x1d43⟩,Move.read,
  (Bits.readTree 8 0xd43800000186a000000186a00000009fb4000000c350000000c35000f870003c80927c2f2c5551827d2c60be00000060be01935c2b18bcec072d2893cf80000893cf8189807f31817d0ee8211efe0000011efe054b709e0184b70ef460f218000000f218069c800088003d095013b00493e5be4186a0106c40b0c5000000b0c5033500d6a186a010bec07fc70000007fc7001fa00088002ab95fc5186621087305bfd0000005bfd000000008800249f5b168c30608ecc01b3d0000001b3d0000006ad0618a84bcb806c480000006c4800000355186901419200f470000000f47000000d5461a405064803d1c0000003d1c000002333186a0145af006100000000129000000008a0001865013c00030d501ee00061a502a3000c355035800186a505740030d45078e0061a85083f00c3505)⟩


def wave3LLLLRRLRPage3 : Page :=
  ⟨⟨0x3618,0xe291,0x28610,0x1012,145,0x8eb2,0x1f52⟩,Move.read,
  (Bits.readTree 7 0x250a82ee7061a800000061a800000025d9206f1c30d400000030d4009c40000f20249f0bea2979c1c5c62f9d0002b62f9ce0e74617405ec7438da44cf7c000004cf780c4c0245c60c6835ecc491680000049168185a4282861a803e75045b940000045b94255b80022000f425404f00124f9701061a8041ecc2d86c000002d86c156c035d061a80439201decc000001decc000000022000aae57dd461a8044c4818e1c0000018e1c0000024dc30d4022b7e0a0e4000000a0e40000000112003d08a027a00493eb70d186a0116a603e250000003e25000000dcd8c315093220164f800000164f8000000044800927aebc86198c4b4f4067d800000067d80000035e630d402635c01a320000001a32000001663186a0140c50041b000000035e000000008900030d5013e00061a501f3000c355035d00186a5062e0030d4508490061a8508f900c3505)⟩

def wave3LLLLRRLRList : ℕ → Page :=
  Bits.lookupD (wave3LLLLRRLRPage3)
    [wave3LLLLRRLRPage0,
     wave3LLLLRRLRPage1,
     wave3LLLLRRLRPage2]

def wave3LLLLRRLRTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800b284e0000a000e1220001002d694)

theorem wave3LLLLRRLR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] :=
  cover wave3LLLLRRLRList wave3LLLLRRLRTree _ (by decide +kernel)

theorem wave3LLLLRRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] := by
  refine Covers.join 1 0x44ac7 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] 1 0x44ac7 = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLRRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] 1 0x44ac7 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLRRLR


def wave3LLLLRRRPage0 : Page :=
  ⟨⟨0x3592,0xf2d0,0x34652,0x1a60,0,0x7086,0x2665⟩,Move.read,
  (Bits.readTree 5 0x69a8800000c350000000c35000000052bc4052c061a800000061a8000000001e40493e168c155b30d44217a2c0000317a2c0824d0d0c2f7d41dbd22600e000022600e0869a128a306821f964160c400000160c4000000011000927cba9830ad621f2a0dd5e000000dd5e00000161230d3826764093cc00002093cc000001c0f186a01492700cf70000000cf70000000089000c355013d00186a501f10030d4503580061a85040a00c3505)⟩


def wave3LLLLRRRPage1 : Page :=
  ⟨⟨0x7f6a,0xa6e8,0x27b90,0x4a0f,76,0x4815,0x3d3c⟩,Move.read,
  (Bits.readTree 5 0x246f60000030d400000030d400000015590044f0186a000000186a000000000790124f85a8f8aa2a062bf0c350000000c35005e6d05652301ea18f402ae96000002ae960feac18e38c35007e9c88b590000008b5903acd06f1c30d4022d4a1aa6e000001aa6e0cb9400114007a12a028000927cb069861a804a0a41caac000001caac0000023ea8c34f8a29a821a900000021a90000004ad1186a0159d400d360000000d36000000008b000c355014200186a501f90030d45041b0061a8504d000c3505)⟩


def wave3LLLLRRRPage2 : Page :=
  ⟨⟨0x1cfc,0xffa3,0x372c3,0x2a39,0,0x7057,0x3bfd⟩,Move.read,
  (Bits.readTree 5 0x33be00000061a800000061a800000029d240000030d400000030d4000000000f20249f0b988ad70886600bd26800118bd2683a9804910bef987e558660c800000660c82a2d8496c619e8429001ad94000001ad94000002d3230d2c26edc088860000808886000001d41868d1478300bb80000000bb80000000085000c355013a00186a501ef0030d4502a30061a85035500c3505)⟩


def wave3LLLLRRRPage3 : Page :=
  ⟨⟨0x5beb,0xc128,0x2d7db,0x4dd0,94,0x5030,0x5049⟩,Move.read,
  (Bits.readTree 5 0x105ab00000186a000000186a0000000aaf2014050c350000000c350009eb0003c80927c2ca8455bdc3094061a800000061a802904025cd179cc0be5d166be00000166be09db109d2461a2040de43d2fc000003d2fc1cef8002280124f976bd186a01185a0868300000086830215308c5c30d40241b80ba32000000ba32000000011600493ebd1e0c34f8a295823ab00000023ab000000401c185db14c8d00daf0000000daf000000008b000c355014100186a502ae0030d45041a0061a8504cf00c3505)⟩

def wave3LLLLRRRList : ℕ → Page :=
  Bits.lookupD (wave3LLLLRRRPage3)
    [wave3LLLLRRRPage0,
     wave3LLLLRRRPage1,
     wave3LLLLRRRPage2]

def wave3LLLLRRRTree : Tree 4 :=
  (Bits.readTree 2 0x3080001800b5a5200001002d6940032044ac72)

theorem wave3LLLLRRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2e4a,0x319c),(0x1e46,0x3c8c)] :=
  cover wave3LLLLRRRList wave3LLLLRRRTree _ (by decide +kernel)

theorem wave3LLLLRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x1e46,0x3c8c)] := by
  refine Covers.join 2 0x2e4a ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x1e46,0x3c8c)] 2 0x2e4a = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLRRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x1e46,0x3c8c)] 2 0x2e4a = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2e4a,0x319c),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLRRR

theorem wave3LLLLR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] := by
  refine Covers.join 3 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0,0x1e46)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLRR

theorem wave3LLLL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] := by
  refine Covers.join 1 0x3edf5 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] 1 0x3edf5 = ![(0x594,0x87e),(0x33450,0x3edf5),(0x2af8,0x319c),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] 1 0x3edf5 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLLR


def wave3LLLRPage0 : Page :=
  ⟨⟨0x6d0f,0xa4a9,0x27823,0x3c05,0,0x6613,0x3963⟩,Move.read,
  (Bits.readTree 5 0xcbdf02cea186a000000186a0000000e7914907009ac186a000000186a000000000880124f85d08150cf0e74c186a000000186a009c840e080bee18700e0956b800000956b837b38438230d40211281695c000001695c06c960011400927cb8ef0c34d88af6836a600000036a60000007a6c61a68520681073c0000c1073c000002abb186a017cee00dbe0000000dbe000000008a000c355013f00186a501f50030d4503600061a85041400c3505)⟩

def wave3LLLRList : ℕ → Page := fun _ => wave3LLLRPage0

def wave3LLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLLR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x319c,0x3840),(0,0x3c8c)] :=
  cover wave3LLLRList wave3LLLRTree _ (by decide +kernel)

theorem wave3LLL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x3c8c)] := by
  refine Covers.join 2 0x319c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x3c8c)] 2 0x319c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x3c8c)] 2 0x319c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x319c,0x3840),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLLR


def wave3LLRLLPage0 : Page :=
  ⟨⟨0x126c9,0x9ae,0x1805,0x2a6c,0x145b,0x51f8,0x1cb1⟩,Move.read,
  (Bits.readTree 6 0x2cba186a000000186a00000008420a6220c03030d400000030d40000000010e0249f0b92e0000016bf830d400000030d4007b8e164f0d30a0e61a186a000000186a009e1e0e158c35007f3c089ec00000089ec017e387e6861a8043fb43cd98000003cd980aea42195186a011abe0e018000000e018024d30008a0036ee5013f003d09501f400493e593d061a8047fec2b00c000002b00c0000029b1186a01230d093d900000093d9000000008a002ab95c00c61a80497ec1bcf0000001bcf0000000022800927d73b116818135e7041fe00000041fe000000cec04ba1c52704084e000000084e000000352d123161592f016300000000b71000000008a00061a50140000c35501f600186a504180030d4506ed0061a8507a100c3505)⟩

def wave3LLRLLList : ℕ → Page := fun _ => wave3LLRLLPage0

def wave3LLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLRLL : Covers ![(0x594,0x87e),(0x33450,0x3edf5),(0x2af8,0x319c),(0x3c8c,0x7918)] :=
  cover wave3LLRLLList wave3LLRLLTree _ (by decide +kernel)


def wave3LLRLRLLLPage0 : Page :=
  ⟨⟨0x10fc4,0x95b,0,0x2e25,0x14db,0x5775,0x2515⟩,Move.read,
  (Bits.readTree 10 0x5d60861a805d608000003f18000000ddf861a800000061a8000000002200493e160fc000001551a30d400000030d400720e179b075300fabe172e800000172e8084e3085b461a803d9f85be3c000005be3c2ee102279186a011347154d300000154d30cd300997861a804569c3dc10000003dc101baec0022800dbb94050000f425407d80124f96af1186a0118bb0e917000000e917066d20b76061a80465483284000000328400e4482faa186a01190d0ca9c000000ca9c039750bfb461a804698c2e60c000002e60c0bbbc0022800adf14050000b0fd407d800b71970c9186a011a640b509000000b50902be30c43c61a8046b682c380000002c3800a4d00022800a95d7161186a011b2a0acc9000000acc9026810c6f061a8046d8c2a32c000002a32c08f480022800a64d4050000a7d5720a186a011bc40a4a8000000a4a8020f80c9e061a8046f40283000000028300078840022800a34172ae186a011c7609c960000009c9601b490cc9c61a80471dc266f400000266f4064a80022800a0354050000a1bd40ab000a4c9733d186a011d7d08b900000008b90000000d02c61a8047818221b000000221b00000000228009ba17418186a01205d081120000008112000000008a002625501f60027ac507a6002ab95d29c61a80490741d89c000001d89c000003842186a0126e506ba90000006ba9000000008a0021915e23861a804c8101786400000178640000000228007a11407d800927d7877186a013533048fc00000048fc000000e13861a804dbdc0cc54000000cc54000000022800493d77b416077142e201d870000001d87000000dfe454f5c51d40037e000000037e000000233c16d421474c00d1d00000006ad000000008a00030d5014000061a501f6000c355036200186a5102e0030d4513050061a8513ba00c3505)⟩

def wave3LLRLRLLLList : ℕ → Page := fun _ => wave3LLRLRLLLPage0

def wave3LLRLRLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLRLRLLL : Covers ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] :=
  cover wave3LLRLRLLLList wave3LLRLRLLLTree _ (by decide +kernel)


def wave3LLRLRLLRPage0 : Page :=
  ⟨⟨0xfcf1,0x11ba,0xbe9,0x3247,0x2312,0x57b2,0x2dff⟩,Move.read,
  (Bits.readTree 9 0x5d0bc389f05d0bc00000227600000093d630d400000030d4000000001120249f0bd26000001a77e2f1c2000002f1c209c401959145510ea22142ae00000142ae046500876461a803de24595080000059508271002251186a010f41137b400000137b40f2e60008a003d095014000493e5a6cc61a804620043bec0000043bec284e82c74186a0118e40d2a2000000d2a204a780008a002dc65bfb061a80462983102000000310201041831b9186a0118890b4c9000000b4c9035df0008a0029325cc5861a8046650298ec00000298ec0b1703585186a0118e909f460000009f46027610dab861a80463f02858400000285840a7640022800958940500009895407d8009eb140d8800aae57766186a01197b09255000000925501e8e0e19c61a804670c22fac0000022fac0679c00228008f6d7878186a011b9907e080000007e0800ed40008a0023185e9d461a80471e01c224000001c22400b003c3a186a011e3d06a290000006a29000000008a00200a501400021915edc061a804914c1713000000171300000000228007a114106000927d7cfa186a013624049ac00000049ac000000f2e461a804f4bc0d1e8000000d1e8000000022800493d7c41186a01409601d710000001d71000000f25861a80509140376800000037680000020b5186a014823008b000000004cc000000008a00030d5014000061a501f6000c355036200186a50ca00030d450ec10061a850f7500c3505)⟩


def wave3LLRLRLLRPage1 : Page :=
  ⟨⟨0xf0d1,0x4e7f,0xc337,0x37aa,0x3bde,0x59b6,0x301c⟩,Move.read,
  (Bits.readTree 7 0x243a8045fe30d400000030d400000013ec60518a186a000000186a000000000790124f85936098050566c8c350000000c35003e4c043862f270194e82f46c000002f46c0d7a0131e8c350076000a621800000a62183b1404c3030d40213f22c052000002c0521eb1600114007a12a028000927cb5c38c35008d2d075e800000075e802c300654030d40232de1949c000001949c0838c1b400c35008cc805388000000538800aee800450013d6280a000155caedb830d402429610bc00000010bc0000001f5d0c3500934a036a280000036a28000000045000f42280a000124fac3ae186a013317046f000000046f0000000875630d40274620486a000000486a00000187c61a8050ba0048d800000048d80000020b5186a014381008b40000000567000000008a00030d5013d00061a501f4000c35502ab00186a506390030d45085b0061a85091000c3505)⟩


def wave3LLRLRLLRPage2 : Page :=
  ⟨⟨0x11363,0xcb4,0,0x4e0f,0x302f,0x4d46,0x3f19⟩,Move.read,
  (Bits.readTree 5 0xc2378c3500c23780000049a80000034370c350000000c350000000004400927c2e358000003000861a800000061a801388022da182cf0f3c61301a000001301a000000aba061a80424485113c000005113c27cb8002280124f97583186a01203f0853b000000853b003fa0ef285f7cc4e7d0156740000015674000003f27186a0146a0025c900000015ae000000008a000c355014000186a501f60030d4503620061a85041700c3505)⟩

def wave3LLRLRLLRList : ℕ → Page :=
  Bits.lookupD (wave3LLRLRLLRPage2)
    [wave3LLRLRLLRPage0,
     wave3LLRLRLLRPage1]

def wave3LLRLRLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000100070910032004baf4)

theorem wave3LLRLRLLR : Covers ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] :=
  cover wave3LLRLRLLRList wave3LLRLRLLRTree _ (by decide +kernel)

theorem wave3LLRLRLL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] := by
  refine Covers.join 1 0x44ac7 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] 1 0x44ac7 = ![(0x594,0x87e),(0x3edf5,0x44ac7),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] 1 0x44ac7 = ![(0x594,0x87e),(0x44ac7,0x4a79a),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLRLLR


def wave3LLRLRLRPage0 : Page :=
  ⟨⟨0xf30c,0xe72,0,0x5ef3,0x2287,0x360b,0x5355⟩,Move.read,
  (Bits.readTree 5 0x5ef8061a805ef80000003840000000af6830d400000030d4000000001120249f0bad3000000d391186a000000186a0030b20a17c61a803dcbc4fbd0000004fbd000c383049186a010f610d0ea000000d0ea019680008a00493e5e4d861a804a4bc2013800000201380000021190b52f8a23a02b808000002b8080000068e3152ad158ef02102000000124c000000008b000c355014200186a501f80030d4503640061a85041900c3505)⟩

def wave3LLRLRLRList : ℕ → Page := fun _ => wave3LLRLRLRPage0

def wave3LLRLRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLRLRLR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2e4a,0x319c),(0x3c8c,0x5ad2)] :=
  cover wave3LLRLRLRList wave3LLRLRLRTree _ (by decide +kernel)

theorem wave3LLRLRL : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x5ad2)] := by
  refine Covers.join 2 0x2e4a ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x5ad2)] 2 0x2e4a = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x2e4a),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x5ad2)] 2 0x2e4a = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2e4a,0x319c),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLRLR


def wave3LLRLRRPage0 : Page :=
  ⟨⟨0x102da,142,0xbd0,0x6138,0x1012,0x34e8,0x4d11⟩,Move.read,
  (Bits.readTree 4 0x15e720129515e72000000b4d00000022cd0c0d3800000c0d3800000004480927c2f800000002e6345bb6c61a805bb6c13880375e30d402617c23e2c0000023e2c108e21adb8c350099e60449980000044998000006195186a0144cb036980000002010000000008b00186a501410030d4501f60061a8502ab00c3505)⟩

def wave3LLRLRRList : ℕ → Page := fun _ => wave3LLRLRRPage0

def wave3LLRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLRLRR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x5ad2,0x7918)] :=
  cover wave3LLRLRRList wave3LLRLRRTree _ (by decide +kernel)

theorem wave3LLRLR : Covers ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] := by
  refine Covers.join 3 0x5ad2 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] 3 0x5ad2 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x5ad2)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] 3 0x5ad2 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x5ad2,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLRR

theorem wave3LLRL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] := by
  refine Covers.join 1 0x3edf5 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] 1 0x3edf5 = ![(0x594,0x87e),(0x33450,0x3edf5),(0x2af8,0x319c),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] 1 0x3edf5 = ![(0x594,0x87e),(0x3edf5,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRLR


def wave3LLRRPage0 : Page :=
  ⟨⟨0xdd99,0,0x1609,0x66b0,864,0x5860,0x531f⟩,Move.read,
  (Bits.readTree 4 0x2ab9e0cdca2ab9e00000157000000120e45bcb4000005bcb4000000021c0493e16c50000005bda8b457800000b45780335859980000023c1c1d71c000001d71c08024127c0000004d97c1297c000001297c000003fef00000168d101c990000001c99000000008a00186a501410030d4501f70061a8502aa00c3505)⟩

def wave3LLRRList : ℕ → Page := fun _ => wave3LLRRPage0

def wave3LLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LLRR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x319c,0x3840),(0x3c8c,0x7918)] :=
  cover wave3LLRRList wave3LLRRTree _ (by decide +kernel)

theorem wave3LLR : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0x3c8c,0x7918)] := by
  refine Covers.join 2 0x319c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0x3c8c,0x7918)] 2 0x319c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x319c),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0x3c8c,0x7918)] 2 0x319c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x319c,0x3840),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLRR

theorem wave3LL : Covers ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x7918)] := by
  refine Covers.join 3 0x3c8c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LLR


def wave3LRLLLLPage0 : Page :=
  ⟨⟨78,0x116b4,0x35fae,0x1a1e,0x75c,0x8835,0x3007⟩,Move.read,
  (Bits.readTree 4 0x1e1cc61a8061a800000061a800000025f9230d402db58000002db5800000000f20249f0b615bc3186a017175000001717509c400b38bcf00c3500720f000000720f060e0045f185df00000066d000000066d0050200e8186a0186a00186d000000186d000000008400186a501370030d4501e80061a85029500c3505)⟩

def wave3LRLLLLList : ℕ → Page := fun _ => wave3LRLLLLPage0

def wave3LRLLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave3LRLLLL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0,0x1e46)] :=
  cover wave3LRLLLLList wave3LRLLLLTree _ (by decide +kernel)


def wave3LRLLLRLLLPage0 : Page :=
  ⟨⟨0x2d98,0xe293,0x2e875,0x1381,0x71d,0x94ed,0x2639⟩,Move.read,
  (Bits.readTree 6 0x4a1486ba38c350000000c3500000004e448027505f06c000005f06c13880001e40493e16ac2a6ae14b5c2cf54000002cf540dac01490bc71873d309bbf8000009bb982456850d181fc0e7fc1118b000001118b057010b94306841e5361ca8c000001ca8c0f51a0010e007a12a027400927cbce0619343efc426f400000026f40110c0264461a804023015df00000015df0000000022000927d6e5061908470680d4cc000000d4cc000002bf630cd224794033b400000033b400000160a186a013b2c0060b000000060b000000008900061a5013e000c35501f200186a503590030d4505710061a85062200c3505)⟩

def wave3LRLLLRLLLList : ℕ → Page := fun _ => wave3LRLLLRLLLPage0

def wave3LRLLLRLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave3LRLLLRLLL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x1e46,0x2d69)] :=
  cover wave3LRLLLRLLLList wave3LRLLLRLLLTree _ (by decide +kernel)


def wave3LRLLLRLLRLLPage0 : Page :=
  ⟨⟨0x3119,0xe331,0x342f8,0x144d,0,0x971d,0x2404⟩,Move.read,
  (Bits.readTree 8 0x7bb9000000c350000000c3500000004f34c0a0b861a800000061a8013880001e40493e17642a55e194842cb22000002cb220dac01bac5e8982d3c44823000000482301575c3c60c04387bd486f368000006f36837c88004380249f2dd68c35008284869ee00000069ee04aa606488c3500896a8455b000000455b01cb00004400155caf2f8c35008cdb8355180000035518071e07be8c35008e4502ecf0000002ecf00000000440010c8ac20461a80485641437c000001437c0000000224007a11407c400927d68b830d40248fa080260000008026000001b7e186a01227802b830000002b83000000008900124f5efa0c3350980000cbe8000000cbe80000077d861a5c4d0280336000000033600000030d4027b7e011ea00000011ea000001719186a013d1d00192000000018f00000000890001865012e00030d501e300061a50298000c355040200186a507870030d4508ed0061a85099e00c3505)⟩


def wave3LRLLLRLLRLLPage1 : Page :=
  ⟨⟨0x1df0,0xfb86,0x37628,0x12f6,765,0xa1ca,0x23db⟩,Move.read,
  (Bits.readTree 5 0xe2e400000186a000000186a00026e0a0c1000000c350000000c35001c950003c80927c2f7161eb1100f146230000714622037f908042f7081fb2a1802000000180200b47012fc30b92214bc0ce1c000000ce1c0000c1248186a01295a042f600001042f6000000fa1867413cf900dcb0000000dcb0000000084000c355013900186a501ed0030d4502a00061a85034f00c3505)⟩


def wave3LRLLLRLLRLLPage2 : Page :=
  ⟨⟨0x71a,0x1211b,0x43e07,0x1291,860,0xaa83,0x22ae⟩,Move.read,
  (Bits.readTree 5 0xc6cf00000186a000000186a0000000a8aa000000c350000000c350027100003c80927c2e91639a186a0173be00000173be04e200eb05e3043b8b43ace0000003ace03397827c4614f8411742fbc4000002fbc42a93836ac6194441fb8164a000000164a0000000022000927d68ee30caa2254c069880000006988000001763186a0149a300eae0000000cd70000000089000c355013e00186a502a60030d4503580061a85040700c3505)⟩


def wave3LRLLLRLLRLLPage3 : Page :=
  ⟨⟨0x42da,0xd3fc,0x2971d,0xa34,0xe88,0x9eaf,0x19c3⟩,Move.read,
  (Bits.readTree 9 0x4f2e053b80c350000000c3500000004a2c41aa2861a800000061a8013880001e40493e1699a01d30a2e746000002e74609c4017e2b0c710109120000010815000000c702ff0a1c3b41b166000001b1660ca3a0010e00927cb2d030cfc1f82a1694e000001694e0e03a17f230d4020f1a0b1aa000000b1aa000000011000493eb0d7186a0114b20356e000000356e000000aae0c35008f2800d760000000d7600000050c31c899100065a0000000656800000554c61a8048ee001b600000001b60000002aa430d2424a3a006dc00000006dc00000185401303200002000000000000000000790000c35012e000186501e300030d5028f00061a50344000c35503f900186a505610030d4506b90061a85075e00c3505)⟩

def wave3LRLLLRLLRLLList : ℕ → Page :=
  Bits.lookupD (wave3LRLLLRLLRLLPage3)
    [wave3LRLLLRLLRLLPage0,
     wave3LRLLLRLLRLLPage1,
     wave3LRLLLRLLRLLPage2]

def wave3LRLLLRLLRLLTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800193860000a0069f48000104d6032)

theorem wave3LRLLLRLLRLL : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x2af8,0x2ca1),(0x2d69,0x3c8c)] :=
  cover wave3LRLLLRLLRLLList wave3LRLLLRLLRLLTree _ (by decide +kernel)


def wave3LRLLLRLLRLRPage0 : Page :=
  ⟨⟨0x1cc8,0xf7ac,0x39793,0x1a9c,2,0x8f9c,0x2e7e⟩,Move.read,
  (Bits.readTree 6 0x5ee0800000c350000000c3500279d05162c0000061a800000061a800acb0001e40493e16f02bf7e163dc2bcc4000002bcc40abe017a0bba208b0889b1c0000009b1c0327805dd17fc1105b80bbb8000000bbb8060ac0008700493e5a2a186180fce90809e000000809e009ee0ca51861810e69058230000005823000000008800249f58cc0c30f08fe581a460000001a4600000077630d4028460040c800000040c8000001cde18672139f4005f400000005f4000000008900061a5013b000c35501f000186a503580030d4504bd0061a85056e00c3505)⟩


def wave3LRLLLRLLRLRPage1 : Page :=
  ⟨⟨0x2c32,0xe9e2,0x32e53,0x12ca,0xb7e,0xa2d9,0x25af⟩,Move.read,
  (Bits.readTree 5 0xf38b00000186a000000186a00000009d81815b00c350000000c350027480003c80927c2d664c445e85946000000594601389823717ab10e7311111f000041111b0366f0a383039a1f3ee1765e000001765e059f40010e00927cb0c430c4a1f77c175a400000175a413ada158c30d4020a240b234000000b2340087e0011000493ebf2030d3a22926080460000208046000001646186a01362c00d4a0000000ce30000000089000c355013d00186a502a50030d45040a0061a8504af00c3505)⟩


def wave3LRLLLRLLRLRPage2 : Page :=
  ⟨⟨0xfeb1,0x2b02,0x3504,0x4168,0x5db3,0x53cf,0x3f3f⟩,Move.read,
  (Bits.readTree 7 0xa91400000181930000018193000000b4cf0627a186a000000186a004e24000780124f85a43867cc8620a8c350000000c35002710078e0619c830ac8539d800000539900dac023d0177410fb151475400000147540c07e0008a00493e5a87861a804417846f2c0000046f2c60000372f186a01158a0c24a000000c24a09d4a0f52c61a80451882556400000255640eb9c00228008645798a186a011e0706da30000006da3000000008a001e84501f600249f581a230d40247b60a9e0000000a9e00000012d9461a804aa080ed48000000ed48000000022c00493d66c98c35009972010e900000010e90000004e9f186a013e30015350000000bba000000008b00061a50142000c35502b000186a505880030d4506f30061a8507a800c3505)⟩

def wave3LRLLLRLLRLRList : ℕ → Page :=
  Bits.lookupD (wave3LRLLLRLLRLRPage2)
    [wave3LRLLLRLLRLRPage0,
     wave3LRLLLRLLRLRPage1]

def wave3LRLLLRLLRLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0069f48000104d6032)

theorem wave3LRLLLRLLRLR : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x2ca1,0x2e4a),(0x2d69,0x3c8c)] :=
  cover wave3LRLLLRLLRLRList wave3LRLLLRLLRLRTree _ (by decide +kernel)

theorem wave3LRLLLRLLRL : Covers ![(0x594,0x709),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] := by
  refine Covers.join 2 0x2ca1 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x709),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] 2 0x2ca1 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x2af8,0x2ca1),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLLRLL
  · rw [show Tree.upper ![(0x594,0x709),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] 2 0x2ca1 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x2ca1,0x2e4a),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLLRLR


def wave3LRLLLRLLRRPage0 : Page :=
  ⟨⟨0x3ab5,0xd285,0x2492c,0xdd8,960,0x966d,0x1efe⟩,Move.read,
  (Bits.readTree 7 0x27dd82e02461a800000061a800000023e3a0f43c302d600000302d609c40000f20249f0b581458c0a289175bc00000175bc06d6009682f1a21c1462848c000002848a083a41c18606983977c41a000000041a0011b9c21f0611583addc3bcbc000003bcbc1d31c0022000f425404ec0124f9679061a803fc2c26f800000026f80101f030c861a8043fdc192a400000192a406730377c61a8046d1413e8c0000013e8c0000000220007a11404f000927d61b030d40240d607cb00000007cb0000001674186a01212e02b600000002b60000000008900124f5c5e8c350093eb80cd70000000cd700000057830d3e27e9e01d940000001d940000014e5186a013bc600442000000035d000000008900030d5013b00061a501f0000c355035a00186a505760030d4507900061a85084100c3505)⟩


def wave3LRLLLRLLRRPage1 : Page :=
  ⟨⟨0x2feb,0xd1ef,0x245fd,0xf4c,67,0x9776,0x23e4⟩,Move.read,
  (Bits.readTree 7 0x13fd01e6cc30d400000030d400000011d2e092ea17989000001798904e20000790124f85a28a52904efd8b50b800000b50b836b004ce179e70c44a12ba00000012ba0041820da63019219b66213d400000213d40c3001cb8610983b7403ca44000003ca4420de00021c00f425404e80124f9610861a8040d98306fc00000306fc1bc18227c61a80440f026044000002604417dec0022000aae56aac61a804216c17598000001759800000328c61a8042ce812de40000012de40000000220007a11404f000927d7ab061a8045c940f980000000f9800000027ee30d3822976054a800000054a8000000011200249eba2d1860812349018470000001847000000f630d1825352016d600000016d600000162c186a012d4b003e9000000031d000000008900030d5013800061a501ed000c355035600186a506260030d45083f0061a8508f000c3505)⟩

def wave3LRLLLRLLRRList : ℕ → Page :=
  Bits.lookupD (wave3LRLLLRLLRRPage1)
    [wave3LRLLLRLLRRPage0]

def wave3LRLLLRLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002ca13)

theorem wave3LRLLLRLLRR : Covers ![(0x709,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] :=
  cover wave3LRLLLRLLRRList wave3LRLLLRLLRRTree _ (by decide +kernel)

theorem wave3LRLLLRLLR : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] := by
  refine Covers.join 0 0x709 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] 0 0x709 = ![(0x594,0x709),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] 0 0x709 = ![(0x709,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLLRR

theorem wave3LRLLLRLL : Covers ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] := by
  refine Covers.join 3 0x2d69 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] 3 0x2d69 = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x1e46,0x2d69)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] 3 0x2d69 = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x2d69,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLLR


def wave3LRLLLRLRPage0 : Page :=
  ⟨⟨0x22dc,0xe893,0x2f43d,0x1ae1,0x1059,0x8549,0x3250⟩,Move.read,
  (Bits.readTree 6 0x482b85c2e8c350000000c3500271004ccd80d45461a800000061a80138c8001e40493e16b0d42358e2a820000002a82009e141128badf87e3906aaf0000006aaf0510d859f184e00fe02066d100000066d10221108da186a0117bc035a900000035a9000000fc430d3a27f5804c1c0000604c1c0000010e7186a0141510065c000000065c000000008900061a5013c000c35501f000186a502a30030d4503550061a8503fa00c3505)⟩


def wave3LRLLLRLRPage1 : Page :=
  ⟨⟨0x5f8c,0xa181,0x22efb,0x2480,0x14da,0x7886,0x36a2⟩,Move.read,
  (Bits.readTree 6 0x67ed823468bb2e800000bb2e8000004b17c140c85c010000005c01013cb8001e40493e17c50a9b00482e8a990800198a99002af805cf8bd1e875970624d000000624d0348f8579061a803df1c323a400000323a439724295430d4023f520b8e6000000b8e6000000011200493ebac2186a012b94037870000003787000000b71061a804d64c0696000000069600000029d6186a0148ce0088e00000006fc000000008a00061a50140000c35501f500186a5035f0030d4504130061a8504c600c3505)⟩


def wave3LRLLLRLRPage2 : Page :=
  ⟨⟨0x2125,0xf097,0x2961b,0xcbd,0x137f,0xa403,0x2227⟩,Move.read,
  (Bits.readTree 6 0x8b880d8ea186a000000186a004e2009828000000bd7a000000bd7a024110003c80927c2d59782aa4853e400000053e40138802dc5c4f03cfec45f900000045f90157c038617ed70d1350c7de000000c7de04bea0008600493e5a7e30a9e1f0a216ef00000016ef00e0661c5c6179c3e6d81589c000001589c01be40021c00927d674461a30429cc0d0d4000000d0d400000246630d402310c033d000000033d00000013fe186a0143340084900000006b6000000008900061a5013e000c35501f200186a503580030d4504ba0061a85055f00c3505)⟩


def wave3LRLLLRLRPage3 : Page :=
  ⟨⟨0x3bb8,0xaa56,0x1c09f,0xda2,15,0x9a23,0x2534⟩,Move.read,
  (Bits.readTree 7 0x1032e0075c130030000012a32000000e109b630490e0b2b3000000b2b3036b004ee16ea40a3fd1108e00000110880568909e42fbea1e98c198fe00000198fe0c2fc0010e00927cb0f830c181e78c167e200000167e2158c0121e30d40219f609a3e0000009a3e007ee0011000493eb69830d4023f4606fe80000006fe8000001b9030d4024bf00506e000000506e000000011000249eb468186a012710017570000001757000000aa30b26278fa0127800000012780000015c1186a01360f004590000000331000000008900030d5013800061a501ed000c355035500186a504bd0030d4506230061a8506d400c3505)⟩

def wave3LRLLLRLRList : ℕ → Page :=
  Bits.lookupD (wave3LRLLLRLRPage3)
    [wave3LRLLLRLRPage0,
     wave3LRLLLRLRPage1,
     wave3LRLLLRLRPage2]

def wave3LRLLLRLRTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800b284e0000a000e1220001002d694)

theorem wave3LRLLLRLR : Covers ![(0x594,0x87e),(0x5046c,0x5613f),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] :=
  cover wave3LRLLLRLRList wave3LRLLLRLRTree _ (by decide +kernel)

theorem wave3LRLLLRL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] := by
  refine Covers.join 1 0x5046c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] 1 0x5046c = ![(0x594,0x87e),(0x4a79a,0x5046c),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] 1 0x5046c = ![(0x594,0x87e),(0x5046c,0x5613f),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRLR


def wave3LRLLLRRPage0 : Page :=
  ⟨⟨0x55df,0xaa5b,0x2502f,0x370e,0x1bcc,0x58f1,0x4f1b⟩,Move.read,
  (Bits.readTree 6 0x31438000006168800000616880000025b9c0a00a308ca00000308ca09d00000f20249f0b3642a52813d5e2c3d2001002c3d00abe0109b16f850dbe211f4d0000011f4d06e040f68181d9105130f330000000f33006f4b0008800493e59748c35008c390425e800000425e8058d0568461a804941c182880000018288000000022400927d748430d40263e4074de00000074de0000016d88c35009c5600dd18000000dd18000005451850e14be5007d200001007d2000000008700061a5013d000c35501f200186a5035c0030d4504c50061a85057900c3505)⟩

def wave3LRLLLRRList : ℕ → Page := fun _ => wave3LRLLLRRPage0

def wave3LRLLLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LRLLLRR : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2e4a,0x319c),(0x1e46,0x3c8c)] :=
  cover wave3LRLLLRRList wave3LRLLLRRTree _ (by decide +kernel)

theorem wave3LRLLLR : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0x1e46,0x3c8c)] := by
  refine Covers.join 2 0x2e4a ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0x1e46,0x3c8c)] 2 0x2e4a = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x2e4a),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0x1e46,0x3c8c)] 2 0x2e4a = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2e4a,0x319c),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLRR

theorem wave3LRLLL : Covers ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0,0x3c8c)] := by
  refine Covers.join 3 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0,0x1e46)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0,0x3c8c)] 3 0x1e46 = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0x1e46,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLLR


def wave3LRLLRPage0 : Page :=
  ⟨⟨0x5931,0xbc87,0x26de3,0x2f73,0x494e,0x72c0,0x4970⟩,Move.read,
  (Bits.readTree 7 0x2c8400000061a800000061a801388026dcc02b2230d400000030d4009d3e000f20249f0be6454efc234bc5922800000591d41581c26245d2983643c36cac0000036cac2880c3ec8607e43870430188000003018831f5c2f3461a804105c2878c000002878c39b5c0022000927d6708c35008ff0826a880000026a880bc284d3186a012310037ff00000037ff000000008700124f5815186a01227902128000000212800000092230b9424f660212a000000212a000a01ad3186a012480003a300000003a1000000008900030d5013c00061a501f0000c355035600186a504be0030d4505720061a85062500c3505)⟩

def wave3LRLLRList : ℕ → Page := fun _ => wave3LRLLRPage0

def wave3LRLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LRLLR : Covers ![(0x594,0x87e),(0x5613f,0x61ae4),(0x2af8,0x319c),(0,0x3c8c)] :=
  cover wave3LRLLRList wave3LRLLRTree _ (by decide +kernel)

theorem wave3LRLL : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x319c),(0,0x3c8c)] := by
  refine Covers.join 1 0x5613f ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x319c),(0,0x3c8c)] 1 0x5613f = ![(0x594,0x87e),(0x4a79a,0x5613f),(0x2af8,0x319c),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x319c),(0,0x3c8c)] 1 0x5613f = ![(0x594,0x87e),(0x5613f,0x61ae4),(0x2af8,0x319c),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLLR


def wave3LRLRPage0 : Page :=
  ⟨⟨0x348e,0xb5e9,0x28688,0x3d9e,0x1716,0x737e,0x5a19⟩,Move.read,
  (Bits.readTree 4 0x17114000002e838000002e83800000134600311f16e380000016e3804e20000790124f859da152e70c21813e6f0000113e6f078a50b750bbc8883a0072db80000072db858180752c61a7c444dc177a400008177a406818377f186a015b6b016a200000016a2000000008a00186a5013f0030d4501f40061a8502a800c3505)⟩

def wave3LRLRList : ℕ → Page := fun _ => wave3LRLRPage0

def wave3LRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave3LRLR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x319c,0x3840),(0,0x3c8c)] :=
  cover wave3LRLRList wave3LRLRTree _ (by decide +kernel)

theorem wave3LRL : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x3c8c)] := by
  refine Covers.join 2 0x319c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x3c8c)] 2 0x319c = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x319c),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x3c8c)] 2 0x319c = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x319c,0x3840),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRLR


def wave3LRRPage0 : Page :=
  ⟨⟨0xf2ff,0x10f9,0,0x360d,0x2ac9,0x5389,0x34ff⟩,Move.read,
  (Bits.readTree 8 0x15f3205ccd15f32000000a818000001d318bcc2000000bcc2027100004480927c2c2680000033de05be40000005be401388026ac186a00be5913dd40000013dd404e20086045b3e8404e04cd54000004cd5431b80002280124f969d9186a01188b1042b000001042b0eb3f0cfc061a8044b983b844000003b844360d43597186a0117e00b96f000000b96f0742e0008a0027ac50140002ab95e7f061a8045fa421e780000021e78041403e82186a0118d8072040000007204000470008a0021915ff9c61a8047e6819ddc0000019ddc0000020738c3500939502e178000002e178000000045800dbba80a0800f422815680124fac09e186a01303b04a350000004a3500000080a230d402781c06a880000006a88000000011600249ebff00c35009f4300ed90000000ed9000000401f186a013fce00e3c0000000e3c00000080aa30d402807c00dae0000000dae000001eee186a0143250040a000000024300000000890001865014000030d501f700061a502ad000c355041b00186a509160030d450a820061a850b3700c3505)⟩


def wave3LRRPage1 : Page :=
  ⟨⟨0xefec,0x155f,3,0x3d76,0x3a02,0x5460,0x410f⟩,Move.read,
  (Bits.readTree 6 0x2686000001571a000001571a000000bc480000026cb8bb8f800000bb8f827100004480927c2fba80000070dd8bcf2000000bcf2027100709c487943c0c84712c000004712c359e02fcf186a0102711118a000001118a170a30c19461a8046444294a800000294a830f8c3833186a011beb0610d000000610d001770008a001e845014000249f5801c30d4024234095540000009554000001213061a804a51c0d1dc000000d1dc000000022c00493d63d68c01d8988680efa8000000efa80000048e518686137200133a0000000a8f000000008b00061a50142000c35502b000186a504d20030d4505870061a85063b00c3505)⟩


def wave3LRRPage2 : Page :=
  ⟨⟨0xdc0d,0x13a4,89,0x5c62,0x39fa,0x42bd,0x5d06⟩,Move.read,
  (Bits.readTree 5 0x15de000d1715de0000000e100000002b600be01000000be01000000004480927c2e7e80000039ca45ef980bd985ef9813880285314efc10667107d200000107d209a6c0f80861a8048b781ec94000001ec940000032de8c3500989301c3a0000001c3a0000006659186a0153a701e54000000124d000000008b000c355014200186a501f80030d4502ae0061a85036300c3505)⟩


def wave3LRRPage3 : Page :=
  ⟨⟨0x10b03,0x922,0x837,0x5f26,0x44a4,0x4ebc,0x4f91⟩,Move.read,
  (Bits.readTree 4 0x2a2d00216a2a2d000000147fc04b081689d000001689d00b40000790124f85fc900ad2860618c350000000c350028aa8583630d401f6d620782000002078200a761fd78c3500913b8465d800000465d80a0f05d07186a013dd30413400000027c8000000008b00186a501410030d4501f70061a8502ac00c3505)⟩


def wave3LRRPage4 : Page :=
  ⟨⟨0xf758,0x1b17,0,0x4366,0x74a1,0x5cff,0x4a5e⟩,Move.read,
  (Bits.readTree 6 0x24d40000005771c000005771c000002616032d00bb54000000bb54027468003b80927c2dca8256702da8c5ac50000005ac50138f43fba2846c1c08025688000002568811992113e8bc3e087eb84ab08000004ab0868ab85f9030d40241b808f480000008f48000001a008c3500985e817fc80000017fc800000508a186a0134580123b0000000a9b000000008b00061a50141000c35501f700186a502ad0030d4503620061a85041700c3505)⟩


def wave3LRRPage5 : Page :=
  ⟨⟨0xbf16,0xcd4,0x4c1,0x6fe0,0x2fb8,0x4600,0x67fc⟩,Move.read,
  (Bits.readTree 4 0x1fe54000001f78a0000014a6b0451c10b840000010b8400000000790124f85e8601dac868410a16a000000a16a0285405b062ef981dd8416acc0000016acc0000011e7861a80473981b048000001b048066783f81186a013f9601f3a0000001f3a000000008a00186a501410030d4501f70061a8502ac00c3505)⟩

def wave3LRRList : ℕ → Page :=
  Bits.lookupD (wave3LRRPage5)
    [wave3LRRPage0,
     wave3LRRPage1,
     wave3LRRPage2,
     wave3LRRPage3,
     wave3LRRPage4]

def wave3LRRTree : Tree 4 :=
  (Bits.readTree 5 0xa1030820000105046c20032002e4a30064005ad24009605613f200c900319c3)

theorem wave3LRR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0x3c8c,0x7918)] :=
  cover wave3LRRList wave3LRRTree _ (by decide +kernel)

theorem wave3LR : Covers ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x7918)] := by
  refine Covers.join 3 0x3c8c ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x3c8c)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRL
  · rw [show Tree.upper ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x7918)] 3 0x3c8c = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0x3c8c,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LRR

theorem wave3L : Covers ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0x7918)] := by
  refine Covers.join 1 0x4a79a ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0x7918)] 1 0x4a79a = ![(0x594,0x87e),(0x33450,0x4a79a),(0x2af8,0x3840),(0,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LL
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0x7918)] 1 0x4a79a = ![(0x594,0x87e),(0x4a79a,0x61ae4),(0x2af8,0x3840),(0,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3LR


def wave3RPage0 : Page :=
  ⟨⟨0xdf24,114,0x1030,0x92e0,389,0x8146,0x5303⟩,Move.read,
  (Bits.readTree 4 0x1642709bfe164270000008668000001ca60bc4d0739a0bc4d000000004480927c2f080000002b6185026c000005026c057842c2e8c350079b006a1b0000006a1b02a950656002bdd11ce205182000000518200f4808a5c1617e1478b01cc80000001142000000008c00186a501430030d4501fa0061a8502af00c3505)⟩

def wave3RList : ℕ → Page := fun _ => wave3RPage0

def wave3RTree : Tree 4 :=
  (.leaf 0)

theorem wave3R : Covers ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0x7918,0xf230)] :=
  cover wave3RList wave3RTree _ (by decide +kernel)

theorem wave3 : Covers ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0xf230)] := by
  refine Covers.join 3 0x7918 ?_ ?_
  · rw [show Tree.lower ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0xf230)] 3 0x7918 = ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0x7918)] by
      funext i; fin_cases i <;> rfl]
    exact wave3L
  · rw [show Tree.upper ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0,0xf230)] 3 0x7918 = ![(0x594,0x87e),(0x33450,0x61ae4),(0x2af8,0x3840),(0x7918,0xf230)] by
      funext i; fin_cases i <;> rfl]
    exact wave3R

theorem reach {a z T : ℝ} (ld : 0.01428 ≤ δ) (ud : δ ≤ 0.02174)
    (la : 1.35 ≤ a) (ua : a ≤ 4.001) (lz : 0.05 ≤ z) (uz : z ≤ 0.144)
    (nt : 0 ≤ T) (ut : T ≤ 0.62) :
    Ready δ a z T := by
  rcases le_total a 2.1 with l|l
  · refine wave0 ![δ,a,z,T] ?_
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  rcases le_total z 0.078 with m|m
  · refine wave1 ![δ,a,z,T] ?_
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  rcases le_total z 0.11 with n|n
  · refine wave2 ![δ,a,z,T] ?_
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  refine wave3 ![δ,a,z,T] ?_
  intro i
  fin_cases i <;> norm_num <;> constructor <;> linarith

end Bay.Reef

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

namespace Bay.Lagoon
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)


def sage0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 100000)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 64 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 10000000000)
  let a23 := a22.bump b 64
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := a15.times (IntWord.const 100000)
  let a27 := a26.bump b 64
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 256 (B 0).1 (B 0).2
  let a30 := a6.bump b 256
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 16
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 100000)
  let a37 := a36.bump b 64
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 10000000000)
  let a43 := a42.bump b 64
  let a44 := a43.bump b 16
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 100000000000000000000)
  let a48 := a47.bump b 256
  let a49 := a48.bump b 64
  let a50 := a49.bump b 16
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 24999
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 10000000000)
  let a57 := a56.bump b 64
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 10000000000)
  let a61 := a60.bump b 256
  let a62 := a61.bump b 64
  let a63 := a62.bump b 16
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 10000000000)
  let a78 := a77.bump b 64
  let a79 := a78.bump b 16
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (IntWord.const 100000)
  let a83 := a82.bump b 64
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := IntWord.const 261
  let a89 := IntWord.const 13
  let a90 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a91 := a89.times a90
  let a92 := a88.times (IntWord.const 3200)
  let a93 := a92.bump b 4
  let a94 := a93.minus a91
  let a95 := a87.times a94
  let a96 := a85.bump b 4
  let a97 := a95.times (IntWord.const 1250000000)
  let a98 := a97.bump b 64
  let a99 := a98.bump b 64
  let a100 := a99.bump b 16
  let a101 := a96.plus a100
  let a102 := a68.times a101
  let a103 := a64.times (IntWord.const 200000)
  let a104 := a103.bump b 4
  let a105 := a102.bump b 256
  let a106 := a104.minus a105
  let a107 := IntWord.const gM
  let a108 := a107.times a3
  let a109 := a1.times (IntWord.const 100000)
  let a110 := a109.bump b 4
  let a111 := a110.plus a90
  let a112 := IntWord.const 14
  let a113 := a112.times a15
  let a114 := a111.times (IntWord.const 5)
  let a115 := a114.bump b 16
  let a116 := a113.bump b 4
  let a117 := a115.plus a116
  let a118 := a29.times a117
  let a119 := a108.times a118
  let a120 := a119.times a90
  let a121 := a106.bump b 4
  let a122 := a120.times (IntWord.const 400000000000000)
  let a123 := a122.bump b 64
  let a124 := a123.bump b 64
  let a125 := a124.bump b 16
  let a126 := a121.minus a125
  let a127 := IntWord.const gH
  let a128 := a127.times a3
  let a129 := IntWord.const 186
  let a130 := IntWord.const 639
  let a131 := a130.times a90
  let a132 := a129.times (IntWord.const 400000)
  let a133 := a132.bump b 4
  let a134 := a133.minus a131
  let a135 := IntWord.const 27
  let a136 := a135.times a90
  let a137 := a136.times a90
  let a138 := a134.times (IntWord.const 10000)
  let a139 := a138.bump b 4
  let a140 := a139.minus a137
  let a141 := IntWord.const 13
  let a142 := a141.times a90
  let a143 := a142.times a90
  let a144 := a143.times a90
  let a145 := a140.times (IntWord.const 20000)
  let a146 := a145.bump b 4
  let a147 := a146.minus a144
  let a148 := a15.times a147
  let a149 := a94.times (IntWord.const 250000000000000)
  let a150 := a149.bump b 16
  let a151 := a150.bump b 4
  let a152 := a151.bump b 4
  let a153 := a152.minus a148
  let a154 := a128.times a153
  let a155 := a126.bump b 4
  let a156 := a154.times (IntWord.const 10000000000)
  let a157 := a156.bump b 256
  let a158 := a157.bump b 64
  let a159 := a158.bump b 64
  let a160 := a159.bump b 16
  let a161 := a155.minus a160
  let a162 := IntWord.const rX
  let a163 := a162.times a3
  let a164 := a33.times a163
  let a165 := a31.times a38
  let a166 := a165.bump b 1
  let a167 := a11.times (IntWord.const 10000000000)
  let a168 := a167.bump b 256
  let a169 := a168.bump b 64
  let a170 := a169.bump b 16
  let a171 := a166.minus a170
  let a172 := a1.times a171
  let a173 := a29.times a17
  let a174 := a31.times (IntWord.const 10000000000)
  let a175 := a174.bump b 64
  let a176 := a175.bump b 16
  let a177 := a176.plus a173
  let a178 := a177.times a163
  let a179 := a172.times (IntWord.const 100000)
  let a180 := a178.bump b 1
  let a181 := a179.minus a180
  let a182 := a164.times a181
  let a183 := IntWord.const rY
  let a184 := a183.times a3
  let a185 := a41.times a184
  let a186 := a17.times a65
  let a187 := a31.times (IntWord.const 200000)
  let a188 := a187.bump b 64
  let a189 := a188.bump b 16
  let a190 := a186.bump b 256
  let a191 := a189.minus a190
  let a192 := a191.bump b 1
  let a193 := a11.times (IntWord.const 200000)
  let a194 := a193.bump b 256
  let a195 := a194.bump b 64
  let a196 := a195.bump b 16
  let a197 := a192.minus a196
  let a198 := a185.times a197
  let a199 := a198.times (IntWord.const 5000000000)
  let a200 := a182.plus a199
  let a201 := a1.times a33
  let a202 := a201.times a163
  let a203 := a202.plus a185
  let a204 := a80.bump b 1
  let a205 := a11.times (IntWord.const 100000)
  let a206 := a205.bump b 64
  let a207 := a206.bump b 16
  let a208 := a204.minus a207
  let a209 := a74.times a208
  let a210 := a71.times (IntWord.const 100000)
  let a211 := a210.bump b 64
  let a212 := a211.bump b 1
  let a213 := a212.plus a209
  let a214 := a203.times a213
  let a215 := a214.times (IntWord.const 100000)
  let a216 := a215.bump b 256
  let a217 := a200.plus a216
  let a218 := a17.times a217
  let a219 := IntWord.const rI
  let a220 := a219.times a3
  let a221 := a220.times a11
  let a222 := a80.minus a27
  let a223 := a222.bump b 1
  let a224 := a223.minus a207
  let a225 := a221.times a224
  let a226 := a218.bump b 1
  let a227 := a225.times (IntWord.const 100000000000000000000)
  let a228 := a227.bump b 256
  let a229 := a228.bump b 64
  let a230 := a229.bump b 16
  let a231 := a226.plus a230
  let a232 := a161.times (IntWord.const 50000)
  let a233 := a232.bump b 1
  let a234 := a233.bump b 1
  let a235 := a231.bump b 4
  let a236 := a235.bump b 4
  let a237 := a236.bump b 4
  let a238 := a234.plus a237
  let a239 := a25.times a238
  let a240 := IntWord.const rP
  let a241 := a240.times a3
  let a242 := a6.minus a241
  let a243 := IntWord.const 75001
  let a244 := IntWord.const rO
  let a245 := a244.times a3
  let a246 := a54.times a245
  let a247 := a243.times (IntWord.const 100000)
  let a248 := a247.plus a246
  let a249 := a242.times a248
  let a250 := a249.times a25
  let a251 := a241.times a21
  let a252 := a251.times (IntWord.const 10000000000)
  let a253 := a250.plus a252
  let a254 := a17.times a253
  let a255 := a254.times (IntWord.const 1000000000000000)
  let a256 := a255.bump b 256
  let a257 := a256.bump b 64
  let a258 := a257.bump b 16
  let a259 := a258.bump b 4
  let a260 := a259.bump b 4
  let a261 := a260.bump b 4
  let a262 := a261.bump b 1
  let a263 := a262.bump b 1
  let a264 := a239.minus a263
  IntWord.pass b 512 a264

lemma sage0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 100000 (sage0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.044-1.625*u 3))-↑(gM)*0.00001*(u 0*(2+u 3+2.8*u 2))*u 3-↑(gH)*0.00001*(1.044-1.625*u 3-u 2*(7.44-6.39*u 3-2.7*u 3*u 3-6.5*u 3*u 3*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![256,64,16,4,1]
  let b := 249
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := p15.scale 100000
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 100000
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 10000000000
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 100000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 10000000000
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 10000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 10000000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 100000
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p90 := hr 3
  have p91 := p89.mul p90
  have p92 := p88.scale 3200
  have p93 := p92.lift 3
  have p94 := p93.sub p91 (by decide +kernel)
  have p95 := p87.mul p94
  have p96 := p85.lift 3
  have p97 := p95.scale 1250000000
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 2
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p68.mul p101
  have p103 := p64.scale 200000
  have p104 := p103.lift 3
  have p105 := p102.lift 0
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p108 := p107.mul p3
  have p109 := p1.scale 100000
  have p110 := p109.lift 3
  have p111 := p110.add p90 (by decide +kernel)
  have p112 := QR.atom (x:=t) (s:=s) (b:=b) 14 5 2.8 (by norm_num)
  have p113 := p112.mul p15
  have p114 := p111.scale 5
  have p115 := p114.lift 2
  have p116 := p113.lift 3
  have p117 := p115.add p116 (by decide +kernel)
  have p118 := p29.mul p117
  have p119 := p108.mul p118
  have p120 := p119.mul p90
  have p121 := p106.lift 3
  have p122 := p120.scale 400000000000000
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p121.sub p125 (by decide +kernel)
  have p127 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p128 := p127.mul p3
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p131 := p130.mul p90
  have p132 := p129.scale 400000
  have p133 := p132.lift 3
  have p134 := p133.sub p131 (by decide +kernel)
  have p135 := QR.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p136 := p135.mul p90
  have p137 := p136.mul p90
  have p138 := p134.scale 10000
  have p139 := p138.lift 3
  have p140 := p139.sub p137 (by decide +kernel)
  have p141 := QR.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p142 := p141.mul p90
  have p143 := p142.mul p90
  have p144 := p143.mul p90
  have p145 := p140.scale 20000
  have p146 := p145.lift 3
  have p147 := p146.sub p144 (by decide +kernel)
  have p148 := p15.mul p147
  have p149 := p94.scale 250000000000000
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p151.lift 3
  have p153 := p152.sub p148 (by decide +kernel)
  have p154 := p128.mul p153
  have p155 := p126.lift 3
  have p156 := p154.scale 10000000000
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 2
  have p161 := p155.sub p160 (by decide +kernel)
  have p162 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p163 := p162.mul p3
  have p164 := p33.mul p163
  have p165 := p31.mul p38
  have p166 := p165.lift 4
  have p167 := p11.scale 10000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 1
  have p170 := p169.lift 2
  have p171 := p166.sub p170 (by decide +kernel)
  have p172 := p1.mul p171
  have p173 := p29.mul p17
  have p174 := p31.scale 10000000000
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.add p173 (by decide +kernel)
  have p178 := p177.mul p163
  have p179 := p172.scale 100000
  have p180 := p178.lift 4
  have p181 := p179.sub p180 (by decide +kernel)
  have p182 := p164.mul p181
  have p183 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p184 := p183.mul p3
  have p185 := p41.mul p184
  have p186 := p17.mul p65
  have p187 := p31.scale 200000
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p186.lift 0
  have p191 := p189.sub p190 (by decide +kernel)
  have p192 := p191.lift 4
  have p193 := p11.scale 200000
  have p194 := p193.lift 0
  have p195 := p194.lift 1
  have p196 := p195.lift 2
  have p197 := p192.sub p196 (by decide +kernel)
  have p198 := p185.mul p197
  have p199 := p198.scale 5000000000
  have p200 := p182.add p199 (by decide +kernel)
  have p201 := p1.mul p33
  have p202 := p201.mul p163
  have p203 := p202.add p185 (by decide +kernel)
  have p204 := p80.lift 4
  have p205 := p11.scale 100000
  have p206 := p205.lift 1
  have p207 := p206.lift 2
  have p208 := p204.sub p207 (by decide +kernel)
  have p209 := p74.mul p208
  have p210 := p71.scale 100000
  have p211 := p210.lift 1
  have p212 := p211.lift 4
  have p213 := p212.add p209 (by decide +kernel)
  have p214 := p203.mul p213
  have p215 := p214.scale 100000
  have p216 := p215.lift 0
  have p217 := p200.add p216 (by decide +kernel)
  have p218 := p17.mul p217
  have p219 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p220 := p219.mul p3
  have p221 := p220.mul p11
  have p222 := p80.sub p27 (by decide +kernel)
  have p223 := p222.lift 4
  have p224 := p223.sub p207 (by decide +kernel)
  have p225 := p221.mul p224
  have p226 := p218.lift 4
  have p227 := p225.scale 100000000000000000000
  have p228 := p227.lift 0
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p226.add p230 (by decide +kernel)
  have p232 := p161.scale 50000
  have p233 := p232.lift 4
  have p234 := p233.lift 4
  have p235 := p231.lift 3
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p234.add p237 (by decide +kernel)
  have p239 := p25.mul p238
  have p240 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p241 := p240.mul p3
  have p242 := p6.sub p241 (by decide +kernel)
  have p243 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p244 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p245 := p244.mul p3
  have p246 := p54.mul p245
  have p247 := p243.scale 100000
  have p248 := p247.add p246 (by decide +kernel)
  have p249 := p242.mul p248
  have p250 := p249.mul p25
  have p251 := p241.mul p21
  have p252 := p251.scale 10000000000
  have p253 := p250.add p252 (by decide +kernel)
  have p254 := p17.mul p253
  have p255 := p254.scale 1000000000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 3
  have p260 := p259.lift 3
  have p261 := p260.lift 3
  have p262 := p261.lift 4
  have p263 := p262.lift 4
  have p264 := p239.sub p263 (by decide +kernel)
  refine p264.yes (m:=512) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=256) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 100000)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 64 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 10000000000)
  let a23 := a22.bump b 64
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := a15.times (IntWord.const 100000)
  let a27 := a26.bump b 64
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 256 (B 0).1 (B 0).2
  let a30 := a6.bump b 256
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 16
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 100000)
  let a37 := a36.bump b 64
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 10000000000)
  let a43 := a42.bump b 64
  let a44 := a43.bump b 16
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 100000000000000000000)
  let a48 := a47.bump b 256
  let a49 := a48.bump b 64
  let a50 := a49.bump b 16
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 24999
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 10000000000)
  let a57 := a56.bump b 64
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 10000000000)
  let a61 := a60.bump b 256
  let a62 := a61.bump b 64
  let a63 := a62.bump b 16
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 10000000000)
  let a78 := a77.bump b 64
  let a79 := a78.bump b 16
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (IntWord.const 100000)
  let a83 := a82.bump b 64
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := IntWord.const 261
  let a89 := IntWord.const 13
  let a90 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a91 := a89.times a90
  let a92 := a88.times (IntWord.const 3200)
  let a93 := a92.bump b 4
  let a94 := a93.minus a91
  let a95 := a87.times a94
  let a96 := a85.bump b 4
  let a97 := a95.times (IntWord.const 1250000000)
  let a98 := a97.bump b 64
  let a99 := a98.bump b 64
  let a100 := a99.bump b 16
  let a101 := a96.plus a100
  let a102 := a68.times a101
  let a103 := a64.times (IntWord.const 200000)
  let a104 := a103.bump b 4
  let a105 := a102.bump b 256
  let a106 := a104.minus a105
  let a107 := IntWord.const gM
  let a108 := a107.times a3
  let a109 := a1.times (IntWord.const 100000)
  let a110 := a109.bump b 4
  let a111 := a110.plus a90
  let a112 := IntWord.const 14
  let a113 := a112.times a15
  let a114 := a111.times (IntWord.const 5)
  let a115 := a114.bump b 16
  let a116 := a113.bump b 4
  let a117 := a115.plus a116
  let a118 := a29.times a117
  let a119 := a108.times a118
  let a120 := a119.times a90
  let a121 := a106.bump b 4
  let a122 := a120.times (IntWord.const 400000000000000)
  let a123 := a122.bump b 64
  let a124 := a123.bump b 64
  let a125 := a124.bump b 16
  let a126 := a121.minus a125
  let a127 := IntWord.const gH
  let a128 := a127.times a3
  let a129 := IntWord.const 186
  let a130 := IntWord.const 639
  let a131 := a130.times a90
  let a132 := a129.times (IntWord.const 400000)
  let a133 := a132.bump b 4
  let a134 := a133.minus a131
  let a135 := IntWord.const 27
  let a136 := a135.times a90
  let a137 := a136.times a90
  let a138 := a134.times (IntWord.const 10000)
  let a139 := a138.bump b 4
  let a140 := a139.minus a137
  let a141 := IntWord.const 13
  let a142 := a141.times a90
  let a143 := a142.times a90
  let a144 := a143.times a90
  let a145 := a140.times (IntWord.const 20000)
  let a146 := a145.bump b 4
  let a147 := a146.minus a144
  let a148 := a15.times a147
  let a149 := a94.times (IntWord.const 250000000000000)
  let a150 := a149.bump b 16
  let a151 := a150.bump b 4
  let a152 := a151.bump b 4
  let a153 := a152.minus a148
  let a154 := a128.times a153
  let a155 := a126.bump b 4
  let a156 := a154.times (IntWord.const 10000000000)
  let a157 := a156.bump b 256
  let a158 := a157.bump b 64
  let a159 := a158.bump b 64
  let a160 := a159.bump b 16
  let a161 := a155.minus a160
  let a162 := IntWord.const rX
  let a163 := a162.times a3
  let a164 := a33.times a163
  let a165 := a31.times a38
  let a166 := a165.bump b 1
  let a167 := a11.times (IntWord.const 10000000000)
  let a168 := a167.bump b 256
  let a169 := a168.bump b 64
  let a170 := a169.bump b 16
  let a171 := a166.minus a170
  let a172 := a1.times a171
  let a173 := a29.times a17
  let a174 := a31.times (IntWord.const 10000000000)
  let a175 := a174.bump b 64
  let a176 := a175.bump b 16
  let a177 := a176.plus a173
  let a178 := a177.times a163
  let a179 := a172.times (IntWord.const 100000)
  let a180 := a178.bump b 1
  let a181 := a179.minus a180
  let a182 := a164.times a181
  let a183 := IntWord.const rY
  let a184 := a183.times a3
  let a185 := a41.times a184
  let a186 := a17.times a65
  let a187 := a31.times (IntWord.const 200000)
  let a188 := a187.bump b 64
  let a189 := a188.bump b 16
  let a190 := a186.bump b 256
  let a191 := a189.minus a190
  let a192 := a191.bump b 1
  let a193 := a11.times (IntWord.const 200000)
  let a194 := a193.bump b 256
  let a195 := a194.bump b 64
  let a196 := a195.bump b 16
  let a197 := a192.minus a196
  let a198 := a185.times a197
  let a199 := a198.times (IntWord.const 5000000000)
  let a200 := a182.plus a199
  let a201 := a1.times a33
  let a202 := a201.times a163
  let a203 := a202.plus a185
  let a204 := a80.bump b 1
  let a205 := a11.times (IntWord.const 100000)
  let a206 := a205.bump b 64
  let a207 := a206.bump b 16
  let a208 := a204.minus a207
  let a209 := a74.times a208
  let a210 := a71.times (IntWord.const 100000)
  let a211 := a210.bump b 64
  let a212 := a211.bump b 1
  let a213 := a212.plus a209
  let a214 := a203.times a213
  let a215 := a214.times (IntWord.const 100000)
  let a216 := a215.bump b 256
  let a217 := a200.plus a216
  let a218 := a17.times a217
  let a219 := IntWord.const rI
  let a220 := a219.times a3
  let a221 := a220.times a11
  let a222 := a80.minus a27
  let a223 := a222.bump b 1
  let a224 := a223.minus a207
  let a225 := a221.times a224
  let a226 := a218.bump b 1
  let a227 := a225.times (IntWord.const 100000000000000000000)
  let a228 := a227.bump b 256
  let a229 := a228.bump b 64
  let a230 := a229.bump b 16
  let a231 := a226.plus a230
  let a232 := a161.times (IntWord.const 50000)
  let a233 := a232.bump b 1
  let a234 := a233.bump b 1
  let a235 := a231.bump b 4
  let a236 := a235.bump b 4
  let a237 := a236.bump b 4
  let a238 := a234.plus a237
  let a239 := a10.plus a108
  let a240 := a239.times a118
  let a241 := a33.times a29
  let a242 := a1.times a38
  let a243 := a242.bump b 4
  let a244 := a90.times (IntWord.const 100000)
  let a245 := a244.bump b 64
  let a246 := a245.bump b 16
  let a247 := a243.plus a246
  let a248 := a1.times a17
  let a249 := a248.times a163
  let a250 := a247.times (IntWord.const 100000)
  let a251 := a249.bump b 4
  let a252 := a250.plus a251
  let a253 := a241.times a252
  let a254 := a240.times (IntWord.const 2000000000)
  let a255 := a254.bump b 64
  let a256 := a255.minus a253
  let a257 := a38.bump b 256
  let a258 := a31.times (IntWord.const 100000)
  let a259 := a258.bump b 64
  let a260 := a259.bump b 16
  let a261 := a257.minus a260
  let a262 := a90.times a65
  let a263 := a261.bump b 4
  let a264 := a262.times (IntWord.const 50000)
  let a265 := a264.bump b 256
  let a266 := a265.bump b 64
  let a267 := a266.bump b 16
  let a268 := a263.plus a267
  let a269 := a17.times a184
  let a270 := a268.times (IntWord.const 100000)
  let a271 := a269.bump b 256
  let a272 := a271.bump b 4
  let a273 := a270.plus a272
  let a274 := a41.times a273
  let a275 := a274.times (IntWord.const 100000)
  let a276 := a256.minus a275
  let a277 := a276.times a90
  let a278 := a277.times (IntWord.const 10000000000)
  let a279 := a278.bump b 64
  let a280 := a279.bump b 16
  let a281 := a280.bump b 4
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a238.plus a283
  let a285 := a25.times a284
  let a286 := IntWord.const rP
  let a287 := a286.times a3
  let a288 := a6.minus a287
  let a289 := IntWord.const 75001
  let a290 := IntWord.const rO
  let a291 := a290.times a3
  let a292 := a54.times a291
  let a293 := a289.times (IntWord.const 100000)
  let a294 := a293.plus a292
  let a295 := a288.times a294
  let a296 := a295.times a25
  let a297 := a287.times a21
  let a298 := a297.times (IntWord.const 10000000000)
  let a299 := a296.plus a298
  let a300 := a17.times a299
  let a301 := a287.times a10
  let a302 := a301.times a17
  let a303 := a302.times a118
  let a304 := a303.times a90
  let a305 := a300.bump b 256
  let a306 := a305.bump b 4
  let a307 := a306.bump b 4
  let a308 := a304.times (IntWord.const 2000000000)
  let a309 := a308.bump b 64
  let a310 := a309.bump b 1
  let a311 := a307.plus a310
  let a312 := a311.times (IntWord.const 1000000000000000)
  let a313 := a312.bump b 64
  let a314 := a313.bump b 16
  let a315 := a314.bump b 4
  let a316 := a315.bump b 1
  let a317 := a316.bump b 1
  let a318 := a285.minus a317
  IntWord.pass b 512 a318

lemma sage1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 100000 (sage1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.044-1.625*u 3))-↑(gM)*0.00001*(u 0*(2+u 3+2.8*u 2))*u 3-↑(gH)*0.00001*(1.044-1.625*u 3-u 2*(7.44-6.39*u 3-2.7*u 3*u 3-6.5*u 3*u 3*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2+u 3+2.8*u 2))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2+u 3+2.8*u 2))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![256,64,16,4,1]
  let b := 249
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := p15.scale 100000
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 100000
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 10000000000
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 100000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 10000000000
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 10000000000
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 10000000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 100000
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p90 := hr 3
  have p91 := p89.mul p90
  have p92 := p88.scale 3200
  have p93 := p92.lift 3
  have p94 := p93.sub p91 (by decide +kernel)
  have p95 := p87.mul p94
  have p96 := p85.lift 3
  have p97 := p95.scale 1250000000
  have p98 := p97.lift 1
  have p99 := p98.lift 1
  have p100 := p99.lift 2
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p68.mul p101
  have p103 := p64.scale 200000
  have p104 := p103.lift 3
  have p105 := p102.lift 0
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p108 := p107.mul p3
  have p109 := p1.scale 100000
  have p110 := p109.lift 3
  have p111 := p110.add p90 (by decide +kernel)
  have p112 := QR.atom (x:=t) (s:=s) (b:=b) 14 5 2.8 (by norm_num)
  have p113 := p112.mul p15
  have p114 := p111.scale 5
  have p115 := p114.lift 2
  have p116 := p113.lift 3
  have p117 := p115.add p116 (by decide +kernel)
  have p118 := p29.mul p117
  have p119 := p108.mul p118
  have p120 := p119.mul p90
  have p121 := p106.lift 3
  have p122 := p120.scale 400000000000000
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p121.sub p125 (by decide +kernel)
  have p127 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p128 := p127.mul p3
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p131 := p130.mul p90
  have p132 := p129.scale 400000
  have p133 := p132.lift 3
  have p134 := p133.sub p131 (by decide +kernel)
  have p135 := QR.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p136 := p135.mul p90
  have p137 := p136.mul p90
  have p138 := p134.scale 10000
  have p139 := p138.lift 3
  have p140 := p139.sub p137 (by decide +kernel)
  have p141 := QR.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p142 := p141.mul p90
  have p143 := p142.mul p90
  have p144 := p143.mul p90
  have p145 := p140.scale 20000
  have p146 := p145.lift 3
  have p147 := p146.sub p144 (by decide +kernel)
  have p148 := p15.mul p147
  have p149 := p94.scale 250000000000000
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p151.lift 3
  have p153 := p152.sub p148 (by decide +kernel)
  have p154 := p128.mul p153
  have p155 := p126.lift 3
  have p156 := p154.scale 10000000000
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 2
  have p161 := p155.sub p160 (by decide +kernel)
  have p162 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p163 := p162.mul p3
  have p164 := p33.mul p163
  have p165 := p31.mul p38
  have p166 := p165.lift 4
  have p167 := p11.scale 10000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 1
  have p170 := p169.lift 2
  have p171 := p166.sub p170 (by decide +kernel)
  have p172 := p1.mul p171
  have p173 := p29.mul p17
  have p174 := p31.scale 10000000000
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.add p173 (by decide +kernel)
  have p178 := p177.mul p163
  have p179 := p172.scale 100000
  have p180 := p178.lift 4
  have p181 := p179.sub p180 (by decide +kernel)
  have p182 := p164.mul p181
  have p183 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p184 := p183.mul p3
  have p185 := p41.mul p184
  have p186 := p17.mul p65
  have p187 := p31.scale 200000
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p186.lift 0
  have p191 := p189.sub p190 (by decide +kernel)
  have p192 := p191.lift 4
  have p193 := p11.scale 200000
  have p194 := p193.lift 0
  have p195 := p194.lift 1
  have p196 := p195.lift 2
  have p197 := p192.sub p196 (by decide +kernel)
  have p198 := p185.mul p197
  have p199 := p198.scale 5000000000
  have p200 := p182.add p199 (by decide +kernel)
  have p201 := p1.mul p33
  have p202 := p201.mul p163
  have p203 := p202.add p185 (by decide +kernel)
  have p204 := p80.lift 4
  have p205 := p11.scale 100000
  have p206 := p205.lift 1
  have p207 := p206.lift 2
  have p208 := p204.sub p207 (by decide +kernel)
  have p209 := p74.mul p208
  have p210 := p71.scale 100000
  have p211 := p210.lift 1
  have p212 := p211.lift 4
  have p213 := p212.add p209 (by decide +kernel)
  have p214 := p203.mul p213
  have p215 := p214.scale 100000
  have p216 := p215.lift 0
  have p217 := p200.add p216 (by decide +kernel)
  have p218 := p17.mul p217
  have p219 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p220 := p219.mul p3
  have p221 := p220.mul p11
  have p222 := p80.sub p27 (by decide +kernel)
  have p223 := p222.lift 4
  have p224 := p223.sub p207 (by decide +kernel)
  have p225 := p221.mul p224
  have p226 := p218.lift 4
  have p227 := p225.scale 100000000000000000000
  have p228 := p227.lift 0
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p226.add p230 (by decide +kernel)
  have p232 := p161.scale 50000
  have p233 := p232.lift 4
  have p234 := p233.lift 4
  have p235 := p231.lift 3
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p234.add p237 (by decide +kernel)
  have p239 := p10.add p108 (by decide +kernel)
  have p240 := p239.mul p118
  have p241 := p33.mul p29
  have p242 := p1.mul p38
  have p243 := p242.lift 3
  have p244 := p90.scale 100000
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p243.add p246 (by decide +kernel)
  have p248 := p1.mul p17
  have p249 := p248.mul p163
  have p250 := p247.scale 100000
  have p251 := p249.lift 3
  have p252 := p250.add p251 (by decide +kernel)
  have p253 := p241.mul p252
  have p254 := p240.scale 2000000000
  have p255 := p254.lift 1
  have p256 := p255.sub p253 (by decide +kernel)
  have p257 := p38.lift 0
  have p258 := p31.scale 100000
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p257.sub p260 (by decide +kernel)
  have p262 := p90.mul p65
  have p263 := p261.lift 3
  have p264 := p262.scale 50000
  have p265 := p264.lift 0
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p263.add p267 (by decide +kernel)
  have p269 := p17.mul p184
  have p270 := p268.scale 100000
  have p271 := p269.lift 0
  have p272 := p271.lift 3
  have p273 := p270.add p272 (by decide +kernel)
  have p274 := p41.mul p273
  have p275 := p274.scale 100000
  have p276 := p256.sub p275 (by decide +kernel)
  have p277 := p276.mul p90
  have p278 := p277.scale 10000000000
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p280.lift 3
  have p282 := p281.lift 4
  have p283 := p282.lift 4
  have p284 := p238.add p283 (by decide +kernel)
  have p285 := p25.mul p284
  have p286 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p287 := p286.mul p3
  have p288 := p6.sub p287 (by decide +kernel)
  have p289 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p290 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p291 := p290.mul p3
  have p292 := p54.mul p291
  have p293 := p289.scale 100000
  have p294 := p293.add p292 (by decide +kernel)
  have p295 := p288.mul p294
  have p296 := p295.mul p25
  have p297 := p287.mul p21
  have p298 := p297.scale 10000000000
  have p299 := p296.add p298 (by decide +kernel)
  have p300 := p17.mul p299
  have p301 := p287.mul p10
  have p302 := p301.mul p17
  have p303 := p302.mul p118
  have p304 := p303.mul p90
  have p305 := p300.lift 0
  have p306 := p305.lift 3
  have p307 := p306.lift 3
  have p308 := p304.scale 2000000000
  have p309 := p308.lift 1
  have p310 := p309.lift 4
  have p311 := p307.add p310 (by decide +kernel)
  have p312 := p311.scale 1000000000000000
  have p313 := p312.lift 1
  have p314 := p313.lift 2
  have p315 := p314.lift 3
  have p316 := p315.lift 4
  have p317 := p316.lift 4
  have p318 := p285.sub p317 (by decide +kernel)
  refine p318.yes (m:=512) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=256) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 169
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 100000)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 10000000000)
  let a23 := a22.bump b 12
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := IntWord.aff b 24 (B 0).1 (B 0).2
  let a30 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a31 := a1.times (IntWord.const 100000)
  let a32 := a31.bump b 2
  let a33 := a32.plus a30
  let a34 := IntWord.const 14
  let a35 := a34.times a15
  let a36 := a33.times (IntWord.const 5)
  let a37 := a36.bump b 4
  let a38 := a35.bump b 2
  let a39 := a37.plus a38
  let a40 := a29.times a39
  let a41 := a28.times a40
  let a42 := IntWord.const gS
  let a43 := a42.times a3
  let a44 := IntWord.const rX
  let a45 := a44.times a3
  let a46 := a43.times a45
  let a47 := a46.times a29
  let a48 := a6.bump b 4
  let a49 := a48.plus a15
  let a50 := a1.times a49
  let a51 := a50.bump b 2
  let a52 := a30.bump b 4
  let a53 := a51.plus a52
  let a54 := a47.times a53
  let a55 := a41.times (IntWord.const 20000)
  let a56 := a55.minus a54
  let a57 := IntWord.const gB
  let a58 := a57.times a3
  let a59 := IntWord.const rY
  let a60 := a59.times a3
  let a61 := a58.times a60
  let a62 := a15.bump b 24
  let a63 := a29.bump b 4
  let a64 := a62.plus a63
  let a65 := IntWord.const 1
  let a66 := a30.times a65
  let a67 := a64.times (IntWord.const 2)
  let a68 := a67.bump b 2
  let a69 := a66.bump b 24
  let a70 := a69.bump b 4
  let a71 := a68.plus a70
  let a72 := a61.times a71
  let a73 := a72.times (IntWord.const 50000)
  let a74 := a56.minus a73
  let a75 := a25.times a74
  let a76 := IntWord.const rP
  let a77 := a76.times a3
  let a78 := a6.minus a77
  let a79 := IntWord.const rO
  let a80 := a79.times a3
  let a81 := a65.times a80
  let a82 := a65.times (IntWord.const 100000)
  let a83 := a82.plus a81
  let a84 := a78.times a83
  let a85 := a84.times a25
  let a86 := a77.times a21
  let a87 := a86.times (IntWord.const 200000)
  let a88 := a85.plus a87
  let a89 := a88.times a40
  let a90 := a75.times (IntWord.const 10)
  let a91 := a90.plus a89
  IntWord.pass b 48 a91

lemma sage2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 100000 (sage2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2+u 3+2.8*u 2))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2+u 3+2.8*u 2))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 169
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := hr 3
  have p31 := p1.scale 100000
  have p32 := p31.lift 3
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) 14 5 2.8 (by norm_num)
  have p35 := p34.mul p15
  have p36 := p33.scale 5
  have p37 := p36.lift 2
  have p38 := p35.lift 3
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p29.mul p39
  have p41 := p28.mul p40
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p43 := p42.mul p3
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p45 := p44.mul p3
  have p46 := p43.mul p45
  have p47 := p46.mul p29
  have p48 := p6.lift 2
  have p49 := p48.add p15 (by decide +kernel)
  have p50 := p1.mul p49
  have p51 := p50.lift 3
  have p52 := p30.lift 2
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p47.mul p53
  have p55 := p41.scale 20000
  have p56 := p55.sub p54 (by decide +kernel)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p58 := p57.mul p3
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p60 := p59.mul p3
  have p61 := p58.mul p60
  have p62 := p15.lift 0
  have p63 := p29.lift 2
  have p64 := p62.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p30.mul p65
  have p67 := p64.scale 2
  have p68 := p67.lift 3
  have p69 := p66.lift 0
  have p70 := p69.lift 2
  have p71 := p68.add p70 (by decide +kernel)
  have p72 := p61.mul p71
  have p73 := p72.scale 50000
  have p74 := p56.sub p73 (by decide +kernel)
  have p75 := p25.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p77 := p76.mul p3
  have p78 := p6.sub p77 (by decide +kernel)
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p80 := p79.mul p3
  have p81 := p65.mul p80
  have p82 := p65.scale 100000
  have p83 := p82.add p81 (by decide +kernel)
  have p84 := p78.mul p83
  have p85 := p84.mul p25
  have p86 := p77.mul p21
  have p87 := p86.scale 200000
  have p88 := p85.add p87 (by decide +kernel)
  have p89 := p88.mul p40
  have p90 := p75.scale 10
  have p91 := p90.add p89 (by decide +kernel)
  refine p91.yes (m:=48) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Fare where
  gS : ℕ
  gB : ℕ
  gM : ℕ
  gH : ℕ
  gY : ℕ
  gW : ℕ
  gV : ℕ

structure Move where
  rJ : ℕ
  rP : ℕ
  rO : ℕ
  rT : ℕ
  rX : ℕ
  rY : ℕ
  rI : ℕ

def Move.read (i : ℕ) : Move :=
  ⟨Bits.field20 i 0, Bits.field20 i 1, Bits.field20 i 2, Bits.field20 i 3,
   Bits.field20 i 4, Bits.field20 i 5, Bits.field20 i 6⟩

def Fare.accept (p : Fare) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 100000 ∧ m.rO ≤ 100000 ∧
    m.rX ≤ 100000 ∧ m.rY ≤ 100000) &&
    sage0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    sage1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    sage2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    Reef.cash3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    Reef.cash4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B

def height (T : ℝ) := 1.044-1.625*T
def lever (T : ℝ) := 7.44-6.39*T-2.7*T*T-6.5*T*T*T
def short (z T : ℝ) := height T-z*lever T
def fee (δ z T : ℝ) := δ*(2+T+2.8*z)
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,zero_add,half]
  · exact sage0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact sage1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact sage2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact Reef.cash3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact Reef.cash4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,100000)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0 s b m M Y w v

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
  let r := p.fare
  refine ⟨cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  have d : Inside 100000 (extend B) ![y 0,y 1,y 2,y 3,f] := by
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    norm_num [extend]
    constructor <;> linarith
  exact Tree.good (P:=fun x => r.goal (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound p.pick) p.tree d t

def run (ps : ℕ → Page) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 100000 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Page) (t : Tree 4) (B : Block 4)
    (z : run ps t B = true) : Covers B :=
  fun _ h => Tree.good (P:=fun x => Ready (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good x b h) t h z

lemma Covers.join {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers (Tree.lower B i m)) (r : Covers (Tree.upper B i m)) : Covers B := by
  intro y hy
  rcases le_total ((100000 : ℕ) * y i) m with e|e
  · refine l y (fun j => ?_)
    by_cases k : j = i
    · subst j
      simpa [Tree.lower] using And.intro (hy i).1 e
    simpa [Tree.lower,k] using hy j
  refine r y (fun j => ?_)
  by_cases k : j = i
  · subst j
    simpa [Tree.upper] using And.intro e (hy i).2
  simpa [Tree.upper,k] using hy j



def wave0Page0 : Page :=
  ⟨⟨82454,0,12175,69,0,7705,760⟩,Move.read,
  (Bits.readTree 5 0x4968c34f061da0c34f0000004878179f1157a1179f100000000630124f85a0000006ae615c650271415c65000000b000000268cc53bdc61a8053bdc00000002080249f1768000005fc90849c83a55884998000005d800000718d869b182e50069b1800000004200249f2cbc000003b9882b0780d1d42b01400000362000001f4400dcdc00da80dcdc000000010a00493eb65800000853e02013800000201380000066d00000124640409800000014cd0000000087000c355013900186a5029b0030d4503fa0061a85055400c3505)⟩


def wave0Page1 : Page :=
  ⟨⟨78668,0,20565,1166,0,10143,1755⟩,Move.read,
  (Bits.readTree 5 0x9d3c619a400000619a400000300000002f3f8c350000000c350000000004180927c2ca80000058188afc7000000afc7000000590000003e1c0454c400000454b0000003e000000224dc1dfe6000001dfce000000010a00927cb718000009b90048f980000048f98000005f20000014778047760000004776000000c360000015d5c02e39000000163d0000000088000c355013b00186a501ed0030d45034f0061a8503ff00c3505)⟩


def wave0Page2 : Page :=
  ⟨⟨82031,0,9683,5,0,15501,1157⟩,Move.read,
  (Bits.readTree 7 0x1308186a000000186a00000008d7c61a800000061a80000002c7f186a000000186a0000000fa085faac5b2d05faac0000000188036ee9403c003d091405f80493e174160b5048c3500b5048000004400000271085250461a805250400000002040249f172000000c91f132e3186a0132e30000009a000001afc0216f419072216f40000018400000378243c96c205643c96c0000039000000723005f7d81e9205f7d8000000041801b7728099001e84a80f080249f2c400000075aa84c528107784c528000005200000078e6042e400ccc842e4000000004200155cae48000007c4a0391e80a120391e8000007e0000007fa102ef9007a882ef90000000042000f422809a00124fad2400000418641230c02d9c1230c000003a00000021de2064d001690064d0000000010a00249eb6e0000008b90813ad003b100ee40000005fd0000012087024ff00fdb0138b000000c15000001237503d9c006be005f6000000008800030d5013b00061a501ed000c355034f00186a5060f0030d4508ca0061a850a0600c3505)⟩


def wave0Page3 : Page :=
  ⟨⟨84301,0,5408,0,0,23523,1668⟩,Move.read,
  (Bits.readTree 6 0x2e7630d400000030d40000001000000097a8606dc0001c606dc00000280000018cb8bf548c3428bf54800000003f807a122809500927c2d00000055f8168f41868f168f4000000c000000fed02949830d402949800000000fe0124f8b4000002ff98461f461a80461f400000200000039eec31e4c3368831e4c00000002000124f96c000003d99022f841e32022f840000030000003fa641b6601845c1b66000000380000041260165401516c165400000000200007a11404b000927d6200000218b4088c20993a088c2000001700000110e402eda03f8002eda000000008100124f5840000046a500c96c0ed5807840000003f000001234a038f00380c00c84000000008200061a50130000c355028a00186a5048e0030d4505e50061a85073b00c3505)⟩


def wave0Page4 : Page :=
  ⟨⟨81338,0,9002,698,0,17120,2236⟩,Move.read,
  (Bits.readTree 6 0xc830c350000000c350000000740000006eac30d400000030d4000000001040249f0b380000013ce06138061a80613800000020000000506e8a58b8c3500a58b800000004180493e2c6000000c4d4145d8186a0145d800000086000001c30e1822c062a61822c000000010600927cb2c000003cabc22de805bc022de800000270000007f698317b005398317b000000004180124fad700000108770463700a7c04637000000b20000021ecc060c2011aa060c2000000010600249eb4c00000460a0138040083809f38000002200000123c2028fa00c5200c7c000000008200061a50131000c355028f00186a503ed0030d45054b0061a8506a900c3505)⟩


def wave0Page5 : Page :=
  ⟨⟨76911,0,17563,2966,0,16705,1893⟩,Move.read,
  (Bits.readTree 6 0x52cc30d400000030d40000001b40000006149186a000000186a000000000850124f85e580000044f20bd62800000bd628000006e0000001717e2c506000002c506000000010c0124f8b4d8000003c16845f240000045f240000036480000086bd0747680005074728000004338000008ecf0602300000060230000000044001e84a809d80249f2d43800000966d04b868000004b868000006330000009c68836a30000b03681800000004400124fad4a400000519b00e638000000e638000002bf40000029a180459e0000003be400000155e00000159a5015960000000978000000008900061a5013e000c35501f300186a5035b0030d4505750061a8506d800c3505)⟩

def wave0List : ℕ → Page :=
  Bits.lookupD (wave0Page5)
    [wave0Page0,
     wave0Page1,
     wave0Page2,
     wave0Page3,
     wave0Page4]

def wave0Tree : Tree 4 :=
  (Bits.readTree 4 0xa10300006001cb6380001802d691001ac009790e000010025e4300320079184)

theorem wave0 : Covers ![(1428,2174),(134000,150000),(5000,14400),(0,62000)] :=
  cover wave0List wave0Tree _ (by decide +kernel)


def wave1Page0 : Page :=
  ⟨⟨80074,0,18542,161,0,11129,1026⟩,Move.read,
  (Bits.readTree 5 0x7ff0c350000000c35000000076ca2f5101a51e2f51000000000c40249f0b3d322b5b230d402b5b2006461c000000719b86bda0000006bda0000004e80000087d4840f680000040f68000005b000000491300fba8000000fba8000003a6000001430b02f87000000134f0000000086000c355013700186a501e70030d4502950061a85032500c3505)⟩


def wave1Page1 : Page :=
  ⟨⟨90174,457,11394,15,22150,25594,1611⟩,Move.read,
  (Bits.readTree 5 0x61a800592c6130002600613000000030186a004699186a000000186a000000000820124f858bfca846ac0b7f6000000b7f60000004178450dd8a1102f0011b1102f0281a09b12024119b50923a000000923a01b9a08a0c350096f68273300000027330130d054a186a01387e02fc500000019570000000087000c355013800186a501e80030d4502930061a85033c00c3505)⟩


def wave1Page2 : Page :=
  ⟨⟨80362,0,11160,0,0,33776,1702⟩,Move.read,
  (Bits.readTree 6 0x231c186a000000186a0000000c000000709e30d400000030d4000000000fe0249f0b0000000960230d400000030d40000001000000128182b1c230d402b1c2036ec001000124f8b6000001689c239c00a876239c003c561600000194ae1af04000001af040045c18000001bd8e1555400000155540000000100007a12a025800927cb8000001dbbc116320000011632000001a000001fa640d0e0000000d0e0000000010000493ebc0000021cd407f220000007f220000018000002352604ebc0040e0441c0000019000001276201f740000000a63000000008100061a5012d000c35501d900186a503310030d4505350061a85068d00c3505)⟩


def wave1Page3 : Page :=
  ⟨⟨83260,0,6584,1394,14053,28040,2577⟩,Move.read,
  (Bits.readTree 5 0x8000001cdc0bd38800000bd388000006400000040230b3e2800000b3e280000057c00000348c83dd50000003dd500d44c3aa00000210b413908000001390808c50120000008f6481bf70000001bf7002fe06c800000131a1027dc00000014480000000087000c355013500186a501e60030d4502970061a85034700c3505)⟩

def wave1List : ℕ → Page :=
  Bits.lookupD (wave1Page3)
    [wave1Page0,
     wave1Page1,
     wave1Page2]

def wave1Tree : Tree 4 :=
  (Bits.readTree 2 0x3080001810c9a8a0000104326a200320079184)

theorem wave1 : Covers ![(1428,2174),(150000,400100),(5000,8050),(0,62000)] :=
  cover wave1List wave1Tree _ (by decide +kernel)

theorem reach {a z T : ℝ} (ld : 0.01428 ≤ δ) (ud : δ ≤ 0.02174)
    (la : 1.35 ≤ a) (ua : a ≤ 4.001) (lz : 0.05 ≤ z) (uz : z ≤ 0.144)
    (nt : 0 ≤ T) (ut : T ≤ 0.62) (near : a ≤ 1.5 ∨ z ≤ 0.0805) :
    Ready δ a z T := by
  rcases le_total a 1.5 with l|l
  · refine wave0 ![δ,a,z,T] ?_
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  rcases near with n|n
  · refine wave0 ![δ,a,z,T] ?_
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  refine wave1 ![δ,a,z,T] ?_
  intro i
  fin_cases i <;> norm_num <;> constructor <;> linarith

end Bay.Lagoon

namespace Bay
open Strong Sample Infer Boost

variable {γ γ' ν z c k e T E P B J F H s u h f q r n R : ℝ}

lemma cheaper (pt : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (le : γ' ≤ γ) (ne : 0 ≤ E) :
    Point δ z γ' ν 0 c k e (P+(γ-γ')*E) (γ'*E+ν*J) F J u h f r := by
  have a := mul_le_mul_of_nonneg_right le pt.length
  refine ⟨pt.zero,pt.full,pt.length,pt.extra,pt.common,by linarith only [a,pt.cap],
    by linarith only [a,pt.large],?_⟩
  intro j w pj jw cw fw
  have pw := pj.trans_le jw
  have nw : 0 ≤ 1-f/w := sub_nonneg.mpr ((div_le_one pw).mpr (pt.full.trans cw))
  have jd : j ≤ denom w j f := by
    unfold denom
    apply le_of_mul_le_mul_left _ pw
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right jw pt.zero]
  have v : (γ-γ')*E ≤ denom w j f * ((γ-γ')*E/j) := by
    rw [← mul_div_assoc,le_div_iff₀ pj]
    linarith only [mul_le_mul_of_nonneg_right jd (mul_nonneg (sub_nonneg.mpr le) ne)]
  rw [add_div]
  linarith only [pt.test _ _ pj jw cw fw,v,mul_le_mul_of_nonneg_left a (mul_nonneg pj.le nw)]

lemma raise_cost {a : Rates} (le : γ' ≤ γ) (ne : 0 ≤ E) (nk : 0 ≤ k)
    (lb : Suffices s s n a δ z γ' ν 0 c k e T E (P+(γ-γ')*E) (γ'*E+ν*J) J F H R) :
    Suffices s s n a δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H R := by
  refine ⟨lb.1,lb.2.1,lb.2.2.1,?_⟩
  intro u h f r pt
  obtain ⟨x,y,p,q,nx,ux,ny,uy,pp,pq,g⟩ := lb.2.2.2 u h f r (cheaper pt le ne)
  refine ⟨x,y,p,q,nx,ux,ny,uy,pp,pq,?_⟩
  have ny' : 0 ≤ a.Y := lb.1.2.2.2.2.2.2.1
  unfold tariff capCost at g ⊢
  linarith only [g,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le pt.length) (mul_nonneg nk ny')]


open Coast Fold

variable {A m d : ℝ}

structure Span (δ : ℝ) : Prop where
  large : 0.01428 ≤ δ
  small : 46*δ ≤ 1

lemma Span.top (s : Span δ) : δ ≤ 0.02174 := by linarith only [s.small]
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.large]
lemma Span.sd (s : Span δ) : δ < 1 := by linarith only [s.top]

lemma ask_pos (v : Zone δ A H m T z) (s : Span δ) : 0 < ask δ z T := by
  have d := v.nd
  have x : 0 < 1-δ := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [v.range]
  have t := v.nt
  have p := v.pz
  unfold ask
  positivity

lemma below (v : Zone δ A H m T z) (s : Span δ) : Lagoon.fee δ z T ≤ ask δ z T := by
  have x : 0 < 1-δ := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [v.range]
  unfold Lagoon.fee ask
  rw [le_div_iff₀ (mul_pos x y)]
  have n : 0 ≤ 2+T+2.8*z := by linarith only [v.pz,v.nt]
  linarith only [mul_le_mul_of_nonneg_left (show (2+T+2.8*z)*(1-0.4*z) ≤ (2+T)*(1+z) by
    linarith only [sq_nonneg z,mul_nonneg v.nt v.pz.le]) s.pd.le,
    mul_nonneg (mul_nonneg (sq_nonneg δ) n) y.le]

lemma above (v : Zone δ A H m T z) (s : Span δ) (lz : 0.08 ≤ z) :
    ask δ z T ≤ Reef.fee δ z T := by
  have x : 0.978 ≤ 1-δ := by linarith only [s.top]
  have y : 0.94 ≤ 1-0.4*z := by linarith only [v.range]
  have r := mul_le_mul x y (by norm_num) (by linarith only [x] : 0 ≤ 1-δ)
  unfold Reef.fee ask
  rw [div_le_iff₀ (by linarith only [r] : 0 < (1-δ)*(1-0.4*z))]
  have n : 0 ≤ 1.78+12*z+0.81*T := by linarith only [v.pz,v.nt]
  have w : (2+T)*(1+z) ≤ (1.78+12*z+0.81*T)*(0.978*0.94) := by
    linarith only [mul_le_mul_of_nonneg_right v.ut v.pz.le,lz,v.ut]
  linarith only [mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left r n)) s.pd.le]


def knob (a : ℝ) := max 0 (min 1 (10*(a-1.35)))
def upper (δ z T : ℝ) :=
  if z ≤ 0.0805 then ask δ z T else Reef.fee δ z T
def priceAt (δ z T a : ℝ) :=
  ask δ z T + knob a*(upper δ z T-ask δ z T)

lemma factor_nn (s : Span δ) (z : ℝ) : 0 ≤ Reef.factor δ z := by
  unfold Reef.factor
  linarith only [s.pd,sq_nonneg z]

lemma costs (v : Zone δ A H m T z) (s : Span δ) (a : ℝ) :
    ask δ z T ≤ priceAt δ z T a ∧ priceAt δ z T a ≤ upper δ z T ∧
    (a ≤ 1.35 ∨ z ≤ 0.05 → priceAt δ z T a = ask δ z T) ∧
    (1.5 ≤ a → 0.0805 < z → priceAt δ z T a = Reef.fee δ z T) := by
  have h : ask δ z T ≤ upper δ z T := by
    unfold upper
    split
    · exact le_rfl
    exact above v s (by linarith)
  have n : 0 ≤ knob a := le_max_left ..
  have u : knob a ≤ 1 := max_le zero_le_one (min_le_left ..)
  unfold priceAt
  refine ⟨le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr h)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]
  · rintro (a₁|a₂)
    · have k : knob a = 0 :=
        max_eq_left ((min_le_right ..).trans (by linarith))
      rw [k,zero_mul,add_zero]
    rw [upper,ite_eq_left (by linarith : z ≤ 0.0805),sub_self,mul_zero,add_zero]
  intro a₁ a₂
  rw [upper,ite_eq_right (not_le.mpr a₂),knob,min_eq_left (by linarith : 1 ≤ 10*(a-1.35)),
    max_eq_right zero_le_one]
  ring

open Soft Track Arcs

def active (Y : Finset V) (w t : V → ℝ) := ∑ i ∈ Y, rem w t i

lemma active_eq (ct : Cut Y t) :
    active Y w t = ∑ i ∈ tail Y t,rem w t i := by
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have e : t i = 1 := (ct.ub i).antisymm (le_of_not_gt fun lt => hn (mem_filter.mpr ⟨hi,lt⟩))
  simp [rem,e]

def schedule (G : Web V) (X Y : Finset V) (w l : V → ℝ) (δ z T : ℝ) (t : V → ℝ) :=
  Track.price G X Y w l z (priceAt δ z T (active Y w t/z)) (Reef.factor δ z) 0 t

lemma schedule_cont (G : Web V) (X Y : Finset V) (w l : V → ℝ) (δ z T : ℝ) :
    Continuous (schedule G X Y w l δ z T) := by
  unfold schedule Track.price
  simp only [zero_mul,add_zero,priceAt,knob,active,rem]
  fun_prop


def Route (δ z T : ℝ) :=
  ∀ a, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → Reef.Ready δ a z T

lemma ask_for {b : ℕ} (v : Zone δ A H m T z) (s : Span δ) (h : Route δ z T)
    (cp : Cap G X b) (am : (b:ℝ) ≤ m)
    (r : Plan G X Y w l t g δ z γ ν 0 c k 0 T E P J H D)
    (var : variance Y w t ≤ δ) (eq : γ = priceAt δ z T (k/z)) (fn : ν = Reef.factor δ z) :
    k ≤ 1.35*z ∧ z ≤ D.total+ask δ z T*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+loss δ z T (ask δ z T) := by
  obtain ⟨eg,_,at0,at1⟩ := costs v s (k/z)
  rw [← eq] at eg at0 at1
  have pk := r.powerful ((ask_high v.nd.le s.sd v.nt v.pz.le v.range).trans
    (mul_le_mul_of_nonneg_left eg (sub_nonneg.mpr s.sd.le))) s.sd
  have nk := mul_nonneg r.nν r.nJ
  have f : Frame δ z (ask δ z T) c k (k/z) T E P (variance Y w t) :=
    ⟨v.pd,v.ud,v.pz,v.range,r.edge,pk,div_mul_cancel₀ _ v.pz.ne',v.nt,v.ut,rfl,
      r.nE,r.et,r.nP,v.room,by linarith only [var],
      by linarith only [r.budget,r.nP,nk,mul_le_mul_of_nonneg_right eg r.nE]⟩
  rcases le_total (k/z) 1.35 with lo|hi
  · rw [at0 (.inl lo)] at r
    obtain ⟨a',x⟩ := f.low (e:=0) (H:=H) lo r.nν (le_refl 0) r.nJ
    have j := r.apply_claim pk x
    rw [paid_eq] at j
    exact ⟨(div_le_iff₀ v.pz).mp lo,by simpa [add_assoc] using j⟩
  exfalso
  rcases le_total z 0.05 with small|big
  · rw [at0 (.inr small)] at r
    obtain ⟨a',x⟩ := f.near (e:=0) (H:=H) hi small r.nν (le_refl 0) r.nJ
    linarith only [r.bad,r.apply_claim pk x]
  have uc : c ≤ 1 := by linarith only [r.edge,(le_div_iff₀ v.pz).mp hi,v.pz]
  have st : Stage δ z k 0 T γ ν (Reef.height T) (Reef.short z T)
      c E J P (variance Y w t) H m :=
    ⟨s.pd,s.sd,v.pz.le,pk,by linarith only [f.uk],le_rfl,(ask_pos v s).trans_le eg,r.nν,r.nc,
      uc,r.edge,r.nE,r.et,r.nJ,r.nP,r.budget.le,f.deal,Reef.high v s.small,Reef.low v s.small⟩
  have zz : z*(k/z)=k := mul_div_cancel₀ _ v.pz.ne'
  by_cases close : k/z ≤ 1.5 ∨ z ≤ 0.0805
  · obtain ⟨ss,b',m',M,Y',w',v',tab⟩ := Lagoon.reach s.large s.top hi f.ua big
      (Reef.range v s.small) v.nt v.ut close
    rw [zz,show Lagoon.factor δ z = ν from fn.symm] at tab
    have le := (below v s).trans eg
    have st' : Stage δ z k 0 T (Lagoon.fee δ z T) ν (Reef.height T) (Reef.short z T)
        c E J (P+(γ-Lagoon.fee δ z T)*E) (variance Y w t) H m :=
      ⟨s.pd,s.sd,v.pz.le,pk,st.uk,le_rfl,by
        unfold Lagoon.fee
        exact mul_pos s.pd (by linarith only [v.nt,v.pz]),
        r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,add_nonneg r.nP (mul_nonneg (sub_nonneg.mpr le) r.nE),
        by linarith only [r.budget],f.deal,st.bound,st.small⟩
    have y := raise_cost le r.nE pk.le (st'.deliver tab)
    linarith only [r.bad,Boost.apply_charge r cp am pk y]
  push Not at close
  obtain ⟨ss,b',m',M,Y',w',v',tab⟩ := h _ hi f.ua big
  rw [zz,← fn,← at1 close.1.le close.2] at tab
  linarith only [r.bad,Boost.apply_charge r cp am pk (st.deliver tab)]


def limit (δ z T d : ℝ) :=
  if d = 1 then ask δ z T else upper δ z T

structure Deal (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (δ z T d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+limit δ z T d*D.defect Y w l+
    Reef.factor δ z*D.margin Y w (surplus G X w z)+d*loss δ z T (ask δ z T)

lemma free [Fintype V] (r : D.Pattern G Y C w δ) (sm : D.total ≤ z)
    (cost : z ≤ D.total+upper δ z T*D.defect Y w l+
      Reef.factor δ z*D.margin Y w (surplus G X w z)) :
    Deal D G X Y w l δ z T 0 := by
  refine ⟨r.toValid,Or.inl rfl,sm,?_,by simpa [limit] using cost⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.residual)
  unfold speed
  linarith only [a,Savings.half r]

lemma offer [Fintype V] {b : ℕ} (h : System G X w l δ b) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+0))
    (v : Zone δ A (∑ i ∈ X,w i*surplus G X w z i) m T z)
    (s : Span δ) (ht : Route δ z T) (am : (b:ℝ) ≤ m)
    (r : Chart G Y w (schedule G X Y w l δ z T t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Deal D' G X Y w l δ z T d := by
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  let γ := priceAt δ z T (k/z)
  let ν := Reef.factor δ z
  have ng : 0 ≤ γ := (ask_pos v s).le.trans (costs v s _).1
  have ug : γ ≤ upper δ z T := (costs v s _).2.1
  have nv : 0 ≤ ν := factor_nn s _
  have pw := h.pos.mono sub
  have nn : Nonneg Y (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  unfold schedule at r
  rw [active_eq r.cut] at r
  rcases le_total z D.total with u|u
  · obtain ⟨E,p,q,_⟩ := r.pat.thin s.sd.le v.pz u
    exact ⟨E,0,free p q.le (by
      linarith only [q,mul_nonneg (ng.trans ug) (p.defect_nn fun i hi => h.len _ (sub hi)),
        mul_nonneg nv (p.margin_nn nn)])⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ ν 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,free r.pat u (by
      linarith only [ok,mul_le_mul_of_nonneg_right ug (r.pat.defect_nn fun i hi => h.len _ (sub hi))])⟩
  have y : Survey G X Y w l t δ c k (1+0) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,s.pd.le,s.sd.le⟩
  have pr : Plan G X Y w l t g δ z γ ν 0 c k 0 T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,j,v.pz.le,ng,nv,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  obtain ⟨sm,paid⟩ := ask_for v s ht h.cap am pr var rfl rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,u,?_,by simpa [limit] using paid⟩
  have e := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat j (by linarith only [s.top] : δ ≤ 0.06) u
    (by linarith only [v.range] : z ≤ 0.224) (by linarith only [e,v.pz])
  have en := tight sav (by linarith only [e])
  unfold speed
  linarith only [en,sq_nonneg D.total]


section
open Multiply

variable [Fintype V] {n : ℕ} [NeZero n]

lemma obtain_offer (hs : System (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+0))
    (v : Zone δ A (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z)
    (s : Span δ) (ht : Route δ z T) (am : (b:ℝ) ≤ m) (big : 200 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let L := schedule (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) δ z T
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    have c := sub_nonneg.mpr (hs.len _ (sub' hi))
    have u := sub_nonneg.mpr (mi _ (sub' hi))
    unfold L schedule Track.price
    rw [zero_mul,add_zero]
    exact add_nonneg (mul_nonneg ((ask_pos v s).le.trans (costs v s _).1) c)
      (mul_nonneg (factor_nn s _) u)
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L (schedule_cont ..) pl
    (fun t => uniform_price w l z _ _ 0 t) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide v s ht am r j
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,v.pd,v.range,mul_le_mul_of_nonneg_left u v.nd.le]))

end



theorem arrange [Fintype W] (h : System G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z)  
    (v : Deal D G X Y w l δ z T d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d z D.total + 2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  refine ⟨R,e,?_⟩
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,v.gain]


lemma route_of (v : Zone δ A H m T z) (s : Span δ) : Route δ z T :=
  fun _ h1 h2 h3 => Reef.reach s.large s.top h1 h2 h3 (Reef.range v s.small) v.nt v.ut

end Bay

end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}



def tidewaxRule : Rule := ⟨85100,0,0,100001,107000,100000,74000,0⟩
def tidewaxBox : Block 6 := ![⟨135000,160000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidewaxMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨500,500,75000,0,0,0⟩,
    ⟨2000,2000,75000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨50000,50000,75000,0,0,0⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨37500,37500,75000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨75000,75000,75000,0,0,0⟩,
    ⟨7500,7500,85000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨10500,10500,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨500,500,75000,100000,0,0⟩,
    ⟨2000,2000,75000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨100000,100000,75000,0,0,0⟩,
    ⟨7500,7500,75000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨100000,100000,70000,0,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨10500,10500,70000,100000,0,0⟩,
    ⟨7500,7500,60000,100000,0,0⟩,
    ⟨62500,62500,70000,0,0,0⟩,
    ⟨12500,12500,70000,0,0,0⟩,
    ⟨7500,7500,66500,0,0,0⟩,
    ⟨75000,75000,66500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨12500,12500,70000,100000,0,0⟩,
    ⟨7500,7500,66500,100000,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨15000,15000,65000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨10500,10500,65000,0,0,0⟩,
    ⟨10500,10500,65000,100000,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨75000,75000,65000,0,0,0⟩,
    ⟨15000,15000,63500,0,0,0⟩,
    ⟨25000,25000,63500,0,0,0⟩,
    ⟨25000,25000,62500,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨75000,75000,55000,100000,0,0⟩,
    ⟨75000,75000,63500,100000,0,0⟩,
    ⟨25000,25000,65000,100000,0,0⟩,
    ⟨15000,15000,63500,100000,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨25000,25000,63500,100000,0,0⟩,
    ⟨25000,25000,62500,100000,0,0⟩,
    ⟨25000,25000,60000,100000,0,0⟩,
    ⟨4000,4000,50000,100000,0,0⟩,
    ⟨75000,75000,60000,100000,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidewaxTree : Tree 6 :=
  (Bits.readTree 19 0x22044086000160186a0a00840249f07083808410801f87c10f4000280432393b0000a001b773f03b0e800028039fbd00100006ddcef0000a00dbba4e8000280962587a0000a02402c1011800f424401b5001e84301eb00f4245e400028003f488095c0493e1780000a000a8c202c400249f3dc36086a0001402191c9a00005000dbb9de1a0640001401cfde800800036ee7980005006ddd2640001404b12c39000050120160808c007a12200da800f421e2000140124f8b4800050007e91600001400c350b4800050005461016180124f9817c8061a82831000927c25e000140186a090a82e0000a00155c3e000048009279cc1680005000aae1d80001400249e600ec0186a0b58000500061a980a680927c254148000500493e250138000500493e200200009279f8000240186a126094000280249f12408c000280249f10010000493ce20000a0061a8400e200c3505d06c00024001868f43800020001868c00f0030d4161080341f0000900493e4003e0009273f0000480186a2005480927c2f800024002a30ba1c0d868341a0c800048002499dc000240061a9001cc089f087000012001fa4401ba0480583700009000a8c2b054000240061a92813000090000c33003e00018639800048005461006e8001869812800186a20142807a122815d00927c2817780030d1c834220001200927c8007a00124e70000100061a890000090061a85f00008000a8c2e0d0d0d0c000080004933b0000800186a400700227c21a0000800927c5900008000fd22010c02402c1800008000a8c2e180001c0061a9284000070000c33003a000186380000e0124f8b00001c002a3080418000c34c0a9800c3513000060061a85030c00061a3044700c350508a20061a840974000c3530b8f00c35040d3900186a313ec0030d4314220061a83145900c3503)
theorem tidewaxRun : tidewaxTree.run (tidewaxRule.check tidewaxMove) tidewaxBox = true := by
  decide +kernel


def tiderindRule : Rule := ⟨85500,0,3800,100001,107000,100000,74000,0⟩
def tiderindBox : Block 6 := ![⟨160000,212000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tiderindMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨500,500,70000,0,0,0⟩,
    ⟨1000,1000,70000,0,0,0⟩,
    ⟨15000,15000,70000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨500,500,70000,100000,0,0⟩,
    ⟨1000,1000,70000,100000,0,0⟩,
    ⟨100000,100000,70000,0,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨37500,37500,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨37500,37500,63500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨15000,15000,65000,100000,0,0⟩,
    ⟨0,100000,65000,0,0,0⟩,
    ⟨75000,75000,63500,0,0,0⟩,
    ⟨25000,25000,60000,0,0,0⟩,
    ⟨25000,25000,60000,100000,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tiderindTree : Tree 6 :=
  (Bits.readTree 35 0x42100000500927c1fc3c1d0e000048061a82ec00024030d4134190c000048061a82dc000240186a1302800038061a82d82a000120186a0b4000090030d44c0a0000e0186a0b3090780004000c352604438201e0001000186a8007a0030d498181a1c0001000186a9818181a181818181818181a18000100000606007800061a800e00192d4a014804e85838000100028de40218000c3480280019f0aa02e804eeb2380001000278c403b804fb64204200000c26048800186a804f001b774b8000100024ea405c00514c820628000186606f80030d49800010001fa4407c80547902083000030c6096a01e848b60001000151840a3c05ad2020aa400061a60b760249f0b410000100030d494384840000400061aa001e000c35250a1838000380061aa50a182850a142860a0000e0000606007400061a900001c02f4d54028009d0b0680003800a379008300030d240000700b71b5016c0277591a0000e00278c403a404fb642040a0000c26047000186a900001c02ab9968000380093a9016881453208182000061981b5000c352500007000fd2203d002a3c810403000186380000e0124f8b00001c002a30814100b5a40414dc000c34f000060061a8505d100c35050bed0030d440c5400061a30cf30061a840d5a000c3530df900c35040e2e00186a30ecd0030d430f020061a830f3700c3503)
theorem tiderindRun : tiderindTree.run (tiderindRule.check tiderindMove) tiderindBox = true := by
  decide +kernel


def tidetwigRule : Rule := ⟨89000,0,12000,100001,107000,100000,74000,0⟩
def tidetwigBox : Block 6 := ![⟨212000,256000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidetwigMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨37500,37500,60000,0,0,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidetwigTree : Tree 6 :=
  (Bits.readTree 7 0x2c28000200493e0e4203860a1030000600030d3003900061a3006c000c353009f00186a300d20030d4301060061a83013a00c3503)
theorem tidetwigRun : tidetwigTree.run (tidetwigRule.check tidetwigMove) tidetwigBox = true := by
  decide +kernel


def tidebarkRule : Rule := ⟨90000,0,18500,100001,107000,100000,74000,0⟩
def tidebarkBox : Block 6 := ![⟨256000,300000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidebarkMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨15000,15000,70000,0,0,0⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidebarkTree : Tree 6 :=
  (Bits.readTree 6 0x2824000200493e0e03860a1030000600061a30039000c353006c00186a3009f0030d4300d20061a83010600c3503)
theorem tidebarkRun : tidebarkTree.run (tidebarkRule.check tidebarkMove) tidebarkBox = true := by
  decide +kernel


def tidefernRule : Rule := ⟨90900,0,25000,100001,107000,100000,74000,0⟩
def tidefernBox : Block 6 := ![⟨300000,400100⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidefernMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,62500,100000,0,0⟩,
    ⟨15000,15000,75000,0,0,0⟩,
    ⟨37500,37500,70000,0,0,0⟩,
    ⟨75000,75000,55000,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidefernTree : Tree 6 :=
  (Bits.readTree 6 0x24203860a1030000600c35050039000c353006c00186a3009f0030d4300d20061a83010600c3503)
theorem tidefernRun : tidefernTree.run (tidefernRule.check tidefernMove) tidefernBox = true := by
  decide +kernel

lemma tidetight_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (uz : z ≤ 0.054) (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,5400),(0,100000),(0,100000),(0,100000),(1428,2174)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma tideuse_short {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,5400),(0,100000),(0,100000),(0,100000),(1428,2174)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (uz : z ≤ 0.054) (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  exact Tree.good (r.verify pick) T (tidetight_cube w ne nu uu uz ld ud a0 a1) run w step

lemma tidewaxGives (a0 : 1.35 ≤ a) (a1 : a ≤ 1.6) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.851 0 0 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=135000) (hi:=160000) (a:=a) (z:=z) (r:=tidewaxRule)
    (pick:=tidewaxMove) (T:=tidewaxTree) tidewaxRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidewaxRule])
  norm_num [cv,tidewaxRule] at k ⊢
  exact k

lemma tiderindGives (a0 : 1.6 ≤ a) (a1 : a ≤ 2.12) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.855 0 0.038 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=160000) (hi:=212000) (a:=a) (z:=z) (r:=tiderindRule)
    (pick:=tiderindMove) (T:=tiderindTree) tiderindRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tiderindRule])
  norm_num [cv,tiderindRule] at k ⊢
  exact k

lemma tidetwigGives (a0 : 2.12 ≤ a) (a1 : a ≤ 2.56) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.89 0 0.12 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=212000) (hi:=256000) (a:=a) (z:=z) (r:=tidetwigRule)
    (pick:=tidetwigMove) (T:=tidetwigTree) tidetwigRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidetwigRule])
  norm_num [cv,tidetwigRule] at k ⊢
  exact k

lemma tidebarkGives (a0 : 2.56 ≤ a) (a1 : a ≤ 3) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.9 0 0.185 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=256000) (hi:=300000) (a:=a) (z:=z) (r:=tidebarkRule)
    (pick:=tidebarkMove) (T:=tidebarkTree) tidebarkRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidebarkRule])
  norm_num [cv,tidebarkRule] at k ⊢
  exact k

lemma tidefernGives (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.909 0 0.25 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=tidefernRule)
    (pick:=tidefernMove) (T:=tidefernTree) tidefernRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidefernRule])
  norm_num [cv,tidefernRule] at k ⊢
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

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g
theorem almost (s : Bay.Span δ) (aa : 1.35 ≤ a) (uz : z ≤ 0.054) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 1.6 with a0|a0
  · exact ⟨_,g.claim_high (tidewaxGives aa a0 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.12 with a1|a1
  · exact ⟨_,g.claim_high (tiderindGives a0 a1 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.56 with a2|a2
  · exact ⟨_,g.claim_high (tidetwigGives a1 a2 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 3 with a3|a3
  · exact ⟨_,g.claim_high (tidebarkGives a2 a3 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  exact ⟨_,g.claim_high (tidefernGives a3 g.ua uz s.large s.top)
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

namespace Tide
open Coast Bay
open Arcs Track Soft Infer Strong Fold Cascade
variable {z γ c d e T J H P K Q k A m : ℝ}

theorem quote (v : Zone δ A H m T z) (d : Span δ) (sz : z ≤ 0.054) (r : Plan G X Y w l t g δ z γ 0 0 c k 0 T K P J H D)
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
  obtain ⟨a',x⟩ := frame.almost (e:=0) (H:=H) d hi sz (le_refl 0) (le_refl 0) r.nJ
  linarith only [r.bad,r.apply_claim pk x]

lemma finish [Fintype V] (h : System G X w l δ a) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+0))
    (v : Zone δ A (∑ i ∈ X,w i*surplus G X w z i) m T z) (bound : Span δ) (sz : z ≤ 0.054)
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
  obtain ⟨sm,paid⟩ := Tide.quote v bound sz pr var rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,m,?_,by simpa only [one_mul] using paid⟩
  have u := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat s (by linarith only [v.ud] : δ ≤ 0.06) m (by linarith : z ≤ 0.224)
    (by linarith only [u,pz])
  have en := tight sav (by linarith only [u])
  unfold speed
  linarith only [en,sq_nonneg D.total]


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
    (bound : Span δ) (sz : z ≤ 0.054) (big : 200 ≤ n) :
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
  exact Tide.finish hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide v bound sz r s
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,v.pd,v.range,mul_le_mul_of_nonneg_left u v.nd.le]))

end

end Tide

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

namespace Mast
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN spentN spend)

def quad (δ : ℝ) := 0.515+8.2*δ
def tilt (δ : ℝ) := 1.52+11.53*δ
def phi (δ Q T : ℝ) := Q*(1.08+quad δ*Q)+T*(2.023+tilt δ*Q+T)
def psi (T : ℝ) := T*(2.023+T)

def floor (δ z T : ℝ) := z*z+δ*(1-2.31*T)*z
def spare (δ z T : ℝ) := δ*(1+2*δ-1.625*T)-floor δ z T
def base (δ z T p : ℝ) := p*3*z*δ+(1-p)*floor δ z T
def wave (z T : ℝ) := 1.78+12*z+0.81*T
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z

def angle (δ z T D F G e ρ C V : ℝ) :=
  let y := z*(D-F)-δ*G*e
  let u := (z+ρ*z*z)*(D*D)+y*D-C*y*y
  let v := e*D-y
  u*(δ*1.08*(D*D)+quad δ*(2*V*(D*D)-δ*u)+δ*tilt δ*(T*D-v)*D) +
    v*(D*D)*(δ*2.023*D+tilt δ*V*D+δ*(2*T*D-v))+(y-z*D)*(D*D*D)

def finalTerm (δ z T e : ℝ) :=
  let D := den δ z
  let y := z*(D-spentN δ z T)-δ*askN z T*e
  let U := (T-e)*D+y
  δ*phi δ (2*z) T*(D*D)-δ*U*(2.023*D+U)+(y-z*D)*D

def rebate (δ z T p : ℝ) :=
  let n := factor δ z
  (2-n)*(δ*1.08+p*quad δ*δ*(4*z-2*z*z)+
    (1-p)*(quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ)))+
    δ*n*(2.023-1.8*z)-n

def case0 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) 0 0.84 2.9 (base δ z T p)
def case1 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) T 0.84 2.9 (base δ z T p)
def case2 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) 0 1 3.5 (base δ z T p)
def case3 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) T 1 3.5 (base δ z T p)
def case5 (δ z T p : ℝ) :=
  angle δ z T 1 0 (wave z T) T 1 3.5 (base δ z T p)

def check (b : ℕ → ℕ → Block 3 → Bool) (B : Block 3) (i : ℕ) :=
  decide (i%100001 ≤ 100000) && b (i%100001) (i/100001) B

lemma verify (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c : ℕ, Proves 3 100000 (b a c)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (cv a) - cv c * spare (u 0) (u 1) (u 2)))
    {B : Block 3} (t : Tree 3) (ok : t.run (check b) B = true)
    {δ z T : ℝ} (ix : Inside 100000 B ![δ,z,T]) (pos : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j δ z T p := by
  refine Tree.good (P:=fun u => 0 ≤ spare (u 0) (u 1) (u 2) →
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j (u 0) (u 1) (u 2) p) ?_ t ix ok pos
  intro u B i h q g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨_,cv_n _,cv_u q.1,(mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ h q.2))⟩



def cell2 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 326
  let a0 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 2
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 18 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 100000)
  let a8 := a7.bump b 18
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 500000)
  let a13 := a12.bump b 2
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := a18.times a15
  let a20 := a19.times (IntWord.const 100000)
  let a21 := a20.bump b 2
  let a22 := a17.plus a21
  let a23 := IntWord.const 7
  let a24 := a23.times a18
  let a25 := a24.times a18
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.minus a25
  let a28 := IntWord.const 27
  let a29 := a6.times a28
  let a30 := a29.times a16
  let a31 := IntWord.const 103
  let a32 := IntWord.const 41
  let a33 := a32.times a6
  let a34 := a31.times (IntWord.const 2500)
  let a35 := a34.bump b 18
  let a36 := a35.plus a33
  let a37 := IntWord.const 2
  let a38 := IntWord.const percent
  let a39 := IntWord.const 1
  let a40 := a38.times a39
  let a41 := IntWord.const 3
  let a42 := a40.times a41
  let a43 := a42.times a0
  let a44 := a43.times a6
  let a45 := a7.minus a40
  let a46 := IntWord.const 231
  let a47 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a48 := a46.times a47
  let a49 := a5.times (IntWord.const 10000000)
  let a50 := a49.bump b 1
  let a51 := a50.minus a48
  let a52 := a6.times a51
  let a53 := a52.times a0
  let a54 := a1.times (IntWord.const 10000000)
  let a55 := a54.bump b 18
  let a56 := a55.bump b 1
  let a57 := a53.bump b 2
  let a58 := a56.plus a57
  let a59 := a45.times a58
  let a60 := a44.times (IntWord.const 10000000)
  let a61 := a60.bump b 2
  let a62 := a61.bump b 1
  let a63 := a62.plus a59
  let a64 := a37.times a63
  let a65 := a64.times a16
  let a66 := a6.times a27
  let a67 := a66.times (IntWord.const 5000000)
  let a68 := a67.bump b 1
  let a69 := a65.minus a68
  let a70 := a36.times a69
  let a71 := a30.times (IntWord.const 2000000000000000000000)
  let a72 := a71.bump b 18
  let a73 := a72.bump b 2
  let a74 := a73.bump b 2
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 38
  let a78 := IntWord.const 1153
  let a79 := a78.times a6
  let a80 := a77.times (IntWord.const 400000)
  let a81 := a80.bump b 18
  let a82 := a81.plus a79
  let a83 := a6.times a82
  let a84 := a47.times a15
  let a85 := IntWord.const 0
  let a86 := a85.times (IntWord.const 5000000000000000)
  let a87 := a86.bump b 18
  let a88 := a87.bump b 2
  let a89 := a88.bump b 2
  let a90 := a89.minus a18
  let a91 := a84.bump b 2
  let a92 := a90.bump b 1
  let a93 := a91.minus a92
  let a94 := a83.times a93
  let a95 := a94.times a15
  let a96 := a95.times (IntWord.const 50000000000)
  let a97 := a96.bump b 2
  let a98 := a76.plus a97
  let a99 := a27.times a98
  let a100 := a90.times a16
  let a101 := IntWord.const 2023
  let a102 := a6.times a101
  let a103 := a102.times a15
  let a104 := a82.times a63
  let a105 := a104.times a15
  let a106 := a103.times (IntWord.const 1000000000000000000000)
  let a107 := a106.bump b 18
  let a108 := a107.bump b 2
  let a109 := a108.bump b 2
  let a110 := a109.bump b 1
  let a111 := a110.plus a105
  let a112 := a37.times a47
  let a113 := a112.times a15
  let a114 := a113.bump b 2
  let a115 := a114.minus a92
  let a116 := a6.times a115
  let a117 := a116.times (IntWord.const 10000000000000000000)
  let a118 := a117.bump b 18
  let a119 := a118.bump b 2
  let a120 := a111.plus a119
  let a121 := a100.times a120
  let a122 := a121.times (IntWord.const 10000)
  let a123 := a122.bump b 2
  let a124 := a99.plus a123
  let a125 := IntWord.const levy
  let a126 := a125.times a39
  let a127 := a37.times a6
  let a128 := a8.plus a127
  let a129 := IntWord.const 13
  let a130 := a129.times a47
  let a131 := a128.times (IntWord.const 8)
  let a132 := a131.bump b 1
  let a133 := a130.bump b 18
  let a134 := a132.minus a133
  let a135 := a6.times a134
  let a136 := a135.times (IntWord.const 1250000)
  let a137 := a136.bump b 2
  let a138 := a137.bump b 2
  let a139 := a58.bump b 18
  let a140 := a138.minus a139
  let a141 := a126.times a140
  let a142 := a141.times (IntWord.const 62500000000000000000000000000000000000000000000000000000000)
  let a143 := a142.bump b 18
  let a144 := a143.bump b 18
  let a145 := a144.bump b 18
  let a146 := a145.bump b 18
  let a147 := a146.bump b 2
  let a148 := a147.bump b 2
  let a149 := a148.bump b 2
  let a150 := a149.bump b 2
  let a151 := a150.bump b 2
  let a152 := a151.bump b 2
  let a153 := a124.minus a152
  IntWord.pass b 126 a153

lemma cell2_ok (percent levy : ℕ) : Proves 3 100000 (cell2 percent levy) (fun u => 0 ≤ case2 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case2,angle,sub_self,add_zero,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![18,2,1]
  let b := 326
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 100000
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 500000
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := p18.mul p15
  have p20 := p19.scale 100000
  have p21 := p20.lift 1
  have p22 := p17.add p21 (by decide +kernel)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p24 := p23.mul p18
  have p25 := p24.mul p18
  have p26 := p22.scale 2
  have p27 := p26.sub p25 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p29 := p6.mul p28
  have p30 := p29.mul p16
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p33 := p32.mul p6
  have p34 := p31.scale 2500
  have p35 := p34.lift 0
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p40 := p38.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p42 := p40.mul p41
  have p43 := p42.mul p0
  have p44 := p43.mul p6
  have p45 := p7.sub p40 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p47 := hr 2
  have p48 := p46.mul p47
  have p49 := p5.scale 10000000
  have p50 := p49.lift 2
  have p51 := p50.sub p48 (by decide +kernel)
  have p52 := p6.mul p51
  have p53 := p52.mul p0
  have p54 := p1.scale 10000000
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.lift 1
  have p58 := p56.add p57 (by decide +kernel)
  have p59 := p45.mul p58
  have p60 := p44.scale 10000000
  have p61 := p60.lift 1
  have p62 := p61.lift 2
  have p63 := p62.add p59 (by decide +kernel)
  have p64 := p37.mul p63
  have p65 := p64.mul p16
  have p66 := p6.mul p27
  have p67 := p66.scale 5000000
  have p68 := p67.lift 2
  have p69 := p65.sub p68 (by decide +kernel)
  have p70 := p36.mul p69
  have p71 := p30.scale 2000000000000000000000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p79 := p78.mul p6
  have p80 := p77.scale 400000
  have p81 := p80.lift 0
  have p82 := p81.add p79 (by decide +kernel)
  have p83 := p6.mul p82
  have p84 := p47.mul p15
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p86 := p85.scale 5000000000000000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 1
  have p90 := p89.sub p18 (by decide +kernel)
  have p91 := p84.lift 1
  have p92 := p90.lift 2
  have p93 := p91.sub p92 (by decide +kernel)
  have p94 := p83.mul p93
  have p95 := p94.mul p15
  have p96 := p95.scale 50000000000
  have p97 := p96.lift 1
  have p98 := p76.add p97 (by decide +kernel)
  have p99 := p27.mul p98
  have p100 := p90.mul p16
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p102 := p6.mul p101
  have p103 := p102.mul p15
  have p104 := p82.mul p63
  have p105 := p104.mul p15
  have p106 := p103.scale 1000000000000000000000
  have p107 := p106.lift 0
  have p108 := p107.lift 1
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.add p105 (by decide +kernel)
  have p112 := p37.mul p47
  have p113 := p112.mul p15
  have p114 := p113.lift 1
  have p115 := p114.sub p92 (by decide +kernel)
  have p116 := p6.mul p115
  have p117 := p116.scale 10000000000000000000
  have p118 := p117.lift 0
  have p119 := p118.lift 1
  have p120 := p111.add p119 (by decide +kernel)
  have p121 := p100.mul p120
  have p122 := p121.scale 10000
  have p123 := p122.lift 1
  have p124 := p99.add p123 (by decide +kernel)
  have p125 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p126 := p125.mul p39
  have p127 := p37.mul p6
  have p128 := p8.add p127 (by decide +kernel)
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p130 := p129.mul p47
  have p131 := p128.scale 8
  have p132 := p131.lift 2
  have p133 := p130.lift 0
  have p134 := p132.sub p133 (by decide +kernel)
  have p135 := p6.mul p134
  have p136 := p135.scale 1250000
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p58.lift 0
  have p140 := p138.sub p139 (by decide +kernel)
  have p141 := p126.mul p140
  have p142 := p141.scale 62500000000000000000000000000000000000000000000000000000000
  have p143 := p142.lift 0
  have p144 := p143.lift 0
  have p145 := p144.lift 0
  have p146 := p145.lift 0
  have p147 := p146.lift 1
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 1
  have p153 := p124.sub p152 (by decide +kernel)
  refine p153.yes (m:=126) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree2 : Tree 3 :=
  (.leaf 0)

theorem pass2 : tree2.run (check cell2) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel

theorem result2 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case2 δ z T p :=
  verify cell2 case2 cell2_ok _ pass2 hx sp

def cell3 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 379
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 81 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 100000)
  let a8 := a7.bump b 81
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 500000)
  let a13 := a12.bump b 9
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := IntWord.const 2
  let a20 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times (IntWord.const 100000)
  let a22 := a21.bump b 1
  let a23 := a22.plus a20
  let a24 := a7.bump b 9
  let a25 := a24.plus a0
  let a26 := a23.times a25
  let a27 := a6.times a26
  let a28 := a27.times a20
  let a29 := a18.times (IntWord.const 20000)
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a28.bump b 9
  let a33 := a31.minus a32
  let a34 := a33.times a15
  let a35 := a17.bump b 1
  let a36 := a35.bump b 1
  let a37 := a34.times (IntWord.const 5)
  let a38 := a37.bump b 9
  let a39 := a36.plus a38
  let a40 := IntWord.const 7
  let a41 := a40.times a33
  let a42 := a41.times a33
  let a43 := a39.times (IntWord.const 800000000)
  let a44 := a43.bump b 1
  let a45 := a44.bump b 1
  let a46 := a45.minus a42
  let a47 := IntWord.const 27
  let a48 := a6.times a47
  let a49 := a48.times a16
  let a50 := IntWord.const 103
  let a51 := IntWord.const 41
  let a52 := a51.times a6
  let a53 := a50.times (IntWord.const 2500)
  let a54 := a53.bump b 81
  let a55 := a54.plus a52
  let a56 := IntWord.const percent
  let a57 := IntWord.const 1
  let a58 := a56.times a57
  let a59 := IntWord.const 3
  let a60 := a58.times a59
  let a61 := a60.times a0
  let a62 := a61.times a6
  let a63 := a7.minus a58
  let a64 := IntWord.const 231
  let a65 := a64.times a20
  let a66 := a5.times (IntWord.const 10000000)
  let a67 := a66.bump b 1
  let a68 := a67.minus a65
  let a69 := a6.times a68
  let a70 := a69.times a0
  let a71 := a1.times (IntWord.const 10000000)
  let a72 := a71.bump b 81
  let a73 := a72.bump b 1
  let a74 := a70.bump b 9
  let a75 := a73.plus a74
  let a76 := a63.times a75
  let a77 := a62.times (IntWord.const 10000000)
  let a78 := a77.bump b 9
  let a79 := a78.bump b 1
  let a80 := a79.plus a76
  let a81 := a19.times a80
  let a82 := a81.times a16
  let a83 := a6.times a46
  let a84 := a82.times (IntWord.const 80)
  let a85 := a84.bump b 1
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a87.minus a83
  let a89 := a55.times a88
  let a90 := a49.times (IntWord.const 160000000000000000000000)
  let a91 := a90.bump b 81
  let a92 := a91.bump b 9
  let a93 := a92.bump b 9
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.bump b 1
  let a97 := a96.bump b 1
  let a98 := a97.plus a89
  let a99 := IntWord.const 38
  let a100 := IntWord.const 1153
  let a101 := a100.times a6
  let a102 := a99.times (IntWord.const 400000)
  let a103 := a102.bump b 81
  let a104 := a103.plus a101
  let a105 := a6.times a104
  let a106 := a20.times a15
  let a107 := a106.times (IntWord.const 20000)
  let a108 := a107.bump b 9
  let a109 := a108.bump b 1
  let a110 := a109.minus a33
  let a111 := a109.minus a110
  let a112 := a105.times a111
  let a113 := a112.times a15
  let a114 := a113.times (IntWord.const 200000000)
  let a115 := a114.bump b 9
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a98.plus a117
  let a119 := a46.times a118
  let a120 := a110.times a16
  let a121 := IntWord.const 2023
  let a122 := a6.times a121
  let a123 := a122.times a15
  let a124 := a104.times a80
  let a125 := a124.times a15
  let a126 := a123.times (IntWord.const 1000000000000000000000)
  let a127 := a126.bump b 81
  let a128 := a127.bump b 9
  let a129 := a128.bump b 9
  let a130 := a129.bump b 1
  let a131 := a130.plus a125
  let a132 := a19.times a20
  let a133 := a132.times a15
  let a134 := a133.times (IntWord.const 20000)
  let a135 := a134.bump b 9
  let a136 := a135.bump b 1
  let a137 := a136.minus a110
  let a138 := a6.times a137
  let a139 := a131.bump b 1
  let a140 := a138.times (IntWord.const 500000000000000)
  let a141 := a140.bump b 81
  let a142 := a141.bump b 9
  let a143 := a139.plus a142
  let a144 := a120.times a143
  let a145 := a144.times (IntWord.const 16000000000)
  let a146 := a145.bump b 9
  let a147 := a146.bump b 1
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a119.plus a150
  let a152 := a33.minus a31
  let a153 := a16.times a15
  let a154 := a152.times a153
  let a155 := a154.times (IntWord.const 1600000000000000000000000000000000000000)
  let a156 := a155.bump b 81
  let a157 := a156.bump b 81
  let a158 := a157.bump b 9
  let a159 := a158.bump b 9
  let a160 := a159.bump b 9
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.bump b 1
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a151.plus a166
  let a168 := IntWord.const levy
  let a169 := a168.times a57
  let a170 := a19.times a6
  let a171 := a8.plus a170
  let a172 := IntWord.const 13
  let a173 := a172.times a20
  let a174 := a171.times (IntWord.const 8)
  let a175 := a174.bump b 1
  let a176 := a173.bump b 81
  let a177 := a175.minus a176
  let a178 := a6.times a177
  let a179 := a178.times (IntWord.const 1250000)
  let a180 := a179.bump b 9
  let a181 := a180.bump b 9
  let a182 := a75.bump b 81
  let a183 := a181.minus a182
  let a184 := a169.times a183
  let a185 := a184.times (IntWord.const 2000000000000000000000000000000000000000000000000000000000000000000000)
  let a186 := a185.bump b 81
  let a187 := a186.bump b 81
  let a188 := a187.bump b 81
  let a189 := a188.bump b 81
  let a190 := a189.bump b 9
  let a191 := a190.bump b 9
  let a192 := a191.bump b 9
  let a193 := a192.bump b 9
  let a194 := a193.bump b 9
  let a195 := a194.bump b 9
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a200.bump b 1
  let a202 := a201.bump b 1
  let a203 := a167.minus a202
  IntWord.pass b 567 a203

lemma cell3_ok (percent levy : ℕ) : Proves 3 100000 (cell3 percent levy) (fun u => 0 ≤ case3 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case3,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![81,9,1]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 100000
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 500000
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p20 := hr 2
  have p21 := p19.scale 100000
  have p22 := p21.lift 2
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := p7.lift 1
  have p25 := p24.add p0 (by decide +kernel)
  have p26 := p23.mul p25
  have p27 := p6.mul p26
  have p28 := p27.mul p20
  have p29 := p18.scale 20000
  have p30 := p29.lift 2
  have p31 := p30.lift 2
  have p32 := p28.lift 1
  have p33 := p31.sub p32 (by decide +kernel)
  have p34 := p33.mul p15
  have p35 := p17.lift 2
  have p36 := p35.lift 2
  have p37 := p34.scale 5
  have p38 := p37.lift 1
  have p39 := p36.add p38 (by decide +kernel)
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p41 := p40.mul p33
  have p42 := p41.mul p33
  have p43 := p39.scale 800000000
  have p44 := p43.lift 2
  have p45 := p44.lift 2
  have p46 := p45.sub p42 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p48 := p6.mul p47
  have p49 := p48.mul p16
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p52 := p51.mul p6
  have p53 := p50.scale 2500
  have p54 := p53.lift 0
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p58 := p56.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p60 := p58.mul p59
  have p61 := p60.mul p0
  have p62 := p61.mul p6
  have p63 := p7.sub p58 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p65 := p64.mul p20
  have p66 := p5.scale 10000000
  have p67 := p66.lift 2
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p6.mul p68
  have p70 := p69.mul p0
  have p71 := p1.scale 10000000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p70.lift 1
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p62.scale 10000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.add p76 (by decide +kernel)
  have p81 := p19.mul p80
  have p82 := p81.mul p16
  have p83 := p6.mul p46
  have p84 := p82.scale 80
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 2
  have p88 := p87.sub p83 (by decide +kernel)
  have p89 := p55.mul p88
  have p90 := p49.scale 160000000000000000000000
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.add p89 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p101 := p100.mul p6
  have p102 := p99.scale 400000
  have p103 := p102.lift 0
  have p104 := p103.add p101 (by decide +kernel)
  have p105 := p6.mul p104
  have p106 := p20.mul p15
  have p107 := p106.scale 20000
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p109.sub p33 (by decide +kernel)
  have p111 := p109.sub p110 (by decide +kernel)
  have p112 := p105.mul p111
  have p113 := p112.mul p15
  have p114 := p113.scale 200000000
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p98.add p117 (by decide +kernel)
  have p119 := p46.mul p118
  have p120 := p110.mul p16
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p122 := p6.mul p121
  have p123 := p122.mul p15
  have p124 := p104.mul p80
  have p125 := p124.mul p15
  have p126 := p123.scale 1000000000000000000000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.add p125 (by decide +kernel)
  have p132 := p19.mul p20
  have p133 := p132.mul p15
  have p134 := p133.scale 20000
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.sub p110 (by decide +kernel)
  have p138 := p6.mul p137
  have p139 := p131.lift 2
  have p140 := p138.scale 500000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p139.add p142 (by decide +kernel)
  have p144 := p120.mul p143
  have p145 := p144.scale 16000000000
  have p146 := p145.lift 1
  have p147 := p146.lift 2
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p119.add p150 (by decide +kernel)
  have p152 := p33.sub p31 (by decide +kernel)
  have p153 := p16.mul p15
  have p154 := p152.mul p153
  have p155 := p154.scale 1600000000000000000000000000000000000000
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p151.add p166 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p169 := p168.mul p57
  have p170 := p19.mul p6
  have p171 := p8.add p170 (by decide +kernel)
  have p172 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p173 := p172.mul p20
  have p174 := p171.scale 8
  have p175 := p174.lift 2
  have p176 := p173.lift 0
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p6.mul p177
  have p179 := p178.scale 1250000
  have p180 := p179.lift 1
  have p181 := p180.lift 1
  have p182 := p75.lift 0
  have p183 := p181.sub p182 (by decide +kernel)
  have p184 := p169.mul p183
  have p185 := p184.scale 2000000000000000000000000000000000000000000000000000000000000000000000
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 0
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 1
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p200.lift 2
  have p202 := p201.lift 2
  have p203 := p167.sub p202 (by decide +kernel)
  refine p203.yes (m:=567) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=81) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree3 : Tree 3 :=
  (.leaf 100000)

theorem pass3 : tree3.run (check cell3) ![(1428,2174),(0,8050),(0,62000)] = true := by
  decide +kernel

theorem result3 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,8050),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case3 δ z T p :=
  verify cell3 case3 cell3_ok _ pass3 hx sp

def cell5 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 337
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.aff b 45 (B 0).1 (B 0).2
  let a6 := IntWord.const 89
  let a7 := IntWord.const 12
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 2000)
  let a10 := a9.bump b 9
  let a11 := a10.plus a8
  let a12 := IntWord.const 81
  let a13 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a14 := a12.times a13
  let a15 := a11.times (IntWord.const 100)
  let a16 := a15.bump b 1
  let a17 := a14.bump b 9
  let a18 := a16.plus a17
  let a19 := a5.times a18
  let a20 := a19.times a13
  let a21 := a0.times (IntWord.const 1000000000000)
  let a22 := a21.bump b 45
  let a23 := a22.bump b 1
  let a24 := a23.bump b 1
  let a25 := a24.minus a20
  let a26 := a4.times (IntWord.const 10000000)
  let a27 := a26.bump b 45
  let a28 := a27.bump b 1
  let a29 := a28.bump b 1
  let a30 := a25.bump b 9
  let a31 := a29.plus a30
  let a32 := IntWord.const 7
  let a33 := a32.times a25
  let a34 := a33.times a25
  let a35 := a31.times (IntWord.const 200000000000000000)
  let a36 := a35.bump b 45
  let a37 := a36.bump b 1
  let a38 := a37.bump b 1
  let a39 := a38.minus a34
  let a40 := IntWord.const 27
  let a41 := a5.times a40
  let a42 := IntWord.const 103
  let a43 := IntWord.const 41
  let a44 := a43.times a5
  let a45 := a42.times (IntWord.const 2500)
  let a46 := a45.bump b 45
  let a47 := a46.plus a44
  let a48 := IntWord.const 2
  let a49 := IntWord.const percent
  let a50 := IntWord.const 1
  let a51 := a49.times a50
  let a52 := IntWord.const 3
  let a53 := a51.times a52
  let a54 := a53.times a0
  let a55 := a54.times a5
  let a56 := IntWord.const 1
  let a57 := a56.times (IntWord.const 100000)
  let a58 := a57.minus a51
  let a59 := IntWord.const 231
  let a60 := a59.times a13
  let a61 := a56.times (IntWord.const 10000000)
  let a62 := a61.bump b 1
  let a63 := a62.minus a60
  let a64 := a5.times a63
  let a65 := a64.times a0
  let a66 := a1.times (IntWord.const 10000000)
  let a67 := a66.bump b 45
  let a68 := a67.bump b 1
  let a69 := a65.bump b 9
  let a70 := a68.plus a69
  let a71 := a58.times a70
  let a72 := a55.times (IntWord.const 10000000)
  let a73 := a72.bump b 9
  let a74 := a73.bump b 1
  let a75 := a74.plus a71
  let a76 := a48.times a75
  let a77 := a5.times a39
  let a78 := a76.times (IntWord.const 200000000000000000)
  let a79 := a78.bump b 45
  let a80 := a79.bump b 45
  let a81 := a80.bump b 1
  let a82 := a81.bump b 1
  let a83 := a82.bump b 1
  let a84 := a83.minus a77
  let a85 := a47.times a84
  let a86 := a41.times (IntWord.const 400000000000000000000000000000000000000)
  let a87 := a86.bump b 45
  let a88 := a87.bump b 45
  let a89 := a88.bump b 45
  let a90 := a89.bump b 9
  let a91 := a90.bump b 9
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.plus a85
  let a97 := IntWord.const 38
  let a98 := IntWord.const 1153
  let a99 := a98.times a5
  let a100 := a97.times (IntWord.const 400000)
  let a101 := a100.bump b 45
  let a102 := a101.plus a99
  let a103 := a5.times a102
  let a104 := a13.times (IntWord.const 1000000000000)
  let a105 := a104.bump b 45
  let a106 := a105.bump b 9
  let a107 := a106.bump b 1
  let a108 := a107.minus a25
  let a109 := a107.minus a108
  let a110 := a103.times a109
  let a111 := a110.times (IntWord.const 10000000000000000)
  let a112 := a111.bump b 45
  let a113 := a112.bump b 9
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a96.plus a115
  let a117 := a39.times a116
  let a118 := IntWord.const 2023
  let a119 := a5.times a118
  let a120 := a102.times a75
  let a121 := a119.times (IntWord.const 1000000000000000000000)
  let a122 := a121.bump b 45
  let a123 := a122.bump b 9
  let a124 := a123.bump b 9
  let a125 := a124.bump b 1
  let a126 := a125.plus a120
  let a127 := a48.times a13
  let a128 := a127.times (IntWord.const 1000000000000)
  let a129 := a128.bump b 45
  let a130 := a129.bump b 9
  let a131 := a130.bump b 1
  let a132 := a131.minus a108
  let a133 := a5.times a132
  let a134 := a126.bump b 1
  let a135 := a133.times (IntWord.const 10000000)
  let a136 := a135.bump b 9
  let a137 := a134.plus a136
  let a138 := a108.times a137
  let a139 := a138.times (IntWord.const 2000000000000000000000000000000000)
  let a140 := a139.bump b 45
  let a141 := a140.bump b 45
  let a142 := a141.bump b 45
  let a143 := a142.bump b 9
  let a144 := a143.bump b 1
  let a145 := a144.bump b 1
  let a146 := a145.bump b 1
  let a147 := a146.bump b 1
  let a148 := a117.plus a147
  let a149 := a25.minus a24
  let a150 := a149.times (IntWord.const 200000000000000000000000000000000000000000000000000000000000000)
  let a151 := a150.bump b 45
  let a152 := a151.bump b 45
  let a153 := a152.bump b 45
  let a154 := a153.bump b 45
  let a155 := a154.bump b 45
  let a156 := a155.bump b 9
  let a157 := a156.bump b 9
  let a158 := a157.bump b 9
  let a159 := a158.bump b 1
  let a160 := a159.bump b 1
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.bump b 1
  let a165 := a148.plus a164
  let a166 := IntWord.const levy
  let a167 := a166.times a50
  let a168 := a48.times a5
  let a169 := a57.bump b 45
  let a170 := a169.plus a168
  let a171 := IntWord.const 13
  let a172 := a171.times a13
  let a173 := a170.times (IntWord.const 8)
  let a174 := a173.bump b 1
  let a175 := a172.bump b 45
  let a176 := a174.minus a175
  let a177 := a5.times a176
  let a178 := a177.times (IntWord.const 1250000)
  let a179 := a178.bump b 9
  let a180 := a179.bump b 9
  let a181 := a70.bump b 45
  let a182 := a180.minus a181
  let a183 := a167.times a182
  let a184 := a183.times (IntWord.const 2000000000000000000000000000000000000000000000000000000000)
  let a185 := a184.bump b 45
  let a186 := a185.bump b 45
  let a187 := a186.bump b 45
  let a188 := a187.bump b 45
  let a189 := a188.bump b 9
  let a190 := a189.bump b 9
  let a191 := a190.bump b 1
  let a192 := a191.bump b 1
  let a193 := a192.bump b 1
  let a194 := a193.bump b 1
  let a195 := a194.bump b 1
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a165.minus a197
  IntWord.pass b 315 a198

lemma cell5_ok (percent levy : ℕ) : Proves 3 100000 (cell5 percent levy) (fun u => 0 ≤ case5 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case5,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![45,9,1]
  let b := 337
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := hr 0
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 2000
  have p10 := p9.lift 1
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p13 := hr 2
  have p14 := p12.mul p13
  have p15 := p11.scale 100
  have p16 := p15.lift 2
  have p17 := p14.lift 1
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p5.mul p18
  have p20 := p19.mul p13
  have p21 := p0.scale 1000000000000
  have p22 := p21.lift 0
  have p23 := p22.lift 2
  have p24 := p23.lift 2
  have p25 := p24.sub p20 (by decide +kernel)
  have p26 := p4.scale 10000000
  have p27 := p26.lift 0
  have p28 := p27.lift 2
  have p29 := p28.lift 2
  have p30 := p25.lift 1
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p33 := p32.mul p25
  have p34 := p33.mul p25
  have p35 := p31.scale 200000000000000000
  have p36 := p35.lift 0
  have p37 := p36.lift 2
  have p38 := p37.lift 2
  have p39 := p38.sub p34 (by decide +kernel)
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p41 := p5.mul p40
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p44 := p43.mul p5
  have p45 := p42.scale 2500
  have p46 := p45.lift 0
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p51 := p49.mul p50
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p53 := p51.mul p52
  have p54 := p53.mul p0
  have p55 := p54.mul p5
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p57 := p56.scale 100000
  have p58 := p57.sub p51 (by decide +kernel)
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p60 := p59.mul p13
  have p61 := p56.scale 10000000
  have p62 := p61.lift 2
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p5.mul p63
  have p65 := p64.mul p0
  have p66 := p1.scale 10000000
  have p67 := p66.lift 0
  have p68 := p67.lift 2
  have p69 := p65.lift 1
  have p70 := p68.add p69 (by decide +kernel)
  have p71 := p58.mul p70
  have p72 := p55.scale 10000000
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.add p71 (by decide +kernel)
  have p76 := p48.mul p75
  have p77 := p5.mul p39
  have p78 := p76.scale 200000000000000000
  have p79 := p78.lift 0
  have p80 := p79.lift 0
  have p81 := p80.lift 2
  have p82 := p81.lift 2
  have p83 := p82.lift 2
  have p84 := p83.sub p77 (by decide +kernel)
  have p85 := p47.mul p84
  have p86 := p41.scale 400000000000000000000000000000000000000
  have p87 := p86.lift 0
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.add p85 (by decide +kernel)
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p99 := p98.mul p5
  have p100 := p97.scale 400000
  have p101 := p100.lift 0
  have p102 := p101.add p99 (by decide +kernel)
  have p103 := p5.mul p102
  have p104 := p13.scale 1000000000000
  have p105 := p104.lift 0
  have p106 := p105.lift 1
  have p107 := p106.lift 2
  have p108 := p107.sub p25 (by decide +kernel)
  have p109 := p107.sub p108 (by decide +kernel)
  have p110 := p103.mul p109
  have p111 := p110.scale 10000000000000000
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 2
  have p116 := p96.add p115 (by decide +kernel)
  have p117 := p39.mul p116
  have p118 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p119 := p5.mul p118
  have p120 := p102.mul p75
  have p121 := p119.scale 1000000000000000000000
  have p122 := p121.lift 0
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p125.add p120 (by decide +kernel)
  have p127 := p48.mul p13
  have p128 := p127.scale 1000000000000
  have p129 := p128.lift 0
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.sub p108 (by decide +kernel)
  have p133 := p5.mul p132
  have p134 := p126.lift 2
  have p135 := p133.scale 10000000
  have p136 := p135.lift 1
  have p137 := p134.add p136 (by decide +kernel)
  have p138 := p108.mul p137
  have p139 := p138.scale 2000000000000000000000000000000000
  have p140 := p139.lift 0
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p143.lift 2
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p146.lift 2
  have p148 := p117.add p147 (by decide +kernel)
  have p149 := p25.sub p24 (by decide +kernel)
  have p150 := p149.scale 200000000000000000000000000000000000000000000000000000000000000
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 0
  have p155 := p154.lift 0
  have p156 := p155.lift 1
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 2
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p148.add p164 (by decide +kernel)
  have p166 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p167 := p166.mul p50
  have p168 := p48.mul p5
  have p169 := p57.lift 0
  have p170 := p169.add p168 (by decide +kernel)
  have p171 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p172 := p171.mul p13
  have p173 := p170.scale 8
  have p174 := p173.lift 2
  have p175 := p172.lift 0
  have p176 := p174.sub p175 (by decide +kernel)
  have p177 := p5.mul p176
  have p178 := p177.scale 1250000
  have p179 := p178.lift 1
  have p180 := p179.lift 1
  have p181 := p70.lift 0
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p167.mul p182
  have p184 := p183.scale 2000000000000000000000000000000000000000000000000000000000
  have p185 := p184.lift 0
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 1
  have p190 := p189.lift 1
  have p191 := p190.lift 2
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p165.sub p197 (by decide +kernel)
  refine p198.yes (m:=315) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree5 : Tree 3 :=
  (Bits.readTree 1 0x32054dc8000010079183)

theorem pass5 : tree5.run (check cell5) ![(1428,2174),(8050,14400),(0,62000)] = true := by
  decide +kernel

theorem result5 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(8050,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case5 δ z T p :=
  verify cell5 case5 cell5_ok _ pass5 hx sp

def cell6 (B : Block 3) : Bool :=
  let b := 395
  let a0 := IntWord.aff b 45 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 5 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 27
  let a6 := IntWord.const 103
  let a7 := IntWord.const 41
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 2500)
  let a10 := a9.bump b 45
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 200000000000000)
  let a14 := a13.bump b 45
  let a15 := a14.bump b 45
  let a16 := a15.bump b 5
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 2023
  let a21 := IntWord.const 38
  let a22 := IntWord.const 1153
  let a23 := a22.times a0
  let a24 := a21.times (IntWord.const 400000)
  let a25 := a24.bump b 45
  let a26 := a25.plus a23
  let a27 := a26.times a4
  let a28 := a20.times (IntWord.const 100000000000000)
  let a29 := a28.bump b 45
  let a30 := a29.bump b 45
  let a31 := a30.bump b 5
  let a32 := a31.plus a27
  let a33 := a32.bump b 1
  let a34 := a19.times (IntWord.const 1000000000000)
  let a35 := a34.bump b 45
  let a36 := a35.bump b 45
  let a37 := a36.bump b 5
  let a38 := a33.plus a37
  let a39 := a19.times a38
  let a40 := a18.bump b 1
  let a41 := a40.bump b 1
  let a42 := a39.times (IntWord.const 5000)
  let a43 := a42.bump b 45
  let a44 := a43.bump b 5
  let a45 := a41.plus a44
  let a46 := a0.times a45
  let a47 := IntWord.const 1
  let a48 := a47.times (IntWord.const 100000)
  let a49 := a48.bump b 45
  let a50 := a49.minus a0
  let a51 := IntWord.const 2
  let a52 := a51.times a3
  let a53 := a47.times (IntWord.const 50000000000)
  let a54 := a53.bump b 45
  let a55 := a54.bump b 5
  let a56 := a55.minus a52
  let a57 := a50.times a56
  let a58 := a57.times a57
  let a59 := a46.times a58
  let a60 := a19.times a57
  let a61 := IntWord.const 8
  let a62 := a61.times a3
  let a63 := IntWord.const 29
  let a64 := a63.times a0
  let a65 := a64.times (IntWord.const 100000)
  let a66 := a65.bump b 5
  let a67 := a62.plus a66
  let a68 := a67.times a3
  let a69 := IntWord.const 17
  let a70 := a69.times a0
  let a71 := a70.times (IntWord.const 25000000000000)
  let a72 := a71.bump b 45
  let a73 := a72.bump b 5
  let a74 := a73.bump b 5
  let a75 := a68.plus a74
  let a76 := a57.times a75
  let a77 := IntWord.const 429
  let a78 := a77.times a0
  let a79 := a1.times (IntWord.const 100000)
  let a80 := a79.bump b 1
  let a81 := a80.plus a19
  let a82 := a47.times (IntWord.const 10000000000)
  let a83 := a82.bump b 45
  let a84 := a83.bump b 5
  let a85 := a84.plus a3
  let a86 := a81.times a85
  let a87 := a78.times a86
  let a88 := a87.times a19
  let a89 := a76.bump b 1
  let a90 := a89.bump b 1
  let a91 := a88.times (IntWord.const 1250000000)
  let a92 := a91.bump b 45
  let a93 := a92.bump b 45
  let a94 := a93.bump b 5
  let a95 := a94.bump b 5
  let a96 := a90.plus a95
  let a97 := a57.times (IntWord.const 2500000000000000000000)
  let a98 := a97.bump b 45
  let a99 := a98.bump b 45
  let a100 := a99.bump b 5
  let a101 := a100.bump b 5
  let a102 := a101.bump b 1
  let a103 := a102.bump b 1
  let a104 := a103.minus a96
  let a105 := a3.times a104
  let a106 := a60.times (IntWord.const 250000000000000000000000000)
  let a107 := a106.bump b 45
  let a108 := a107.bump b 45
  let a109 := a108.bump b 45
  let a110 := a109.bump b 5
  let a111 := a110.bump b 5
  let a112 := a111.bump b 5
  let a113 := a112.bump b 1
  let a114 := a113.plus a105
  let a115 := a0.times a114
  let a116 := a20.times a57
  let a117 := a116.times (IntWord.const 25000000000000000000000000000)
  let a118 := a117.bump b 45
  let a119 := a118.bump b 45
  let a120 := a119.bump b 45
  let a121 := a120.bump b 5
  let a122 := a121.bump b 5
  let a123 := a122.bump b 5
  let a124 := a123.bump b 1
  let a125 := a124.bump b 1
  let a126 := a125.plus a114
  let a127 := a115.times a126
  let a128 := a59.times (IntWord.const 12500000000000000000000000000000000000)
  let a129 := a128.bump b 45
  let a130 := a129.bump b 45
  let a131 := a130.bump b 45
  let a132 := a131.bump b 5
  let a133 := a132.bump b 5
  let a134 := a133.bump b 5
  let a135 := a134.bump b 5
  let a136 := a135.bump b 1
  let a137 := a136.bump b 1
  let a138 := a137.minus a127
  let a139 := a3.times a57
  let a140 := a139.times (IntWord.const 2500000000000000000000)
  let a141 := a140.bump b 45
  let a142 := a141.bump b 45
  let a143 := a142.bump b 5
  let a144 := a143.bump b 5
  let a145 := a144.bump b 1
  let a146 := a145.bump b 1
  let a147 := a105.minus a146
  let a148 := a147.times a57
  let a149 := a148.times (IntWord.const 2500000000000000000000000000000000000)
  let a150 := a149.bump b 45
  let a151 := a150.bump b 45
  let a152 := a151.bump b 45
  let a153 := a152.bump b 45
  let a154 := a153.bump b 5
  let a155 := a154.bump b 5
  let a156 := a155.bump b 5
  let a157 := a156.bump b 1
  let a158 := a157.bump b 1
  let a159 := a138.plus a158
  IntWord.pass b 540 a159

lemma cell6_ok : Proves 3 100000 cell6 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) 0) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![45,5,1]
  let b := 395
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 2500
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 200000000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p23 := p22.mul p0
  have p24 := p21.scale 400000
  have p25 := p24.lift 0
  have p26 := p25.add p23 (by decide +kernel)
  have p27 := p26.mul p4
  have p28 := p20.scale 100000000000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.lift 1
  have p32 := p31.add p27 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 1000000000000
  have p35 := p34.lift 0
  have p36 := p35.lift 0
  have p37 := p36.lift 1
  have p38 := p33.add p37 (by decide +kernel)
  have p39 := p19.mul p38
  have p40 := p18.lift 2
  have p41 := p40.lift 2
  have p42 := p39.scale 5000
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p0.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p48 := p47.scale 100000
  have p49 := p48.lift 0
  have p50 := p49.sub p0 (by decide +kernel)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p52 := p51.mul p3
  have p53 := p47.scale 50000000000
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.sub p52 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.mul p57
  have p59 := p46.mul p58
  have p60 := p19.mul p57
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p62 := p61.mul p3
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p64 := p63.mul p0
  have p65 := p64.scale 100000
  have p66 := p65.lift 1
  have p67 := p62.add p66 (by decide +kernel)
  have p68 := p67.mul p3
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p70 := p69.mul p0
  have p71 := p70.scale 25000000000000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p68.add p74 (by decide +kernel)
  have p76 := p57.mul p75
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p78 := p77.mul p0
  have p79 := p1.scale 100000
  have p80 := p79.lift 2
  have p81 := p80.add p19 (by decide +kernel)
  have p82 := p47.scale 10000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 1
  have p85 := p84.add p3 (by decide +kernel)
  have p86 := p81.mul p85
  have p87 := p78.mul p86
  have p88 := p87.mul p19
  have p89 := p76.lift 2
  have p90 := p89.lift 2
  have p91 := p88.scale 1250000000
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 1
  have p96 := p90.add p95 (by decide +kernel)
  have p97 := p57.scale 2500000000000000000000
  have p98 := p97.lift 0
  have p99 := p98.lift 0
  have p100 := p99.lift 1
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.sub p96 (by decide +kernel)
  have p105 := p3.mul p104
  have p106 := p60.scale 250000000000000000000000000
  have p107 := p106.lift 0
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 1
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.add p105 (by decide +kernel)
  have p115 := p0.mul p114
  have p116 := p20.mul p57
  have p117 := p116.scale 25000000000000000000000000000
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 2
  have p125 := p124.lift 2
  have p126 := p125.add p114 (by decide +kernel)
  have p127 := p115.mul p126
  have p128 := p59.scale 12500000000000000000000000000000000000
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.sub p127 (by decide +kernel)
  have p139 := p3.mul p57
  have p140 := p139.scale 2500000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p105.sub p146 (by decide +kernel)
  have p148 := p147.mul p57
  have p149 := p148.scale 2500000000000000000000000000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 1
  have p157 := p156.lift 2
  have p158 := p157.lift 2
  have p159 := p138.add p158 (by decide +kernel)
  refine p159.yes (m:=540) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass6 : cell6 ![(1428,2174),(0,248000),(0,62000)] = true := by decide +kernel

theorem result6 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T 0 :=
  cell6_ok _ _ hx pass6

def cell7 (B : Block 3) : Bool :=
  let b := 395
  let a0 := IntWord.aff b 45 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 5 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 27
  let a6 := IntWord.const 103
  let a7 := IntWord.const 41
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 2500)
  let a10 := a9.bump b 45
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 200000000000000)
  let a14 := a13.bump b 45
  let a15 := a14.bump b 45
  let a16 := a15.bump b 5
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 2023
  let a21 := IntWord.const 38
  let a22 := IntWord.const 1153
  let a23 := a22.times a0
  let a24 := a21.times (IntWord.const 400000)
  let a25 := a24.bump b 45
  let a26 := a25.plus a23
  let a27 := a26.times a4
  let a28 := a20.times (IntWord.const 100000000000000)
  let a29 := a28.bump b 45
  let a30 := a29.bump b 45
  let a31 := a30.bump b 5
  let a32 := a31.plus a27
  let a33 := a32.bump b 1
  let a34 := a19.times (IntWord.const 1000000000000)
  let a35 := a34.bump b 45
  let a36 := a35.bump b 45
  let a37 := a36.bump b 5
  let a38 := a33.plus a37
  let a39 := a19.times a38
  let a40 := a18.bump b 1
  let a41 := a40.bump b 1
  let a42 := a39.times (IntWord.const 5000)
  let a43 := a42.bump b 45
  let a44 := a43.bump b 5
  let a45 := a41.plus a44
  let a46 := a0.times a45
  let a47 := IntWord.const 1
  let a48 := a47.times (IntWord.const 100000)
  let a49 := a48.bump b 45
  let a50 := a49.minus a0
  let a51 := IntWord.const 2
  let a52 := a51.times a3
  let a53 := a47.times (IntWord.const 50000000000)
  let a54 := a53.bump b 45
  let a55 := a54.bump b 5
  let a56 := a55.minus a52
  let a57 := a50.times a56
  let a58 := a57.times a57
  let a59 := a46.times a58
  let a60 := IntWord.const 8
  let a61 := a60.times a3
  let a62 := IntWord.const 29
  let a63 := a62.times a0
  let a64 := a63.times (IntWord.const 100000)
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := a66.times a3
  let a68 := IntWord.const 17
  let a69 := a68.times a0
  let a70 := a69.times (IntWord.const 25000000000000)
  let a71 := a70.bump b 45
  let a72 := a71.bump b 5
  let a73 := a72.bump b 5
  let a74 := a67.plus a73
  let a75 := a57.times a74
  let a76 := IntWord.const 429
  let a77 := a76.times a0
  let a78 := a1.times (IntWord.const 100000)
  let a79 := a78.bump b 1
  let a80 := a79.plus a19
  let a81 := a47.times (IntWord.const 10000000000)
  let a82 := a81.bump b 45
  let a83 := a82.bump b 5
  let a84 := a83.plus a3
  let a85 := a80.times a84
  let a86 := a77.times a85
  let a87 := a86.times a19
  let a88 := a75.bump b 1
  let a89 := a88.bump b 1
  let a90 := a87.times (IntWord.const 1250000000)
  let a91 := a90.bump b 45
  let a92 := a91.bump b 45
  let a93 := a92.bump b 5
  let a94 := a93.bump b 5
  let a95 := a89.plus a94
  let a96 := a57.times (IntWord.const 2500000000000000000000)
  let a97 := a96.bump b 45
  let a98 := a97.bump b 45
  let a99 := a98.bump b 5
  let a100 := a99.bump b 5
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a102.minus a95
  let a104 := a3.times a103
  let a105 := a0.times a85
  let a106 := a105.times a19
  let a107 := a106.times (IntWord.const 12500000000000000000000)
  let a108 := a107.bump b 45
  let a109 := a108.bump b 45
  let a110 := a109.bump b 45
  let a111 := a110.bump b 5
  let a112 := a111.bump b 5
  let a113 := a112.bump b 5
  let a114 := a104.minus a113
  let a115 := a0.times a114
  let a116 := a20.times a57
  let a117 := a116.times (IntWord.const 25000000000000000000000000000)
  let a118 := a117.bump b 45
  let a119 := a118.bump b 45
  let a120 := a119.bump b 45
  let a121 := a120.bump b 5
  let a122 := a121.bump b 5
  let a123 := a122.bump b 5
  let a124 := a123.bump b 1
  let a125 := a124.bump b 1
  let a126 := a125.plus a114
  let a127 := a115.times a126
  let a128 := a59.times (IntWord.const 12500000000000000000000000000000000000)
  let a129 := a128.bump b 45
  let a130 := a129.bump b 45
  let a131 := a130.bump b 45
  let a132 := a131.bump b 5
  let a133 := a132.bump b 5
  let a134 := a133.bump b 5
  let a135 := a134.bump b 5
  let a136 := a135.bump b 1
  let a137 := a136.bump b 1
  let a138 := a137.minus a127
  let a139 := a3.times a57
  let a140 := a139.times (IntWord.const 2500000000000000000000)
  let a141 := a140.bump b 45
  let a142 := a141.bump b 45
  let a143 := a142.bump b 5
  let a144 := a143.bump b 5
  let a145 := a144.bump b 1
  let a146 := a145.bump b 1
  let a147 := a114.minus a146
  let a148 := a147.times a57
  let a149 := a148.times (IntWord.const 2500000000000000000000000000000000000)
  let a150 := a149.bump b 45
  let a151 := a150.bump b 45
  let a152 := a151.bump b 45
  let a153 := a152.bump b 45
  let a154 := a153.bump b 5
  let a155 := a154.bump b 5
  let a156 := a155.bump b 5
  let a157 := a156.bump b 1
  let a158 := a157.bump b 1
  let a159 := a138.plus a158
  IntWord.pass b 540 a159

lemma cell7_ok : Proves 3 100000 cell7 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) (u 2)) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![45,5,1]
  let b := 395
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 2500
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 200000000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p23 := p22.mul p0
  have p24 := p21.scale 400000
  have p25 := p24.lift 0
  have p26 := p25.add p23 (by decide +kernel)
  have p27 := p26.mul p4
  have p28 := p20.scale 100000000000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.lift 1
  have p32 := p31.add p27 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 1000000000000
  have p35 := p34.lift 0
  have p36 := p35.lift 0
  have p37 := p36.lift 1
  have p38 := p33.add p37 (by decide +kernel)
  have p39 := p19.mul p38
  have p40 := p18.lift 2
  have p41 := p40.lift 2
  have p42 := p39.scale 5000
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p0.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p48 := p47.scale 100000
  have p49 := p48.lift 0
  have p50 := p49.sub p0 (by decide +kernel)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p52 := p51.mul p3
  have p53 := p47.scale 50000000000
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.sub p52 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.mul p57
  have p59 := p46.mul p58
  have p60 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p61 := p60.mul p3
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p63 := p62.mul p0
  have p64 := p63.scale 100000
  have p65 := p64.lift 1
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := p66.mul p3
  have p68 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p69 := p68.mul p0
  have p70 := p69.scale 25000000000000
  have p71 := p70.lift 0
  have p72 := p71.lift 1
  have p73 := p72.lift 1
  have p74 := p67.add p73 (by decide +kernel)
  have p75 := p57.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p77 := p76.mul p0
  have p78 := p1.scale 100000
  have p79 := p78.lift 2
  have p80 := p79.add p19 (by decide +kernel)
  have p81 := p47.scale 10000000000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.add p3 (by decide +kernel)
  have p85 := p80.mul p84
  have p86 := p77.mul p85
  have p87 := p86.mul p19
  have p88 := p75.lift 2
  have p89 := p88.lift 2
  have p90 := p87.scale 1250000000
  have p91 := p90.lift 0
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p93.lift 1
  have p95 := p89.add p94 (by decide +kernel)
  have p96 := p57.scale 2500000000000000000000
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p98.lift 1
  have p100 := p99.lift 1
  have p101 := p100.lift 2
  have p102 := p101.lift 2
  have p103 := p102.sub p95 (by decide +kernel)
  have p104 := p3.mul p103
  have p105 := p0.mul p85
  have p106 := p105.mul p19
  have p107 := p106.scale 12500000000000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 1
  have p113 := p112.lift 1
  have p114 := p104.sub p113 (by decide +kernel)
  have p115 := p0.mul p114
  have p116 := p20.mul p57
  have p117 := p116.scale 25000000000000000000000000000
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 2
  have p125 := p124.lift 2
  have p126 := p125.add p114 (by decide +kernel)
  have p127 := p115.mul p126
  have p128 := p59.scale 12500000000000000000000000000000000000
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.sub p127 (by decide +kernel)
  have p139 := p3.mul p57
  have p140 := p139.scale 2500000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p114.sub p146 (by decide +kernel)
  have p148 := p147.mul p57
  have p149 := p148.scale 2500000000000000000000000000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 1
  have p157 := p156.lift 2
  have p158 := p157.lift 2
  have p159 := p138.add p158 (by decide +kernel)
  refine p159.yes (m:=540) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass7 : cell7 ![(1428,2174),(0,248000),(0,62000)] = true := by decide +kernel

theorem result7 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T T :=
  cell7_ok _ _ hx pass7

def cell8 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 173
  let a0 := IntWord.const 2
  let a1 := IntWord.const 53
  let a2 := IntWord.aff b 10 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := IntWord.const 59
  let a5 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a6 := a4.times a5
  let a7 := a6.times a5
  let a8 := a3.times (IntWord.const 200000)
  let a9 := a8.bump b 2
  let a10 := a9.bump b 2
  let a11 := a7.bump b 10
  let a12 := a10.plus a11
  let a13 := a0.times (IntWord.const 500000000000)
  let a14 := a13.bump b 10
  let a15 := a14.bump b 2
  let a16 := a15.bump b 2
  let a17 := a16.minus a12
  let a18 := IntWord.const 27
  let a19 := a2.times a18
  let a20 := IntWord.const percent
  let a21 := IntWord.const 1
  let a22 := a20.times a21
  let a23 := IntWord.const 103
  let a24 := IntWord.const 41
  let a25 := a24.times a2
  let a26 := a23.times (IntWord.const 2500)
  let a27 := a26.bump b 10
  let a28 := a27.plus a25
  let a29 := a22.times a28
  let a30 := a29.times a2
  let a31 := IntWord.const 4
  let a32 := a31.times a5
  let a33 := a0.times a5
  let a34 := a33.times a5
  let a35 := a32.times (IntWord.const 100000)
  let a36 := a35.bump b 2
  let a37 := a36.minus a34
  let a38 := a30.times a37
  let a39 := a19.times (IntWord.const 20000000000000000000)
  let a40 := a39.bump b 10
  let a41 := a40.bump b 2
  let a42 := a41.bump b 2
  let a43 := a42.plus a38
  let a44 := IntWord.const 1
  let a45 := a44.times (IntWord.const 100000)
  let a46 := a45.minus a22
  let a47 := IntWord.const 241
  let a48 := a5.times a5
  let a49 := IntWord.const 231
  let a50 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a51 := a49.times a50
  let a52 := a44.times (IntWord.const 10000000)
  let a53 := a52.bump b 1
  let a54 := a53.minus a51
  let a55 := a2.times a54
  let a56 := a55.times a5
  let a57 := a48.times (IntWord.const 10000000)
  let a58 := a57.bump b 10
  let a59 := a58.bump b 1
  let a60 := a56.bump b 2
  let a61 := a59.plus a60
  let a62 := a47.times a61
  let a63 := a33.times (IntWord.const 100000)
  let a64 := a63.bump b 2
  let a65 := a64.plus a48
  let a66 := a65.times a2
  let a67 := a66.times (IntWord.const 25000)
  let a68 := a67.bump b 1
  let a69 := a62.minus a68
  let a70 := a28.times a69
  let a71 := IntWord.const 38
  let a72 := IntWord.const 1153
  let a73 := a72.times a2
  let a74 := a71.times (IntWord.const 400000)
  let a75 := a74.bump b 10
  let a76 := a75.plus a73
  let a77 := a2.times a76
  let a78 := IntWord.const 23
  let a79 := a78.times a2
  let a80 := a5.times (IntWord.const 10)
  let a81 := a80.bump b 10
  let a82 := a79.bump b 2
  let a83 := a81.minus a82
  let a84 := a77.times a83
  let a85 := a70.bump b 10
  let a86 := a84.times (IntWord.const 12500000)
  let a87 := a86.bump b 2
  let a88 := a87.bump b 1
  let a89 := a85.plus a88
  let a90 := a46.times a89
  let a91 := a43.times (IntWord.const 25000)
  let a92 := a91.bump b 10
  let a93 := a92.bump b 1
  let a94 := a93.plus a90
  let a95 := a17.times a94
  let a96 := a2.times a12
  let a97 := IntWord.const 2023
  let a98 := IntWord.const 9
  let a99 := a98.times a5
  let a100 := a97.times (IntWord.const 500)
  let a101 := a100.bump b 2
  let a102 := a101.minus a99
  let a103 := a96.times a102
  let a104 := a103.times (IntWord.const 25000000000000000000)
  let a105 := a104.bump b 10
  let a106 := a105.bump b 10
  let a107 := a106.bump b 2
  let a108 := a107.bump b 1
  let a109 := a95.plus a108
  let a110 := a12.times (IntWord.const 1250000000000000000000000000000)
  let a111 := a110.bump b 10
  let a112 := a111.bump b 10
  let a113 := a112.bump b 10
  let a114 := a113.bump b 2
  let a115 := a114.bump b 2
  let a116 := a115.bump b 1
  let a117 := a109.minus a116
  let a118 := IntWord.const levy
  let a119 := a118.times a21
  let a120 := a0.times a2
  let a121 := a45.bump b 10
  let a122 := a121.plus a120
  let a123 := IntWord.const 13
  let a124 := a123.times a50
  let a125 := a122.times (IntWord.const 8)
  let a126 := a125.bump b 1
  let a127 := a124.bump b 10
  let a128 := a126.minus a127
  let a129 := a2.times a128
  let a130 := a129.times (IntWord.const 1250000)
  let a131 := a130.bump b 2
  let a132 := a131.bump b 2
  let a133 := a61.bump b 10
  let a134 := a132.minus a133
  let a135 := a119.times a134
  let a136 := a135.times (IntWord.const 62500000000000000000)
  let a137 := a136.bump b 10
  let a138 := a137.bump b 10
  let a139 := a138.bump b 2
  let a140 := a139.bump b 2
  let a141 := a117.minus a140
  IntWord.pass b 50 a141

lemma cell8_ok (percent levy : ℕ) : Proves 3 100000 (cell8 percent levy) (fun u => 0 ≤ rebate (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![10,2,1]
  let b := 173
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 53 25 2.12 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 59 50 1.18 (by norm_num)
  have p5 := hr 1
  have p6 := p4.mul p5
  have p7 := p6.mul p5
  have p8 := p3.scale 200000
  have p9 := p8.lift 1
  have p10 := p9.lift 1
  have p11 := p7.lift 0
  have p12 := p10.add p11 (by decide +kernel)
  have p13 := p0.scale 500000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 1
  have p16 := p15.lift 1
  have p17 := p16.sub p12 (by decide +kernel)
  have p18 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p19 := p2.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p22 := p20.mul p21
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p25 := p24.mul p2
  have p26 := p23.scale 2500
  have p27 := p26.lift 0
  have p28 := p27.add p25 (by decide +kernel)
  have p29 := p22.mul p28
  have p30 := p29.mul p2
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 4 1 4 (by norm_num)
  have p32 := p31.mul p5
  have p33 := p0.mul p5
  have p34 := p33.mul p5
  have p35 := p32.scale 100000
  have p36 := p35.lift 1
  have p37 := p36.sub p34 (by decide +kernel)
  have p38 := p30.mul p37
  have p39 := p19.scale 20000000000000000000
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p41.lift 1
  have p43 := p42.add p38 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p45 := p44.scale 100000
  have p46 := p45.sub p22 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 241 250 0.964 (by norm_num)
  have p48 := p5.mul p5
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p50 := hr 2
  have p51 := p49.mul p50
  have p52 := p44.scale 10000000
  have p53 := p52.lift 2
  have p54 := p53.sub p51 (by decide +kernel)
  have p55 := p2.mul p54
  have p56 := p55.mul p5
  have p57 := p48.scale 10000000
  have p58 := p57.lift 0
  have p59 := p58.lift 2
  have p60 := p56.lift 1
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p47.mul p61
  have p63 := p33.scale 100000
  have p64 := p63.lift 1
  have p65 := p64.add p48 (by decide +kernel)
  have p66 := p65.mul p2
  have p67 := p66.scale 25000
  have p68 := p67.lift 2
  have p69 := p62.sub p68 (by decide +kernel)
  have p70 := p28.mul p69
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p73 := p72.mul p2
  have p74 := p71.scale 400000
  have p75 := p74.lift 0
  have p76 := p75.add p73 (by decide +kernel)
  have p77 := p2.mul p76
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 23 10 2.3 (by norm_num)
  have p79 := p78.mul p2
  have p80 := p5.scale 10
  have p81 := p80.lift 0
  have p82 := p79.lift 1
  have p83 := p81.sub p82 (by decide +kernel)
  have p84 := p77.mul p83
  have p85 := p70.lift 0
  have p86 := p84.scale 12500000
  have p87 := p86.lift 1
  have p88 := p87.lift 2
  have p89 := p85.add p88 (by decide +kernel)
  have p90 := p46.mul p89
  have p91 := p43.scale 25000
  have p92 := p91.lift 0
  have p93 := p92.lift 2
  have p94 := p93.add p90 (by decide +kernel)
  have p95 := p17.mul p94
  have p96 := p2.mul p12
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p99 := p98.mul p5
  have p100 := p97.scale 500
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p96.mul p102
  have p104 := p103.scale 25000000000000000000
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p95.add p108 (by decide +kernel)
  have p110 := p12.scale 1250000000000000000000000000000
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p109.sub p116 (by decide +kernel)
  have p118 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p119 := p118.mul p21
  have p120 := p0.mul p2
  have p121 := p45.lift 0
  have p122 := p121.add p120 (by decide +kernel)
  have p123 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p124 := p123.mul p50
  have p125 := p122.scale 8
  have p126 := p125.lift 2
  have p127 := p124.lift 0
  have p128 := p126.sub p127 (by decide +kernel)
  have p129 := p2.mul p128
  have p130 := p129.scale 1250000
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p61.lift 0
  have p134 := p132.sub p133 (by decide +kernel)
  have p135 := p119.mul p134
  have p136 := p135.scale 62500000000000000000
  have p137 := p136.lift 0
  have p138 := p137.lift 0
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p117.sub p140 (by decide +kernel)
  refine p141.yes (m:=50) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=10) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree8 : Tree 3 :=
  (Bits.readTree 2 0x21cd76b304167052a186a000015000e1020063001c202)

theorem pass8 : tree8.run (check cell8) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel

theorem result8 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ rebate δ z T p :=
  verify cell8 rebate cell8_ok _ pass8 hx sp



def cell0 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 510
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 2500000)
  let a5 := a4.bump b 9
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 153 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 100000)
  let a10 := a9.bump b 153
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 500000)
  let a15 := a14.bump b 9
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 8
  let a21 := a20.times a0
  let a22 := IntWord.const 29
  let a23 := a22.times a8
  let a24 := a21.bump b 153
  let a25 := a23.bump b 9
  let a26 := a24.plus a25
  let a27 := a26.times a0
  let a28 := IntWord.const 17
  let a29 := a28.times a8
  let a30 := a29.times (IntWord.const 2500)
  let a31 := a30.bump b 9
  let a32 := a31.bump b 9
  let a33 := a27.plus a32
  let a34 := a17.times a33
  let a35 := IntWord.const 429
  let a36 := a35.times a8
  let a37 := IntWord.const 2
  let a38 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a39 := a37.times (IntWord.const 100000)
  let a40 := a39.bump b 1
  let a41 := a40.plus a38
  let a42 := a9.bump b 9
  let a43 := a42.plus a0
  let a44 := a41.times a43
  let a45 := a36.times a44
  let a46 := a45.times a38
  let a47 := a34.times (IntWord.const 8)
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a46.bump b 153
  let a51 := a50.bump b 9
  let a52 := a51.bump b 9
  let a53 := a49.plus a52
  let a54 := a17.times (IntWord.const 2000000000000)
  let a55 := a54.bump b 153
  let a56 := a55.bump b 9
  let a57 := a56.bump b 9
  let a58 := a57.bump b 1
  let a59 := a58.bump b 1
  let a60 := a59.minus a53
  let a61 := a0.times a60
  let a62 := a61.times a17
  let a63 := a19.times (IntWord.const 800000)
  let a64 := a63.bump b 153
  let a65 := a64.bump b 9
  let a66 := a65.bump b 1
  let a67 := a66.bump b 1
  let a68 := a67.plus a62
  let a69 := IntWord.const 29
  let a70 := a69.times a61
  let a71 := a70.times a61
  let a72 := a68.times (IntWord.const 2000000000000000000)
  let a73 := a72.bump b 153
  let a74 := a73.bump b 9
  let a75 := a74.bump b 9
  let a76 := a75.bump b 9
  let a77 := a76.bump b 1
  let a78 := a77.bump b 1
  let a79 := a78.minus a71
  let a80 := IntWord.const 27
  let a81 := a8.times a80
  let a82 := a81.times a18
  let a83 := IntWord.const 103
  let a84 := IntWord.const 41
  let a85 := a84.times a8
  let a86 := a83.times (IntWord.const 2500)
  let a87 := a86.bump b 153
  let a88 := a87.plus a85
  let a89 := IntWord.const percent
  let a90 := IntWord.const 1
  let a91 := a89.times a90
  let a92 := IntWord.const 3
  let a93 := a91.times a92
  let a94 := a93.times a0
  let a95 := a94.times a8
  let a96 := a9.minus a91
  let a97 := a0.times a0
  let a98 := IntWord.const 231
  let a99 := a98.times a38
  let a100 := a7.times (IntWord.const 10000000)
  let a101 := a100.bump b 1
  let a102 := a101.minus a99
  let a103 := a8.times a102
  let a104 := a103.times a0
  let a105 := a97.times (IntWord.const 10000000)
  let a106 := a105.bump b 153
  let a107 := a106.bump b 1
  let a108 := a104.bump b 9
  let a109 := a107.plus a108
  let a110 := a96.times a109
  let a111 := a95.times (IntWord.const 10000000)
  let a112 := a111.bump b 9
  let a113 := a112.bump b 1
  let a114 := a113.plus a110
  let a115 := a37.times a114
  let a116 := a115.times a18
  let a117 := a8.times a79
  let a118 := a116.times (IntWord.const 4000000000000000000)
  let a119 := a118.bump b 153
  let a120 := a119.bump b 153
  let a121 := a120.bump b 9
  let a122 := a121.bump b 9
  let a123 := a122.bump b 9
  let a124 := a123.bump b 9
  let a125 := a124.bump b 1
  let a126 := a125.bump b 1
  let a127 := a126.bump b 1
  let a128 := a127.minus a117
  let a129 := a88.times a128
  let a130 := a82.times (IntWord.const 8000000000000000000000000000000000000000)
  let a131 := a130.bump b 153
  let a132 := a131.bump b 153
  let a133 := a132.bump b 153
  let a134 := a133.bump b 9
  let a135 := a134.bump b 9
  let a136 := a135.bump b 9
  let a137 := a136.bump b 9
  let a138 := a137.bump b 9
  let a139 := a138.bump b 9
  let a140 := a139.bump b 1
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a143.plus a129
  let a145 := IntWord.const 38
  let a146 := IntWord.const 1153
  let a147 := a146.times a8
  let a148 := a145.times (IntWord.const 400000)
  let a149 := a148.bump b 153
  let a150 := a149.plus a147
  let a151 := a8.times a150
  let a152 := a38.times a17
  let a153 := IntWord.const 0
  let a154 := a153.times (IntWord.const 10000000000000000000000000000)
  let a155 := a154.bump b 153
  let a156 := a155.bump b 153
  let a157 := a156.bump b 9
  let a158 := a157.bump b 9
  let a159 := a158.bump b 9
  let a160 := a159.bump b 9
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.minus a61
  let a164 := a152.times (IntWord.const 2000000000000)
  let a165 := a164.bump b 153
  let a166 := a165.bump b 9
  let a167 := a166.bump b 9
  let a168 := a167.bump b 9
  let a169 := a168.bump b 1
  let a170 := a169.minus a163
  let a171 := a151.times a170
  let a172 := a171.times a17
  let a173 := a172.times (IntWord.const 100000000000000000)
  let a174 := a173.bump b 153
  let a175 := a174.bump b 9
  let a176 := a175.bump b 9
  let a177 := a176.bump b 9
  let a178 := a177.bump b 1
  let a179 := a178.bump b 1
  let a180 := a144.plus a179
  let a181 := a79.times a180
  let a182 := a163.times a18
  let a183 := IntWord.const 2023
  let a184 := a8.times a183
  let a185 := a184.times a17
  let a186 := a150.times a114
  let a187 := a186.times a17
  let a188 := a185.times (IntWord.const 1000000000000000000000)
  let a189 := a188.bump b 153
  let a190 := a189.bump b 9
  let a191 := a190.bump b 9
  let a192 := a191.bump b 1
  let a193 := a192.plus a187
  let a194 := a37.times a38
  let a195 := a194.times a17
  let a196 := a195.times (IntWord.const 2000000000000)
  let a197 := a196.bump b 153
  let a198 := a197.bump b 9
  let a199 := a198.bump b 9
  let a200 := a199.bump b 9
  let a201 := a200.bump b 1
  let a202 := a201.minus a163
  let a203 := a8.times a202
  let a204 := a193.bump b 9
  let a205 := a204.bump b 1
  let a206 := a203.times (IntWord.const 5000000)
  let a207 := a205.plus a206
  let a208 := a182.times a207
  let a209 := a208.times (IntWord.const 400000000000000000000000000000000000)
  let a210 := a209.bump b 153
  let a211 := a210.bump b 153
  let a212 := a211.bump b 153
  let a213 := a212.bump b 9
  let a214 := a213.bump b 9
  let a215 := a214.bump b 9
  let a216 := a215.bump b 9
  let a217 := a216.bump b 9
  let a218 := a217.bump b 9
  let a219 := a218.bump b 1
  let a220 := a219.bump b 1
  let a221 := a220.bump b 1
  let a222 := a221.bump b 1
  let a223 := a181.plus a222
  let a224 := a0.times a17
  let a225 := a224.times (IntWord.const 2000000000000)
  let a226 := a225.bump b 153
  let a227 := a226.bump b 9
  let a228 := a227.bump b 9
  let a229 := a228.bump b 1
  let a230 := a229.bump b 1
  let a231 := a61.minus a230
  let a232 := a18.times a17
  let a233 := a231.times a232
  let a234 := a233.times (IntWord.const 40000000000000000000000000000000000000000000000000000000000000000)
  let a235 := a234.bump b 153
  let a236 := a235.bump b 153
  let a237 := a236.bump b 153
  let a238 := a237.bump b 153
  let a239 := a238.bump b 153
  let a240 := a239.bump b 9
  let a241 := a240.bump b 9
  let a242 := a241.bump b 9
  let a243 := a242.bump b 9
  let a244 := a243.bump b 9
  let a245 := a244.bump b 9
  let a246 := a245.bump b 9
  let a247 := a246.bump b 9
  let a248 := a247.bump b 9
  let a249 := a248.bump b 1
  let a250 := a249.bump b 1
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a252.bump b 1
  let a254 := a253.bump b 1
  let a255 := a223.plus a254
  let a256 := IntWord.const levy
  let a257 := a256.times a90
  let a258 := a37.times a8
  let a259 := a10.plus a258
  let a260 := IntWord.const 13
  let a261 := a260.times a38
  let a262 := a259.times (IntWord.const 8)
  let a263 := a262.bump b 1
  let a264 := a261.bump b 153
  let a265 := a263.minus a264
  let a266 := a8.times a265
  let a267 := a266.times (IntWord.const 1250000)
  let a268 := a267.bump b 9
  let a269 := a268.bump b 9
  let a270 := a109.bump b 153
  let a271 := a269.minus a270
  let a272 := a257.times a271
  let a273 := a272.times (IntWord.const 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a274 := a273.bump b 153
  let a275 := a274.bump b 153
  let a276 := a275.bump b 153
  let a277 := a276.bump b 153
  let a278 := a277.bump b 153
  let a279 := a278.bump b 153
  let a280 := a279.bump b 153
  let a281 := a280.bump b 153
  let a282 := a281.bump b 9
  let a283 := a282.bump b 9
  let a284 := a283.bump b 9
  let a285 := a284.bump b 9
  let a286 := a285.bump b 9
  let a287 := a286.bump b 9
  let a288 := a287.bump b 9
  let a289 := a288.bump b 9
  let a290 := a289.bump b 9
  let a291 := a290.bump b 9
  let a292 := a291.bump b 9
  let a293 := a292.bump b 9
  let a294 := a293.bump b 9
  let a295 := a294.bump b 9
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.bump b 1
  let a301 := a300.bump b 1
  let a302 := a301.bump b 1
  let a303 := a255.minus a302
  IntWord.pass b 1683 a303

lemma cell0_ok (percent levy : ℕ) : Proves 3 100000 (cell0 percent levy) (fun u => 0 ≤ case0 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case0,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![153,9,1]
  let b := 510
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 2500000
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 100000
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 500000
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p21 := p20.mul p0
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p23 := p22.mul p8
  have p24 := p21.lift 0
  have p25 := p23.lift 1
  have p26 := p24.add p25 (by decide +kernel)
  have p27 := p26.mul p0
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p29 := p28.mul p8
  have p30 := p29.scale 2500
  have p31 := p30.lift 1
  have p32 := p31.lift 1
  have p33 := p27.add p32 (by decide +kernel)
  have p34 := p17.mul p33
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p36 := p35.mul p8
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := hr 2
  have p39 := p37.scale 100000
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p9.lift 1
  have p43 := p42.add p0 (by decide +kernel)
  have p44 := p41.mul p43
  have p45 := p36.mul p44
  have p46 := p45.mul p38
  have p47 := p34.scale 8
  have p48 := p47.lift 2
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p50.lift 1
  have p52 := p51.lift 1
  have p53 := p49.add p52 (by decide +kernel)
  have p54 := p17.scale 2000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.lift 1
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.sub p53 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p61.mul p17
  have p63 := p19.scale 800000
  have p64 := p63.lift 0
  have p65 := p64.lift 1
  have p66 := p65.lift 2
  have p67 := p66.lift 2
  have p68 := p67.add p62 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p70 := p69.mul p61
  have p71 := p70.mul p61
  have p72 := p68.scale 2000000000000000000
  have p73 := p72.lift 0
  have p74 := p73.lift 1
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.lift 2
  have p78 := p77.lift 2
  have p79 := p78.sub p71 (by decide +kernel)
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p81 := p8.mul p80
  have p82 := p81.mul p18
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p85 := p84.mul p8
  have p86 := p83.scale 2500
  have p87 := p86.lift 0
  have p88 := p87.add p85 (by decide +kernel)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p90 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p91 := p89.mul p90
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p93 := p91.mul p92
  have p94 := p93.mul p0
  have p95 := p94.mul p8
  have p96 := p9.sub p91 (by decide +kernel)
  have p97 := p0.mul p0
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p99 := p98.mul p38
  have p100 := p7.scale 10000000
  have p101 := p100.lift 2
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p8.mul p102
  have p104 := p103.mul p0
  have p105 := p97.scale 10000000
  have p106 := p105.lift 0
  have p107 := p106.lift 2
  have p108 := p104.lift 1
  have p109 := p107.add p108 (by decide +kernel)
  have p110 := p96.mul p109
  have p111 := p95.scale 10000000
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.add p110 (by decide +kernel)
  have p115 := p37.mul p114
  have p116 := p115.mul p18
  have p117 := p8.mul p79
  have p118 := p116.scale 4000000000000000000
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p125.lift 2
  have p127 := p126.lift 2
  have p128 := p127.sub p117 (by decide +kernel)
  have p129 := p88.mul p128
  have p130 := p82.scale 8000000000000000000000000000000000000000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 0
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 1
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.lift 2
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 2
  have p144 := p143.add p129 (by decide +kernel)
  have p145 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p147 := p146.mul p8
  have p148 := p145.scale 400000
  have p149 := p148.lift 0
  have p150 := p149.add p147 (by decide +kernel)
  have p151 := p8.mul p150
  have p152 := p38.mul p17
  have p153 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p154 := p153.scale 10000000000000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.sub p61 (by decide +kernel)
  have p164 := p152.scale 2000000000000
  have p165 := p164.lift 0
  have p166 := p165.lift 1
  have p167 := p166.lift 1
  have p168 := p167.lift 1
  have p169 := p168.lift 2
  have p170 := p169.sub p163 (by decide +kernel)
  have p171 := p151.mul p170
  have p172 := p171.mul p17
  have p173 := p172.scale 100000000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 1
  have p176 := p175.lift 1
  have p177 := p176.lift 1
  have p178 := p177.lift 2
  have p179 := p178.lift 2
  have p180 := p144.add p179 (by decide +kernel)
  have p181 := p79.mul p180
  have p182 := p163.mul p18
  have p183 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p184 := p8.mul p183
  have p185 := p184.mul p17
  have p186 := p150.mul p114
  have p187 := p186.mul p17
  have p188 := p185.scale 1000000000000000000000
  have p189 := p188.lift 0
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 2
  have p193 := p192.add p187 (by decide +kernel)
  have p194 := p37.mul p38
  have p195 := p194.mul p17
  have p196 := p195.scale 2000000000000
  have p197 := p196.lift 0
  have p198 := p197.lift 1
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.sub p163 (by decide +kernel)
  have p203 := p8.mul p202
  have p204 := p193.lift 1
  have p205 := p204.lift 2
  have p206 := p203.scale 5000000
  have p207 := p205.add p206 (by decide +kernel)
  have p208 := p182.mul p207
  have p209 := p208.scale 400000000000000000000000000000000000
  have p210 := p209.lift 0
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p220.lift 2
  have p222 := p221.lift 2
  have p223 := p181.add p222 (by decide +kernel)
  have p224 := p0.mul p17
  have p225 := p224.scale 2000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 2
  have p230 := p229.lift 2
  have p231 := p61.sub p230 (by decide +kernel)
  have p232 := p18.mul p17
  have p233 := p231.mul p232
  have p234 := p233.scale 40000000000000000000000000000000000000000000000000000000000000000
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 0
  have p238 := p237.lift 0
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 1
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 1
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p223.add p254 (by decide +kernel)
  have p256 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p257 := p256.mul p90
  have p258 := p37.mul p8
  have p259 := p10.add p258 (by decide +kernel)
  have p260 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p261 := p260.mul p38
  have p262 := p259.scale 8
  have p263 := p262.lift 2
  have p264 := p261.lift 0
  have p265 := p263.sub p264 (by decide +kernel)
  have p266 := p8.mul p265
  have p267 := p266.scale 1250000
  have p268 := p267.lift 1
  have p269 := p268.lift 1
  have p270 := p109.lift 0
  have p271 := p269.sub p270 (by decide +kernel)
  have p272 := p257.mul p271
  have p273 := p272.scale 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p274 := p273.lift 0
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 0
  have p278 := p277.lift 0
  have p279 := p278.lift 0
  have p280 := p279.lift 0
  have p281 := p280.lift 0
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 1
  have p285 := p284.lift 1
  have p286 := p285.lift 1
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 1
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 1
  have p295 := p294.lift 1
  have p296 := p295.lift 2
  have p297 := p296.lift 2
  have p298 := p297.lift 2
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p300.lift 2
  have p302 := p301.lift 2
  have p303 := p255.sub p302 (by decide +kernel)
  refine p303.yes (m:=1683) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=153) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree0 : Tree 3 :=
  (Bits.readTree 9 0x12a06b550047a6095434f40b342bb3db2426136974266ef73000080001c24401b00220ecc02e0025d78ee226bbc2556337800080007e90a43d6fc020b61b703c520c88000f8010b31003580441d9fca57fb0d5d0e020003e011076600d4003f484029a012ebc603ca0046504062a016b48606c4005460577c05e412a06b5500413b62c0001000189c10039002d691c2a999b04d88d4d0b903c140003e000e12200d40062704016c007918716db6ec1f8b082c3612e970000f8034fa9803500135615c07ce50001f005ad23c7e463000001001fa420000802d691803c80119410000400f230c074c00a8c080e7c01e460e65ca7a434edf0b000004025d78c013002d690c000200f23060001000e10200f2001c202)

theorem pass0 : tree0.run (check cell0) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel

theorem result0 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case0 δ z T p :=
  verify cell0 case0 cell0_ok _ pass0 hx sp

def cell1 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 511
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 2500000)
  let a5 := a4.bump b 9
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 153 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 100000)
  let a10 := a9.bump b 153
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 500000)
  let a15 := a14.bump b 9
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 8
  let a21 := a20.times a0
  let a22 := IntWord.const 29
  let a23 := a22.times a8
  let a24 := a21.bump b 153
  let a25 := a23.bump b 9
  let a26 := a24.plus a25
  let a27 := a26.times a0
  let a28 := IntWord.const 17
  let a29 := a28.times a8
  let a30 := a29.times (IntWord.const 2500)
  let a31 := a30.bump b 9
  let a32 := a31.bump b 9
  let a33 := a27.plus a32
  let a34 := a17.times a33
  let a35 := IntWord.const 429
  let a36 := a35.times a8
  let a37 := IntWord.const 2
  let a38 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a39 := a37.times (IntWord.const 100000)
  let a40 := a39.bump b 1
  let a41 := a40.plus a38
  let a42 := a9.bump b 9
  let a43 := a42.plus a0
  let a44 := a41.times a43
  let a45 := a36.times a44
  let a46 := a45.times a38
  let a47 := a34.times (IntWord.const 8)
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a46.bump b 153
  let a51 := a50.bump b 9
  let a52 := a51.bump b 9
  let a53 := a49.plus a52
  let a54 := a17.times (IntWord.const 2000000000000)
  let a55 := a54.bump b 153
  let a56 := a55.bump b 9
  let a57 := a56.bump b 9
  let a58 := a57.bump b 1
  let a59 := a58.bump b 1
  let a60 := a59.minus a53
  let a61 := a0.times a60
  let a62 := a8.times a44
  let a63 := a62.times a38
  let a64 := a63.times (IntWord.const 100000000)
  let a65 := a64.bump b 153
  let a66 := a65.bump b 9
  let a67 := a66.bump b 9
  let a68 := a67.bump b 9
  let a69 := a61.minus a68
  let a70 := a69.times a17
  let a71 := a19.times (IntWord.const 800000)
  let a72 := a71.bump b 153
  let a73 := a72.bump b 9
  let a74 := a73.bump b 1
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 29
  let a78 := a77.times a69
  let a79 := a78.times a69
  let a80 := a76.times (IntWord.const 2000000000000000000)
  let a81 := a80.bump b 153
  let a82 := a81.bump b 9
  let a83 := a82.bump b 9
  let a84 := a83.bump b 9
  let a85 := a84.bump b 1
  let a86 := a85.bump b 1
  let a87 := a86.minus a79
  let a88 := IntWord.const 27
  let a89 := a8.times a88
  let a90 := a89.times a18
  let a91 := IntWord.const 103
  let a92 := IntWord.const 41
  let a93 := a92.times a8
  let a94 := a91.times (IntWord.const 2500)
  let a95 := a94.bump b 153
  let a96 := a95.plus a93
  let a97 := IntWord.const percent
  let a98 := IntWord.const 1
  let a99 := a97.times a98
  let a100 := IntWord.const 3
  let a101 := a99.times a100
  let a102 := a101.times a0
  let a103 := a102.times a8
  let a104 := a9.minus a99
  let a105 := a0.times a0
  let a106 := IntWord.const 231
  let a107 := a106.times a38
  let a108 := a7.times (IntWord.const 10000000)
  let a109 := a108.bump b 1
  let a110 := a109.minus a107
  let a111 := a8.times a110
  let a112 := a111.times a0
  let a113 := a105.times (IntWord.const 10000000)
  let a114 := a113.bump b 153
  let a115 := a114.bump b 1
  let a116 := a112.bump b 9
  let a117 := a115.plus a116
  let a118 := a104.times a117
  let a119 := a103.times (IntWord.const 10000000)
  let a120 := a119.bump b 9
  let a121 := a120.bump b 1
  let a122 := a121.plus a118
  let a123 := a37.times a122
  let a124 := a123.times a18
  let a125 := a8.times a87
  let a126 := a124.times (IntWord.const 4000000000000000000)
  let a127 := a126.bump b 153
  let a128 := a127.bump b 153
  let a129 := a128.bump b 9
  let a130 := a129.bump b 9
  let a131 := a130.bump b 9
  let a132 := a131.bump b 9
  let a133 := a132.bump b 1
  let a134 := a133.bump b 1
  let a135 := a134.bump b 1
  let a136 := a135.minus a125
  let a137 := a96.times a136
  let a138 := a90.times (IntWord.const 8000000000000000000000000000000000000000)
  let a139 := a138.bump b 153
  let a140 := a139.bump b 153
  let a141 := a140.bump b 153
  let a142 := a141.bump b 9
  let a143 := a142.bump b 9
  let a144 := a143.bump b 9
  let a145 := a144.bump b 9
  let a146 := a145.bump b 9
  let a147 := a146.bump b 9
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.plus a137
  let a153 := IntWord.const 38
  let a154 := IntWord.const 1153
  let a155 := a154.times a8
  let a156 := a153.times (IntWord.const 400000)
  let a157 := a156.bump b 153
  let a158 := a157.plus a155
  let a159 := a8.times a158
  let a160 := a38.times a17
  let a161 := a160.times (IntWord.const 2000000000000)
  let a162 := a161.bump b 153
  let a163 := a162.bump b 9
  let a164 := a163.bump b 9
  let a165 := a164.bump b 9
  let a166 := a165.bump b 1
  let a167 := a166.minus a69
  let a168 := a166.minus a167
  let a169 := a159.times a168
  let a170 := a169.times a17
  let a171 := a170.times (IntWord.const 100000000000000000)
  let a172 := a171.bump b 153
  let a173 := a172.bump b 9
  let a174 := a173.bump b 9
  let a175 := a174.bump b 9
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a152.plus a177
  let a179 := a87.times a178
  let a180 := a167.times a18
  let a181 := IntWord.const 2023
  let a182 := a8.times a181
  let a183 := a182.times a17
  let a184 := a158.times a122
  let a185 := a184.times a17
  let a186 := a183.times (IntWord.const 1000000000000000000000)
  let a187 := a186.bump b 153
  let a188 := a187.bump b 9
  let a189 := a188.bump b 9
  let a190 := a189.bump b 1
  let a191 := a190.plus a185
  let a192 := a37.times a38
  let a193 := a192.times a17
  let a194 := a193.times (IntWord.const 2000000000000)
  let a195 := a194.bump b 153
  let a196 := a195.bump b 9
  let a197 := a196.bump b 9
  let a198 := a197.bump b 9
  let a199 := a198.bump b 1
  let a200 := a199.minus a167
  let a201 := a8.times a200
  let a202 := a191.bump b 9
  let a203 := a202.bump b 1
  let a204 := a201.times (IntWord.const 5000000)
  let a205 := a203.plus a204
  let a206 := a180.times a205
  let a207 := a206.times (IntWord.const 400000000000000000000000000000000000)
  let a208 := a207.bump b 153
  let a209 := a208.bump b 153
  let a210 := a209.bump b 153
  let a211 := a210.bump b 9
  let a212 := a211.bump b 9
  let a213 := a212.bump b 9
  let a214 := a213.bump b 9
  let a215 := a214.bump b 9
  let a216 := a215.bump b 9
  let a217 := a216.bump b 1
  let a218 := a217.bump b 1
  let a219 := a218.bump b 1
  let a220 := a219.bump b 1
  let a221 := a179.plus a220
  let a222 := a0.times a17
  let a223 := a222.times (IntWord.const 2000000000000)
  let a224 := a223.bump b 153
  let a225 := a224.bump b 9
  let a226 := a225.bump b 9
  let a227 := a226.bump b 1
  let a228 := a227.bump b 1
  let a229 := a69.minus a228
  let a230 := a18.times a17
  let a231 := a229.times a230
  let a232 := a231.times (IntWord.const 40000000000000000000000000000000000000000000000000000000000000000)
  let a233 := a232.bump b 153
  let a234 := a233.bump b 153
  let a235 := a234.bump b 153
  let a236 := a235.bump b 153
  let a237 := a236.bump b 153
  let a238 := a237.bump b 9
  let a239 := a238.bump b 9
  let a240 := a239.bump b 9
  let a241 := a240.bump b 9
  let a242 := a241.bump b 9
  let a243 := a242.bump b 9
  let a244 := a243.bump b 9
  let a245 := a244.bump b 9
  let a246 := a245.bump b 9
  let a247 := a246.bump b 1
  let a248 := a247.bump b 1
  let a249 := a248.bump b 1
  let a250 := a249.bump b 1
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a221.plus a252
  let a254 := IntWord.const levy
  let a255 := a254.times a98
  let a256 := a37.times a8
  let a257 := a10.plus a256
  let a258 := IntWord.const 13
  let a259 := a258.times a38
  let a260 := a257.times (IntWord.const 8)
  let a261 := a260.bump b 1
  let a262 := a259.bump b 153
  let a263 := a261.minus a262
  let a264 := a8.times a263
  let a265 := a264.times (IntWord.const 1250000)
  let a266 := a265.bump b 9
  let a267 := a266.bump b 9
  let a268 := a117.bump b 153
  let a269 := a267.minus a268
  let a270 := a255.times a269
  let a271 := a270.times (IntWord.const 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a272 := a271.bump b 153
  let a273 := a272.bump b 153
  let a274 := a273.bump b 153
  let a275 := a274.bump b 153
  let a276 := a275.bump b 153
  let a277 := a276.bump b 153
  let a278 := a277.bump b 153
  let a279 := a278.bump b 153
  let a280 := a279.bump b 9
  let a281 := a280.bump b 9
  let a282 := a281.bump b 9
  let a283 := a282.bump b 9
  let a284 := a283.bump b 9
  let a285 := a284.bump b 9
  let a286 := a285.bump b 9
  let a287 := a286.bump b 9
  let a288 := a287.bump b 9
  let a289 := a288.bump b 9
  let a290 := a289.bump b 9
  let a291 := a290.bump b 9
  let a292 := a291.bump b 9
  let a293 := a292.bump b 9
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.bump b 1
  let a301 := a253.minus a300
  IntWord.pass b 1683 a301

lemma cell1_ok (percent levy : ℕ) : Proves 3 100000 (cell1 percent levy) (fun u => 0 ≤ case1 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case1,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![153,9,1]
  let b := 511
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 2500000
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 100000
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 500000
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p21 := p20.mul p0
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p23 := p22.mul p8
  have p24 := p21.lift 0
  have p25 := p23.lift 1
  have p26 := p24.add p25 (by decide +kernel)
  have p27 := p26.mul p0
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p29 := p28.mul p8
  have p30 := p29.scale 2500
  have p31 := p30.lift 1
  have p32 := p31.lift 1
  have p33 := p27.add p32 (by decide +kernel)
  have p34 := p17.mul p33
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p36 := p35.mul p8
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := hr 2
  have p39 := p37.scale 100000
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p9.lift 1
  have p43 := p42.add p0 (by decide +kernel)
  have p44 := p41.mul p43
  have p45 := p36.mul p44
  have p46 := p45.mul p38
  have p47 := p34.scale 8
  have p48 := p47.lift 2
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p50.lift 1
  have p52 := p51.lift 1
  have p53 := p49.add p52 (by decide +kernel)
  have p54 := p17.scale 2000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.lift 1
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.sub p53 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p8.mul p44
  have p63 := p62.mul p38
  have p64 := p63.scale 100000000
  have p65 := p64.lift 0
  have p66 := p65.lift 1
  have p67 := p66.lift 1
  have p68 := p67.lift 1
  have p69 := p61.sub p68 (by decide +kernel)
  have p70 := p69.mul p17
  have p71 := p19.scale 800000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p78 := p77.mul p69
  have p79 := p78.mul p69
  have p80 := p76.scale 2000000000000000000
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p82.lift 1
  have p84 := p83.lift 1
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.sub p79 (by decide +kernel)
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p89 := p8.mul p88
  have p90 := p89.mul p18
  have p91 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p93 := p92.mul p8
  have p94 := p91.scale 2500
  have p95 := p94.lift 0
  have p96 := p95.add p93 (by decide +kernel)
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p99 := p97.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p101 := p99.mul p100
  have p102 := p101.mul p0
  have p103 := p102.mul p8
  have p104 := p9.sub p99 (by decide +kernel)
  have p105 := p0.mul p0
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p107 := p106.mul p38
  have p108 := p7.scale 10000000
  have p109 := p108.lift 2
  have p110 := p109.sub p107 (by decide +kernel)
  have p111 := p8.mul p110
  have p112 := p111.mul p0
  have p113 := p105.scale 10000000
  have p114 := p113.lift 0
  have p115 := p114.lift 2
  have p116 := p112.lift 1
  have p117 := p115.add p116 (by decide +kernel)
  have p118 := p104.mul p117
  have p119 := p103.scale 10000000
  have p120 := p119.lift 1
  have p121 := p120.lift 2
  have p122 := p121.add p118 (by decide +kernel)
  have p123 := p37.mul p122
  have p124 := p123.mul p18
  have p125 := p8.mul p87
  have p126 := p124.scale 4000000000000000000
  have p127 := p126.lift 0
  have p128 := p127.lift 0
  have p129 := p128.lift 1
  have p130 := p129.lift 1
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p132.lift 2
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.sub p125 (by decide +kernel)
  have p137 := p96.mul p136
  have p138 := p90.scale 8000000000000000000000000000000000000000
  have p139 := p138.lift 0
  have p140 := p139.lift 0
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.add p137 (by decide +kernel)
  have p153 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p154 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p155 := p154.mul p8
  have p156 := p153.scale 400000
  have p157 := p156.lift 0
  have p158 := p157.add p155 (by decide +kernel)
  have p159 := p8.mul p158
  have p160 := p38.mul p17
  have p161 := p160.scale 2000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p166.sub p69 (by decide +kernel)
  have p168 := p166.sub p167 (by decide +kernel)
  have p169 := p159.mul p168
  have p170 := p169.mul p17
  have p171 := p170.scale 100000000000000000
  have p172 := p171.lift 0
  have p173 := p172.lift 1
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p152.add p177 (by decide +kernel)
  have p179 := p87.mul p178
  have p180 := p167.mul p18
  have p181 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p182 := p8.mul p181
  have p183 := p182.mul p17
  have p184 := p158.mul p122
  have p185 := p184.mul p17
  have p186 := p183.scale 1000000000000000000000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p189.lift 2
  have p191 := p190.add p185 (by decide +kernel)
  have p192 := p37.mul p38
  have p193 := p192.mul p17
  have p194 := p193.scale 2000000000000
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p199.sub p167 (by decide +kernel)
  have p201 := p8.mul p200
  have p202 := p191.lift 1
  have p203 := p202.lift 2
  have p204 := p201.scale 5000000
  have p205 := p203.add p204 (by decide +kernel)
  have p206 := p180.mul p205
  have p207 := p206.scale 400000000000000000000000000000000000
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 1
  have p217 := p216.lift 2
  have p218 := p217.lift 2
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p179.add p220 (by decide +kernel)
  have p222 := p0.mul p17
  have p223 := p222.scale 2000000000000
  have p224 := p223.lift 0
  have p225 := p224.lift 1
  have p226 := p225.lift 1
  have p227 := p226.lift 2
  have p228 := p227.lift 2
  have p229 := p69.sub p228 (by decide +kernel)
  have p230 := p18.mul p17
  have p231 := p229.mul p230
  have p232 := p231.scale 40000000000000000000000000000000000000000000000000000000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 0
  have p238 := p237.lift 1
  have p239 := p238.lift 1
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 1
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 2
  have p248 := p247.lift 2
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p221.add p252 (by decide +kernel)
  have p254 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p255 := p254.mul p98
  have p256 := p37.mul p8
  have p257 := p10.add p256 (by decide +kernel)
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p259 := p258.mul p38
  have p260 := p257.scale 8
  have p261 := p260.lift 2
  have p262 := p259.lift 0
  have p263 := p261.sub p262 (by decide +kernel)
  have p264 := p8.mul p263
  have p265 := p264.scale 1250000
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p117.lift 0
  have p269 := p267.sub p268 (by decide +kernel)
  have p270 := p255.mul p269
  have p271 := p270.scale 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p272 := p271.lift 0
  have p273 := p272.lift 0
  have p274 := p273.lift 0
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 0
  have p278 := p277.lift 0
  have p279 := p278.lift 0
  have p280 := p279.lift 1
  have p281 := p280.lift 1
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 1
  have p285 := p284.lift 1
  have p286 := p285.lift 1
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 1
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p296.lift 2
  have p298 := p297.lift 2
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p253.sub p300 (by decide +kernel)
  refine p301.yes (m:=1683) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=153) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree1 : Tree 3 :=
  (Bits.readTree 3 0x270173900000400a8c0b0d40186a000015000e102004100791830082001c202)

theorem pass1 : tree1.run (check cell1) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel

theorem result1 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case1 δ z T p :=
  verify cell1 case1 cell1_ok _ pass1 hx sp

end Mast

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Mast
open Coast
open Bay (Span)
open March (den askN spentN spend)
open Fold (ask loss)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  small : Q+1.625*T ≤ 1+2*δ
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q

namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.63 ≤ quad δ := by unfold quad; linarith only [s.large]
lemma uw : quad δ ≤ 0.7 := by unfold quad; linarith only [s.top]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.68 ≤ tilt δ := by unfold tilt; linarith only [s.large]
lemma ut : tilt δ ≤ 1.8 := by unfold tilt; linarith only [s.top]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice

namespace Basin
variable (r : Basin δ z T Q)
include r
lemma pd : 0 < δ := r.span.pd
lemma nd : 0 ≤ δ := r.pd.le
lemma q0 : 0 ≤ Q := by linarith only [r.mass,r.nz]
lemma q1 : Q ≤ 1.044 := by linarith only [r.small,r.nt,r.span.top]
lemma sp : 0 ≤ spare δ z T := by
  unfold spare
  linarith only [r.big,mul_le_mul_of_nonneg_left r.small r.nd]
lemma box : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T] := by
  intro i
  fin_cases i <;> norm_num <;> constructor <;>
    linarith only [r.span.large,r.span.top,r.uz,r.nz,r.ut,r.nt]
lemma value (np : 0 ≤ p) (up : p ≤ 1) : base δ z T p ≤ δ*Q := by
  unfold base
  linarith only [mul_le_mul_of_nonneg_left r.big (sub_nonneg.mpr up),
    mul_le_mul_of_nonneg_left r.mass (mul_nonneg np r.nd)]
end Basin

def left (Q z ρ C q : ℝ) := Q-((z+ρ*z*z)+q-C*q*q)

def Out (δ z T Q ρ C q E : ℝ) :=
  z-q ≤ δ*(phi δ Q T-phi δ (left Q z ρ C q) (T+q-E))

lemma scale {D F G : ℝ} (e : z*(D-F)-δ*G*E = q*D) :
    angle δ z T D F G E ρ C u =
    ((δ*(1.08+quad δ*(0-((z+ρ*z*z)+q-C*q*q))+tilt δ*(T+q-E))*
      ((z+ρ*z*z)+q-C*q*q)+δ*(E-q)*(2.023+(T+(T+q-E)))+(q-z))+
      (2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q))*u)*D^4 := by
  unfold angle
  rw [e]
  dsimp only
  ring


open SpanPrice

lemma growing (s : Span δ) (zq : q ≤ z) (nz : 0 ≤ z) (uz : z ≤ 0.144) (lq : -0.05 ≤ q)
    (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) :
    0 ≤ 2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q) := by
  have k := mul_le_mul_of_nonneg_right uc (sq_nonneg q)
  have n := mul_nonneg nr (sq_nonneg z)
  have i := mul_nonneg (pt s).le ne
  rcases le_total q 0 with h|h
  · have a : 1.175*q ≤ (z+ρ*z*z)+q-C*q*q := by
      linarith only [nz,k,n,mul_nonneg (sub_nonneg.mpr lq) (neg_nonneg.mpr h)]
    linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
      mul_le_mul_of_nonpos_right (uw s) h,mul_le_mul_of_nonpos_right (lt s) h,h]
  have a : 1.49*q ≤ (z+ρ*z*z)+q-C*q*q := by
    linarith only [k,n,mul_le_mul_of_nonneg_right (zq.trans uz) h,h,zq]
  linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
    mul_le_mul_of_nonneg_right (lw s) h,mul_le_mul_of_nonneg_right (ut s) h,h]

lemma Basin.convert {D F G : ℝ} (r : Basin δ z T Q)
    (v : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ angle δ z T D F G E ρ C (base δ z T p))
    (pd : 0 < D) (e : z*(D-F)-δ*G*E = q*D)
    (zq : q ≤ z) (lq : -0.05 ≤ q) (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) :
    Out δ z T Q ρ C q E := by
  obtain ⟨p,np,up,b⟩ := v
  rw [scale e] at b
  have l := nonneg_of_mul_nonneg_left b (pow_pos pd 4)
  have j := mul_le_mul_of_nonneg_left (r.value np up)
    (growing r.span zq r.nz.le r.uz lq nr uc ne)
  unfold Out phi left
  linarith only [l,j]


structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  room : ask δ z T*T+1.9*z*z < 1.96*δ

namespace Band
variable (r : Band δ z T)
include r

lemma dn : 0 < den δ z :=
  mul_pos (sub_pos.mpr r.s.sd) (by linarith only [r.uz])
lemma ask_eq : den δ z*ask δ z T = δ*askN z T := by
  change den δ z*(δ*(2+T)*(1+z)/den δ z) = _
  rw [mul_div_cancel₀ _ r.dn.ne']
  unfold askN
  ring
lemma spent : spentN δ z T = den δ z*spend δ z T := by
  unfold spentN spend
  linarith only [congrArg (fun x => x*T) r.ask_eq]
lemma askpos : 0 ≤ ask δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  exact div_nonneg (by positivity) r.dn.le
lemma asklo : 0.92 ≤ den δ z := by
  unfold den
  have a : 0.978 ≤ 1-δ := by linarith only [r.s.top]
  have b : 0.942 ≤ 1-0.4*z := by linarith only [r.uz]
  linarith only [mul_le_mul a b (by norm_num) (by linarith only [a] : 0 ≤ 1-δ)]
lemma asks : ask δ z T ≤ 0.1 := by
  apply le_of_mul_le_mul_left _ r.dn
  rw [r.ask_eq]
  have n : askN z T ≤ 2.62*1.144 :=
    mul_le_mul (by linarith only [r.ut]) (by linarith only [r.uz]) (by linarith only [r.pz]) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left n r.s.pd.le,r.s.top,r.asklo]
lemma sf0 : 0 ≤ spend δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  have := r.askpos
  unfold spend
  positivity
lemma sf1 : spend δ z T ≤ 1.04*δ := by
  unfold spend
  linarith only [r.room,mul_le_mul_of_nonneg_right r.uz r.s.pd.le,sq_nonneg z,r.s.pd]
lemma enough : z*spend δ z T+ask δ z T*T ≤ 2.3*δ := by
  linarith only [r.room,sq_nonneg z,mul_le_mul r.uz r.sf1 r.sf0 (by norm_num),r.s.pd]
lemma cheap (ne : 0 ≤ E) (et : E ≤ T) :
    -0.05 ≤ z*(1-spend δ z T)-ask δ z T*E ∧ z*(1-spend δ z T)-ask δ z T*E ≤ z := by
  have e := mul_le_mul_of_nonneg_left et r.askpos
  have a : spend δ z T ≤ 1 := by linarith only [r.sf1,r.s.top]
  constructor
  · linarith only [e,r.room,r.s.top,sq_nonneg z,mul_nonneg r.pz.le (sub_nonneg.mpr a)]
  linarith only [mul_nonneg r.pz.le r.sf0,mul_nonneg r.askpos ne]
lemma charge (E : ℝ) :
    z*(den δ z-spentN δ z T)-δ*askN z T*E =
      (z*(1-spend δ z T)-ask δ z T*E)*den δ z := by
  rw [r.spent,← r.ask_eq]
  ring
end Band

def timing (δ z T γ ρ C L : ℝ) :=
  0 ≤ γ ∧ γ ≤ 0.1 ∧ 0 ≤ L ∧ z*L+γ*T ≤ 2.3*δ ∧
    0.84 ≤ ρ ∧ ρ ≤ 1 ∧ 2.9 ≤ C ∧ C ≤ 3.5

def Ends (δ z T Q γ ρ C L : ℝ) :=
  timing δ z T γ ρ C L ∧
  Out δ z T Q ρ C (z*(1-L)-γ*0) 0 ∧ Out δ z T Q ρ C (z*(1-L)-γ*T) T

lemma Basin.low (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (ask δ z T) 0.84 2.9 (spend δ z T) := by
  have i := b.cheap le_rfl b.nt
  have j := b.cheap b.nt le_rfl
  exact ⟨⟨b.askpos,b.asks,b.sf0,b.enough,le_rfl,by norm_num,le_rfl,by norm_num⟩,
    r.convert (result0 r.box r.sp) b.dn (b.charge 0) i.2 i.1 (by norm_num) (by norm_num) le_rfl,
    r.convert (result1 r.box r.sp) b.dn (b.charge T) j.2 j.1 (by norm_num) (by norm_num) b.nt⟩


lemma Basin.high (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (Bay.upper δ z T) 1 3.5 0 := by
  have a : Out δ z T Q 1 3.5 z 0 := r.convert (result2 r.box r.sp) b.dn
    (by ring) le_rfl (by linarith only [r.nz]) zero_le_one le_rfl le_rfl
  refine ⟨?_,by simpa using a,?_⟩
  · unfold Bay.upper
    split
    · exact ⟨b.askpos,b.asks,le_rfl,by linarith only [b.enough,mul_nonneg b.pz.le b.sf0],by norm_num,le_rfl,by norm_num,le_rfl⟩
    next n =>
      have k : 0 ≤ wave z T := by unfold wave; linarith only [r.nz,r.nt]
      have m : wave z T ≤ 4.02 := by unfold wave; linarith only [r.uz,r.ut]
      have u : T ≤ 0.5 := by linarith only [n,r.small,r.mass,r.span.top]
      have g : Bay.Reef.fee δ z T = δ*wave z T := rfl
      rw [g]
      exact ⟨mul_nonneg r.nd k,
        (mul_le_mul r.span.top m k (by norm_num)).trans (by norm_num),le_rfl,
        by linarith only [mul_le_mul_of_nonneg_left (mul_le_mul m u r.nt (by norm_num : (0:ℝ) ≤ 4.02)) r.nd,r.nd],
        by norm_num,le_rfl,by norm_num,le_rfl⟩
  unfold Bay.upper
  split
  next l =>
    have bx : Inside 100000 ![(1428,2174),(0,8050),(0,62000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.large,r.span.top,r.nz,l,r.nt,r.ut]
    refine r.convert (result3 bx r.sp) b.dn ?_ ?_ ?_ zero_le_one le_rfl r.nt
    · rw [← b.ask_eq]
      ring
    · linarith only [mul_nonneg b.askpos r.nt]
    linarith only [r.nz,b.room,r.span.top,sq_nonneg z]
  next g =>
    have bx : Inside 100000 ![(1428,2174),(8050,14400),(0,62000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.large,r.span.top,r.uz,g,r.nt,r.ut]
    have k : 0 ≤ wave z T := by unfold wave; linarith only [r.nz,r.nt]
    have m : wave z T ≤ 4.02 := by unfold wave; linarith only [r.uz,r.ut]
    rw [show Bay.Reef.fee δ z T = δ*wave z T from rfl]
    refine r.convert (result5 bx r.sp) zero_lt_one (by ring)
      (by linarith only [mul_nonneg (mul_nonneg r.nd k) r.nt]) ?_ zero_le_one le_rfl r.nt
    linarith only [g,mul_le_mul (mul_le_mul r.span.top m k (by norm_num)) r.ut
      r.nt (by norm_num : (0:ℝ) ≤ 0.02174*4.02)]

def HalfOut (δ z T q E : ℝ) :=
  z-q ≤ δ*(phi δ (2*z) T-psi (T+q-E))

lemma Band.expand (b : Band δ z T) (c : 0 ≤ finalTerm δ z T E) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*E) E := by
  unfold finalTerm at c
  dsimp only at c
  rw [b.charge E] at c
  generalize z*(1-spend δ z T)-ask δ z T*E = w at c ⊢
  unfold HalfOut
  apply le_of_mul_le_mul_right _ (mul_pos b.dn b.dn)
  unfold psi
  linarith only [c]

lemma Band.two (b : Band δ z T) (h : z ≤ 2.48*δ) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*0) 0 ∧
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*T) T := by
  have l := div_nonneg b.pz.le b.s.pd.le
  have r := (div_le_iff₀ b.s.pd).mpr h
  have g : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z/δ,T] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [b.s.large,b.s.top,l,r,b.nt,b.ut]
  have c := result6 g
  have d := result7 g
  rw [mul_div_cancel₀ _ b.s.pd.ne'] at c d
  exact ⟨b.expand c,b.expand d⟩

end Mast

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Mast
open Coast
open Bay (Span)
open March (den askN spentN spend)
open Fold (ask loss)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

open SpanPrice
variable {X Y U V i q₀ q₁ : ℝ}

def mix (i a b : ℝ) := (1-i)*a+i*b

lemma bridged (nt : 0 ≤ T) (ne : 0 ≤ E) (et : E ≤ T) :
    ∃ i, 0 ≤ i ∧ i ≤ 1 ∧ i*T=E := by
  rcases nt.eq_or_lt with e|p
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨E/T,div_nonneg ne p.le,(div_le_one p).mpr et,div_mul_cancel₀ _ p.ne'⟩

lemma mix_left (ni : 0 ≤ i) (ui : i ≤ 1) (nc : 0 ≤ C) :
    left Q z ρ C (mix i x y) ≤ mix i (left Q z ρ C x) (left Q z ρ C y) := by
  unfold left mix
  linarith only [mul_nonneg (mul_nonneg nc (mul_nonneg ni (sub_nonneg.mpr ui))) (sq_nonneg (x-y))]

lemma mix_phi (s : Span δ) (ni : 0 ≤ i) (ui : i ≤ 1)
    (u : V ≤ U) (h : tilt δ*(Y-X) ≤ U-V) :
    phi δ (mix i X Y) (mix i U V) ≤ mix i (phi δ X U) (phi δ Y V) := by
  have b : 0 ≤ quad δ*(X-Y)^2+(U-V)*(U-V-tilt δ*(Y-X)) :=
    add_nonneg (mul_nonneg (pw s).le (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h))
  unfold phi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) b]

lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.08+quad δ*(X+Y)+tilt δ*V)+(V-U)*(2.023+tilt δ*X+U+V) := by
  unfold phi
  ring

lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.05 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]

lemma safe_left (r : Basin δ z T Q) (n : -0.05 ≤ q) (u : q ≤ z)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1) (nc : 0 ≤ C) (uc : C ≤ 3.5) :
    0 ≤ left Q z ρ C q ∧ left Q z ρ C q ≤ 1.2 := by
  have q2 : q*q ≤ 0.021 := by
    linarith only [mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr (u.trans r.uz)),u,r.uz]
  unfold left
  constructor
  · linarith only [mul_nonneg nc (sq_nonneg q),mul_le_mul_of_nonneg_right ur (sq_nonneg z),
      mul_le_mul_of_nonneg_right r.uz r.nz.le,r.mass,r.nz,u]
  linarith only [r.q1,r.nz,n,mul_nonneg nr (sq_nonneg z),
    mul_le_mul_of_nonneg_right uc (sq_nonneg q),q2]


lemma combine (ni : 0 ≤ i) (ui : i ≤ 1) (nd : 0 ≤ δ)
    (h0 : z-q₀ ≤ δ*(p-X)) (h1 : z-q₁ ≤ δ*(p-Y))
    (h : u ≤ mix i X Y) :
    z-mix i q₀ q₁ ≤ δ*(p-u) := by
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ui),
    mul_le_mul_of_nonneg_left h1 ni,mul_le_mul_of_nonneg_left h nd]

lemma chord (r : Basin δ z T Q) (nh : 0 ≤ C) (uh : C ≤ 3.5)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1)
    (n1 : -0.05 ≤ q₁) (z0 : q₀ ≤ z) (ord : q₁ ≤ q₀) (step : q₀-q₁ ≤ 0.1*T)
    (p0 : Out δ z T Q ρ C q₀ 0) (p1 : Out δ z T Q ρ C q₁ T)
    (ni : 0 ≤ i) (ui : i ≤ 1) (et : i*T=E) :
    Out δ z T Q ρ C (mix i q₀ q₁) E := by
  let q := mix i q₀ q₁
  let U := T+q₀-0
  let V := T+q₁-T
  let X := left Q z ρ C q₀
  let Y := left Q z ρ C q₁
  have yx : Y-X ≤ 1.35*(q₀-q₁) := by
    have b : -0.35 ≤ C*(q₁+q₀) := by
      linarith only [uh,mul_le_mul_of_nonneg_left (by linarith only [n1,ord] : -0.1 ≤ q₁+q₀) nh]
    unfold Y X left
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ord)]
  have h : tilt δ*(Y-X) ≤ U-V := by
    unfold U V
    linarith only [mul_le_mul_of_nonneg_left yx (pt r.span).le,
      mul_le_mul_of_nonneg_right (ut r.span) (sub_nonneg.mpr ord),step,ord]
  have a := mix_phi r.span ni ui
    (show V ≤ U by unfold V U; linarith only [ord,r.nt]) h
  have fq : q₁ ≤ q := by
    unfold q mix
    linarith only [mul_nonneg (sub_nonneg.mpr ui) (sub_nonneg.mpr ord)]
  have gq : q ≤ q₀ := by
    unfold q mix
    linarith only [mul_nonneg ni (sub_nonneg.mpr ord)]
  have ru : -0.05 ≤ mix i U V := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ U by
      unfold V U; linarith only [ord,r.nt]) (sub_nonneg.mpr ui),
      show -0.05 ≤ V by unfold V; linarith only [n1]]
  have b := phi_rise r.span (safe_left r (n1.trans fq) (gq.trans z0) nr ur nh uh).1
    (mix_left ni ui nh) ru
  have e : T+q-E=mix i U V := by unfold U V q mix; linarith only [et]
  unfold Out at *
  apply combine ni ui r.nd p0 p1
  rw [e]
  exact b.trans a

lemma interval (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T) :
    Out δ z T Q ρ C (z*(1-L)-γ*E) E := by
  obtain ⟨⟨ng,ug,nl,cap,nr,ur,nc,uc⟩,p0,p1⟩ := u
  obtain ⟨i,ni,ui,f⟩ := bridged r.nt ne et
  have c := chord r (by linarith only [nc] : 0 ≤ C) uc (by linarith only [nr] : 0 ≤ ρ) ur
    (by linarith only [cap,r.span.small,r.nz] : -0.05 ≤ z*(1-L)-γ*T)
    (by linarith only [mul_nonneg r.nz.le nl] : z*(1-L)-γ*0 ≤ z)
    (by linarith only [mul_nonneg ng r.nt]) (by linarith only [mul_le_mul_of_nonneg_right ug r.nt])
    p0 p1 ni ui f
  rw [show mix i (z*(1-L)-γ*0) (z*(1-L)-γ*T) = z*(1-L)-γ*E by
    unfold mix; rw [← f]; ring] at c
  exact c


lemma later (r : Basin δ z T Q) (h : timing δ z T γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (l : -0.05 ≤ q) (u : q ≤ j) (m : j ≤ z) (cash : Out δ z T Q ρ C q E) :
    Out δ z T Q ρ C j E := by
  obtain ⟨ng,ug,nl,cap,nr,ur,nc,uc⟩ := h
  let X := left Q z ρ C q
  let Y := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  have n : 0 ≤ C := by linarith
  have v : 0 ≤ ρ := by linarith
  have a : Y-X ≤ j-q := by
    have t : C*(j+q) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_left
        (by linarith only [m,u,r.uz] : j+q ≤ 0.288) n,uc]
    unfold X Y left
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr u)]
  have x1 : 0 ≤ X ∧ X ≤ 1.2 := safe_left r l (u.trans m) v ur n uc
  have y1 : 0 ≤ Y ∧ Y ≤ 1.2 := safe_left r (l.trans u) m v ur n uc
  have u1 : U ≤ 0.8 := by unfold U; linarith only [u,m,r.uz,r.ut,ne]
  have v1 : -0.05 ≤ V ∧ V ≤ 0.8 := by unfold V; constructor <;>
    linarith only [l,u,m,r.uz,r.ut,ne,et]
  have k0 : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le (add_nonneg x1.1 y1.1),
      mul_le_mul_of_nonneg_left v1.1 (pt r.span).le,ut r.span]
  have k1 : 1.08+quad δ*(X+Y)+tilt δ*V ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1.2 y1.2) (pw r.span).le,
      mul_le_mul_of_nonneg_left v1.2 (pt r.span).le,ut r.span,uw r.span]
  have k2 : 2.023+tilt δ*X+U+V ≤ 6 := by
    linarith only [mul_le_mul_of_nonneg_left x1.2 (pt r.span).le,ut r.span,u1,v1.2]
  have k3 : phi δ Y V-phi δ X U ≤ 11*(j-q) := by
    rw [phi_diff,show V-U=j-q by unfold U V; ring]
    linarith only [mul_le_mul_of_nonneg_right a k0,
      mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left k2 (sub_nonneg.mpr u)]
  have k4 := mul_le_mul_of_nonneg_left k3 r.nd
  change z-q ≤ δ*(phi δ Q T-phi δ X U) at cash
  change z-j ≤ δ*(phi δ Q T-phi δ Y V)
  linarith only [k4,cash,mul_le_mul_of_nonneg_right r.span.small (sub_nonneg.mpr u),
    mul_nonneg r.nd (sub_nonneg.mpr u)]

lemma pay (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (m : j ≤ z) (cash : z ≤ j+γ*E+z*L) :
    Out δ z T Q ρ C j E := by
  have l : -0.05 ≤ z*(1-L)-γ*E := by
    linarith only [u.1.2.2.2.1,r.span.small,r.nz,mul_le_mul_of_nonneg_left et u.1.1]
  exact later r u.1 ne et l (by linarith only [cash]) m (interval r u ne et)


lemma mix_psi (ni : 0 ≤ i) (ui : i ≤ 1) :
    psi (mix i U V) ≤ mix i (psi U) (psi V) := by
  unfold psi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (sq_nonneg (U-V))]

lemma half_pay (b : Band δ z T) (h : z ≤ 2.48*δ) (ne : 0 ≤ E) (et : E ≤ T)
    (uq : q ≤ z) (cash : z ≤ q+ask δ z T*E+z*spend δ z T) :
    HalfOut δ z T q E := by
  let j := z*(1-spend δ z T)-ask δ z T*E
  have u : j ≤ q := by unfold j; linarith only [cash]
  have w : HalfOut δ z T j E := by
    obtain ⟨a,d⟩ := b.two h
    obtain ⟨i,ni,ui,f⟩ := bridged b.nt ne et
    unfold HalfOut at a d ⊢
    rw [show j=mix i (z*(1-spend δ z T)-ask δ z T*0) (z*(1-spend δ z T)-ask δ z T*T) by
      unfold j mix; rw [← f]; ring]
    apply combine ni ui b.s.pd.le a d
    refine le_trans ?_ (mix_psi ni ui)
    apply le_of_eq
    congr 1
    unfold mix
    linarith only [f]
  have l : psi (T+q-E)-psi (T+j-E) ≤ 4*(q-j) := by
    unfold psi
    linarith only [mul_le_mul_of_nonneg_right
      (show 2.023+(T+q-E)+(T+j-E) ≤ 4 by linarith only [b.ut,b.uz,u,uq,ne]) (sub_nonneg.mpr u)]
  unfold HalfOut at *
  linarith only [w,mul_le_mul_of_nonneg_left l b.s.pd.le,
    mul_le_mul_of_nonneg_right b.s.small (sub_nonneg.mpr u),mul_nonneg b.s.pd.le (sub_nonneg.mpr u)]

lemma half_move (b : Band δ z T) (h : z ≤ 2.48*δ) (f : 2*z ≤ Q)
    (ne : 0 ≤ E) (et : E ≤ T) (uq : q ≤ z)
    (d1 : d=0 ∨ d=1)
    (cash : z ≤ q+ask δ z T*E+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-psi (T+q-E)) := by
  have v := phi_rise b.s (by linarith only [b.pz] : 0 ≤ 2*z) f (by linarith only [b.nt] : -0.05 ≤ T)
  have c : z ≤ q+ask δ z T*E+z*spend δ z T := by
    rw [show loss δ z T (ask δ z T) = z*spend δ z T by rfl] at cash
    rcases d1 with rfl|rfl <;> linarith only [cash,mul_nonneg b.pz.le b.sf0]
  exact (half_pay b h ne et uq c).trans (mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) b.s.pd.le)


lemma Band.fee_top (b : Band δ z T) : factor δ z ≤ 0.072 := by
  unfold factor
  linarith only [b.s.top,mul_le_mul b.uz b.uz b.pz.le (by norm_num : (0:ℝ) ≤ 0.144)]

lemma Band.fee_pos (b : Band δ z T) : 0 ≤ factor δ z := Bay.factor_nn b.s _

lemma Basin.residual (r : Basin δ z T Q) (b : Band δ z T)
    (x1 : 4*z-2*z*z-2*j ≤ X) (x2 : 0.964*Q-(2*z+z*z) ≤ X)
    (ju : j ≤ U) (lj : z-2.3*δ ≤ j) (nj : 0 ≤ j) :
    factor δ z ≤ δ*(2-factor δ z)*(1.08+quad δ*X+tilt δ*U) +
      δ*factor δ z*(2.023-1.8*z) := by
  obtain ⟨p,np,up,hp⟩ := result8 r.box r.sp
  have a : quad δ*(4*z-2*z*z) ≤ quad δ*X+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left x1 (pw r.span).le,
      mul_le_mul_of_nonneg_right (uw r.span) nj,mul_le_mul_of_nonneg_right (lt r.span) nj,
      mul_le_mul_of_nonneg_left ju (pt r.span).le,nj]
  have c : quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ) ≤
      δ*(quad δ*X+tilt δ*U) := by
    have d : 0.964*floor δ z T-(2*z+z*z)*δ ≤ δ*X := by
      linarith only [r.big,mul_le_mul_of_nonneg_left x2 r.nd]
    linarith only [mul_le_mul_of_nonneg_left d (pw r.span).le,
      mul_le_mul_of_nonneg_left (lj.trans ju) (mul_nonneg r.nd (pt r.span).le)]
  have q : δ*1.08+p*quad δ*δ*(4*z-2*z*z)+
      (1-p)*(quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ)) ≤
      δ*(1.08+quad δ*X+tilt δ*U) := by
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg np r.nd),
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr up)]
  unfold rebate at hp
  linarith only [hp,mul_le_mul_of_nonneg_left q (show 0 ≤ 2-factor δ z by linarith only [b.fee_top])]

lemma phi_below (s : Span δ) (nx : -0.144 ≤ X) (xy : X ≤ Y) (u : 0 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have h : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add nx (nx.trans xy)) (pw s).le,
      uw s,mul_nonneg (pt s).le u]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) h]


lemma guard (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (jq : q ≤ j) (uj : j ≤ z) (sc : j-q ≤ factor δ z*h)
    (lj : z-2.3*δ ≤ j) (et : E ≤ T) (u : timing δ z T γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q) :
    j-q ≤ δ*(phi δ (left Q z ρ C j) (T+j-E)-phi δ X (T+q-E)) := by
  let Y := left Q z ρ C q-2*h
  let Z := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  let n := factor δ z
  have h1 := b.fee_top
  have nj := nq.trans jq
  have k : 0 ≤ C := by linarith only [u.2.2.2.2.2.2.1]
  have v : 0 ≤ ρ := by linarith only [u.2.2.2.2.1]
  have m : ρ ≤ 1 := u.2.2.2.2.2.1
  have yx : X ≤ Y := by unfold Y; linarith only [ux]
  have ly : -z ≤ Y := by linarith only [lx,yx,nq]
  have lt : Y+((2-n)*h) ≤ Z := by
    unfold Y Z n left
    linarith only [sc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nq jq 2) k]
  have a : 4*z-2*z*z-2*j ≤ Y+Z := by
    unfold Y Z left
    linarith only [ph,jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z),mul_le_mul_of_nonneg_right r.uz r.nz.le,r.nz]
  have c : 0.964*Q-(2*z+z*z) ≤ Y+Z := by
    unfold Z left
    linarith only [sc,sh,mul_le_mul_of_nonneg_right h1 nh,
      lx.trans yx,mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z)]
  have ny : 0 ≤ Y+Z := by linarith only [a,uj,r.nz,mul_le_mul_of_nonneg_right r.uz r.nz.le]
  have ju : j ≤ V := by unfold V; linarith only [et]
  have nu : 0 ≤ U := by unfold U; linarith only [et,nq]
  have nv := nj.trans ju
  have sub : V-U=j-q := by unfold V U; ring
  have l := r.residual b a c ju lj nj
  have ab : 0 ≤ 1.08+quad δ*(Y+Z)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le ny,mul_nonneg (pt r.span).le nv]
  have ac : 2.023-1.8*z ≤ 2.023+tilt δ*Y+U+V := by
    linarith only [nu,nv,mul_le_mul_of_nonneg_left ly (pt r.span).le,
      mul_le_mul_of_nonneg_right (SpanPrice.ut r.span) r.nz.le]
  have p : (2-n)*h*(1.08+quad δ*(Y+Z)+tilt δ*V)+(j-q)*(2.023-1.8*z)
      ≤ phi δ Z V-phi δ X U := by
    linarith only [phi_diff δ Y Z U V,phi_below r.span (by linarith only [lx,r.uz,nq]) yx nu,
      mul_le_mul_of_nonneg_right (show (2-n)*h ≤ Z-Y by linarith only [lt]) ab,
      mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr jq),
      congrArg (fun x => x*(2.023+tilt δ*Y+U+V)) sub]
  have low : 0 ≤ 1-δ*(2.023-1.8*z) := by
    linarith only [r.span.top,mul_nonneg r.nd r.nz.le]
  change j-q ≤ δ*(phi δ Z V-phi δ X U)
  unfold n at p
  linarith only [mul_le_mul_of_nonneg_right l nh,mul_le_mul_of_nonneg_right sc low,
    mul_le_mul_of_nonneg_left p r.nd]


lemma refund (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (u : Ends δ z T Q γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q)
    (price : z ≤ q+γ*E+factor δ z*h+z*L) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  let j := min z (q+factor δ z*h)
  have jq : q ≤ j := le_min uq (le_add_of_nonneg_right (mul_nonneg b.fee_pos nh))
  have uj : j ≤ z := min_le_left ..
  have sc : j-q ≤ factor δ z*h := sub_le_iff_le_add'.mpr (min_le_right ..)
  have p : z ≤ j+γ*E+z*L := by
    unfold j
    rcases le_total z (q+factor δ z*h) with i|i
    · rw [min_eq_left i]
      linarith only [mul_nonneg u.1.1 ne,mul_nonneg r.nz.le u.1.2.2.1]
    rw [min_eq_right i]
    linarith only [price]
  have lj : z-2.3*δ ≤ j := by
    linarith only [p,mul_le_mul_of_nonneg_left et u.1.1,u.1.2.2.2.1]
  have a := guard r b nh ph sh nq jq uj sc lj et u.1 lx ux
  have c := pay r u ne et uj p
  unfold Out at c
  linarith only [a,c]

theorem move (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (d1 : d=0 ∨ d=1)
    (lx : -z+q ≤ X) (ux : X+speed d z q+2*h ≤ Q+q-z)
    (price : z ≤ q+Bay.limit δ z T d*E+Bay.Reef.factor δ z*h+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  rw [show loss δ z T (ask δ z T) = z*spend δ z T from rfl,
    show Bay.Reef.factor δ z = factor δ z from rfl] at price
  unfold speed at ux
  rcases d1 with rfl|rfl
  · refine refund r b nh ph sh nq uq ne et (r.high b) lx ?_ (by simpa [Bay.limit] using price)
    unfold left
    linarith only [ux]
  refine refund r b nh ph sh nq uq ne et (r.low b) lx ?_ (by simpa [Bay.limit] using price)
  unfold left
  linarith only [ux]

end Mast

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
namespace Mast
open Arcs Coast SpanPrice
open Bay (Span)
variable {z d T : ℝ}

def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2*δ ∧ M ≤ δ*phi δ (A+M) T

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))

section
variable {A M A' T' M' Q q : ℝ}

lemma cap (p : Span δ) (n : 0 ≤ Q) (nt : 0 ≤ T) (u : Q+1.625*T ≤ 1+2*δ) :
    phi δ Q T ≤ 1.99 := by
  have x : Q+1.625*T ≤ 1.044 := by linarith only [u,p.top]
  have b : phi δ Q T ≤ 1.08*Q+2.023*T+
      (0.70*Q+0.67*T)*(Q+1.625*T) := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right (uw p) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) (mul_nonneg n nt),
      mul_nonneg n nt,sq_nonneg T]
  linarith only [b,x,n,nt,mul_le_mul_of_nonneg_left x
    (show 0 ≤ 0.70*Q+0.67*T by positivity)]

lemma negative (p : Span δ) (na : 0 ≤ A) (nt : 0 ≤ T) (s : A+1.625*T ≤ 1)
    (m : M ≤ 0) : Limit δ A T M := by
  have k : δ*(1.08+tilt δ*T) ≤ 1 := by
    have t : tilt δ*T ≤ 1.2 := by
      linarith only [na,s,mul_le_mul_of_nonneg_right (SpanPrice.ut p) nt]
    linarith only [p.top,mul_le_mul_of_nonneg_left t p.pd.le]
  refine ⟨by linarith only [p.pd,m],?_⟩
  have h : M*(1.08+tilt δ*T) ≤ phi δ (A+M) T := by
    unfold phi
    linarith only [na,nt,sq_nonneg T,mul_nonneg (pw p).le (sq_nonneg (A+M)),
      mul_nonneg (pt p).le (mul_nonneg na nt)]
  linarith only [mul_le_mul_of_nonneg_left h p.pd.le,mul_le_mul_of_nonpos_right k m]

lemma rises (p : Span δ) (na : 0 ≤ A') (ua : A' ≤ A)
    (nt : 0 ≤ T') (lt : T' ≤ T) (s : A+1.625*T ≤ 1)
    (nm : 0 ≤ M) (lm : M ≤ M') (b : Limit δ A' T' M') : Limit δ A T M := by
  have n := na.trans ua
  have nn := nt.trans lt
  have ax := phi_rise p (add_nonneg na (nm.trans lm)) (add_le_add_left ua M')
    (by linarith only [nt] : -0.05 ≤ T')
  have ay : phi δ (A+M') T' ≤ phi δ (A+M') T := by
    linarith only [phi_diff δ (A+M') (A+M') T' T,mul_nonneg (sub_nonneg.mpr lt)
      (show 0 ≤ 2.023+tilt δ*(A+M')+T'+T by
        linarith only [nt,nn,mul_nonneg (pt p).le (add_nonneg n (nm.trans lm))])]
  have t : 1.08+quad δ*(A+M+(A+M'))+tilt δ*T ≤ 5 := by
    linarith only [s,n,nn,lm,b.1,p.top,mul_le_mul_of_nonneg_right (uw p)
      (add_nonneg (add_nonneg n nm) (add_nonneg n (nm.trans lm))),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) nn]
  have a : phi δ (A'+M') T' ≤ phi δ (A+M) T+5*(M'-M) := by
    linarith only [ax,ay,phi_diff δ (A+M) (A+M') T T,
      mul_le_mul_of_nonneg_left t (sub_nonneg.mpr lm)]
  refine ⟨lm.trans b.1, ?_⟩
  linarith only [b.2,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_nonneg (sub_nonneg.mpr lm) (show 0 ≤ 1-5*δ by linarith only [p.top])]

end

lemma reduce (h : System G X w l δ a) (pa : 0 < a) (p : Span δ)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.pd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact negative p (h.energy_nn pa) nn ok (sub_nonpos.mpr sm)
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have nv := d.energy_nn pa
  have c := cap p (add_nonneg nv (show 0 ≤ (∑ i ∈ X,v i)-(a:ℝ) by linarith only [e,pd]))
    (len_nonneg d.pos.nn d.len) (by unfold Safe at s; linarith only [s,e])
  linarith only [e,z.2,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (p : Span δ)
    (s : Safe G X w l 1) : Target G X w l δ 1 := by
  have pd := p.pd
  have ud := p.top
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  rcases le_total (∑ i ∈ X, w i) ((1:ℕ):ℝ) with c|c
  · exact negative p n nt s (sub_nonpos.mpr c)
  have a := phi_rise p (show (0:ℝ) ≤ 0 from le_rfl) (add_nonneg n (sub_nonneg.mpr c))
    (show -0.05 ≤ lengthCost X w l by linarith only [nt])
  unfold Target Limit
  unfold Safe at s
  simp only [Nat.cast_one,phi,zero_mul,zero_add,mul_zero,add_zero] at a
  have k : (2+1.04*δ+lengthCost X w l)*lengthCost X w l ≤ 2 := by
    have m : lengthCost X w l ≤ 0.62 := by linarith only [n,s]
    linarith only [mul_le_mul_of_nonneg_right ud nt,mul_le_mul_of_nonneg_right m nt,m]
  rw [Nat.cast_one]
  exact ⟨by linarith only [j,mul_le_mul_of_nonneg_left k pd.le],
    by
      apply le_trans (by linarith only [j] :
        _ ≤ δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l))
      apply mul_le_mul_of_nonneg_left _ pd.le
      apply le_trans _ a
      linarith only [nt,mul_le_mul_of_nonneg_right ud nt]⟩

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    System G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))


lemma band {A H m : ℝ} (p : Span δ) (v : Zone δ A H m T z) : Band δ z T :=
  ⟨p,v.pz,Bay.Reef.range v p.small,v.nt,v.ut,v.room⟩

lemma excess (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) (z : ℝ) :
    (∑ i ∈ X,w i*surplus G X w z i) + (∑ i ∈ X,w i)*z =
      energy G X w a+((∑ i ∈ X,w i)-(a:ℝ)) := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  unfold energy
  linarith only [e]

lemma bill (v : D.Valid G Y w δ) (sub : Y ⊆ X) (pos : Positive X w) (nf : Nonneg X f) :
    D.margin Y w f ≤ ∑ i ∈ X,w i*f i := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (pos.nn i hi) (nf _ hi)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (sub_le_self _ (v.pay_nn i)) (nf _ (sub hi))

lemma basin {A H m Q : ℝ} (p : Span δ) (v : Zone δ A H m T z) (g : 3 ≤ m)
    (e : H+m*z=Q) (u : Q ≤ A+2*δ) : Basin δ z T Q := by
  refine ⟨p,v.pz,Bay.Reef.range v p.small,v.nt,v.ut,?_,?_,?_⟩
  · linarith only [v.safe,u]
  · unfold floor
    linarith only [mul_le_mul_of_nonneg_left v.small v.pz.le,
      mul_le_mul_of_nonneg_left (show m*z ≤ Q by linarith only [v.nh,e]) p.pd.le]
  · linarith only [v.nh,e,mul_le_mul_of_nonneg_right g v.pz.le]

lemma two {A H m : ℝ} (p : Span δ) (v : Zone δ A H m T z) (u : m ≤ 2+2*δ) :
    z ≤ 2.48*δ ∧ z ≤ 0.054 := by
  have k : m-1+2.31*T ≤ 2.48 := by linarith only [u,p.top,v.ut]
  constructor <;> linarith only [v.small,mul_le_mul_of_nonneg_left k p.pd.le,p.top]

lemma go [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (p : Span δ) (u : Zone δ (energy G X w (a+1)) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2*δ)
    (big : 3 ≤ ∑ i ∈ X,w i)
    (v : Bay.Deal D G X (row G X x) w l δ z (lengthCost X w l) d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Bay.arrange h sub n v
  have t := v.valid.ordered_step h hx er
  have r := March.rate v.kind v.valid.total_nn v.small u.range
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have nf : Nonneg X (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi i hi)
  have nn := v.valid.margin_nn (fun i hi => nf i (sub hi))
  have eu := excess G X w (a+1) z
  have b := basin p u big eu (by linarith only [up])
  have k := bill v.valid sub h.pos nf
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    linarith only [u.safe,e,nd,s,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn,nn]
  intro tail
  unfold Target Limit at *
  rw [new_total D sub,n,e] at tail
  refine ⟨by linarith only [up],?_⟩
  have m := move b (band p u) nn
    (by linarith only [eu,k,mul_le_mul_of_nonneg_right big u.pz.le])
    (by linarith only [s,ge,t.energy_nn pa,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn,
      v.valid.total_nn]) v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) v.kind
    (X:=energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      ((∑ i ∈ X,w i)-(1+z)+D.total-(a:ℝ)))
    (by push_cast at ge; linarith only [ge,t.energy_nn pa])
    (by push_cast; linarith only [s]) v.cost
  push_cast at m ⊢
  linarith only [m,tail.2]


lemma endgame [Fintype V] [Fintype W] (h : System G X w l δ (1+1))
    (gap : Sharp.Gap X l) (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (p : Span δ) (u : Zone δ (energy G X w (1+1)) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z)
    (up : (∑ i ∈ X,w i) ≤ ((1+1:ℕ):ℝ)+2*δ)
    (v : Offer D G (row G X x) w l δ z (lengthCost X w l) d) : Target G X w l δ (1+1) := by
  have sub := row_sub G X x
  obtain ⟨R,er,_⟩ := v.valid.save_order
  have t := v.valid.ordered_step h hx er
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have eu := excess G X w (1+1) z
  have l : 2*z ≤ energy G X w (1+1) + ((∑ i ∈ X,w i)-((1+1:ℕ):ℝ)) := by
    linarith only [eu,u.nh,mul_le_mul_of_nonneg_right u.bm u.pz.le]
  have m := half_move (band p u) (two p u (by push_cast at up; linarith)).1 l nd
    (Climb.def_le h sub v.valid) v.small v.kind v.cost
  have n' := len_nonneg t.pos.nn t.len
  have f := Sharp.last t (gap.update v.valid.toReady sub) p.pd.le
    (by linarith only [p.top] : δ ≤ 0.06) e
  rw [e] at n'
  rw [new_total D sub,n] at f
  refine ⟨by linarith only [up],?_⟩
  unfold psi at m
  have q := mul_le_mul_of_nonneg_right (show 2+1.04*δ ≤ 2.023 by linarith only [p.top]) n'
  push_cast at m ⊢
  linarith only [m,f,mul_le_mul_of_nonneg_left q p.pd.le]

lemma skip [Fintype V] (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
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
  unfold Target at *
  rw [new_total (Arcs.empty V) sub,n,empty_total] at tail
  exact rises p (t.energy_nn pa)
    (by linarith only [s,sq_nonneg z]) (len_nonneg t.pos.nn t.len)
    (by linarith only [e,nd]) safe (sub_nonneg.mpr ge) (by push_cast; linarith only [nz]) tail

def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,u,back⟩ := s
  exact back (j t b g pa u)

lemma wide [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : System G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : 0 ≤ z) (uz : z ≤ 1)
    (total : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+0) := by
  apply Strong.make_wide h box mi nz uz p.pd (p:=0) le_rfl le_rfl (by simp) (by simpa)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  have s : Safe G U w l b := by
    unfold Safe at *
    linarith only [safe,e,len]
  have v := ih b ba t d (gap.mono sub) pb s
  by_contra! g
  apply bad
  apply rises p (t.energy_nn pb) e (len_nonneg t.pos.nn t.len) len safe
    (sub_nonneg.mpr total) _ v
  linarith only [g]

open Multiply

lemma positive [Fintype V] (p : Span δ)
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
  have v := from_system g mi' (by linarith only [p.large]) (by linarith only [p.top]) (by omega) l₁ l₂ s pz
  by_contra bad
  have full := wide p ih g b t s mi' pz.le (by linarith only [v.range]) l₁ bad
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : copies (row G X x) N = row (extend G N) (copies X N) y := (row_eq G X y).symm
  by_cases ea : a = 1
  · subst a
    have sz := (two p v (by push_cast at l₂; linarith only [l₂])).2
    obtain ⟨D,d,r⟩ := Tide.obtain_offer g b (h.pos.mono (row_sub G X x))
      (row_sub G X x) n mi' rfl full v p sz le_rfl
    rw [key] at r
    exact bad (endgame g t sub mass p v l₂ r)
  have big : 3 ≤ ∑ i ∈ copies X N,divide w N i :=
    le_trans (by exact_mod_cast (show 3 ≤ a+1 by omega)) l₁
  obtain ⟨D,d,r⟩ := Bay.obtain_offer g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v p (Bay.route_of v p) l₁ le_rfl
  rw [key] at r
  exact bad (solved (ih a (by omega)) pa (go g b t pa sub mass mi' p v l₁ l₂ big r))


theorem holds (p : Span δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro V _ G X w l h box gap pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p ok
      have u : 0 < a := by omega
      apply reduce h pa p box ok
      intro v t b safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact solved (ih a (by omega)) u (skip t b gap safe u p gt.le hx n mi small)
      exact positive p ih u t b gap safe gt up hx n mi pz


end Mast

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Bloom
variable {Z h m : ℕ} {F : Finset V}

def first (G : SimpleGraph V) (X A I : Finset V) :=
  ∀ J : Finset V, J ⊆ X\A → J.card = I.card → G.IsIndepSet (J:Set V) →
    cnt G I A ≤ cnt G J A

lemma pick (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r) :
    ∃ I ⊆ X\A, I.card = a ∧ Base G X I ∧ first G X A I := by
  let P := (X\A).powerset.filter (fun J : Finset V => J.card=a ∧ G.IsIndepSet (J:Set V))
  have e : P.Nonempty := by
    obtain ⟨I,si,k,b⟩ := M.avoid sub n.le
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr si,k,b.ind⟩⟩
  obtain ⟨I,hi,l⟩ := P.exists_min_image (fun J => cnt G J A) e
  obtain ⟨si,k,ind⟩ := mem_filter.mp hi
  have s := mem_powerset.mp si
  refine ⟨I,s,k,⟨s.trans sdiff_subset,ind,by rw [k]; exact M.cap⟩,?_⟩
  intro J sj e i
  exact l J (mem_filter.mpr ⟨mem_powerset.mpr sj,e.trans k,i⟩)

lemma contact (si : I ⊆ X\A) (m : Base G X I) (f : first G X A I) (hi : i ∈ I)
    (hx : x ∈ row G (X\A) I i) : deg G A i ≤ deg G A x := by
  obtain ⟨xx,px⟩ := mem_filter.mp hx
  have y (u : V) (hu : u ∈ I.erase i) : x ≠ u ∧ ¬ G.Adj x u := by
    obtain ⟨ni,vi⟩ := mem_erase.mp hu
    have n : u ∉ Davis617.support G I x := by simpa [px] using ni
    exact ⟨fun e => n (mem_filter.mpr ⟨vi,.inl e.symm⟩),
      fun e => n (mem_filter.mpr ⟨vi,.inr e.symm⟩)⟩
  have nx : x ∉ I.erase i := fun h => (y x h).1 rfl
  have p : G.IsIndepSet (↑(insert x (I.erase i)) : Set V) :=
    indep_insert (fun _ u _ v => m.ind (mem_erase.mp u).2 (mem_erase.mp v).2)
      (fun _ h => (y _ h).2)
  have a := f _ (insert_subset_iff.mpr ⟨xx,(erase_subset _ _).trans si⟩)
    ((card_insert_of_notMem nx).trans (card_erase_add_one hi)) p
  rw [cnt_insert G nx] at a
  have b := cnt_erase G A hi
  omega

lemma charge (M : Core G r X a) (n : A.card=r) (small : mass Gᶜ A ≤ 2*h)
    (si : I ⊆ X\A) (m : Base G X I) (f : first G X A I) (hi : i ∈ I) :
    (row G (X\A) I i).card * deg G A i ≤ (row G (X\A) I i).card + h := by
  let W := row G (X\A) I i
  have b : Base G (X\A) I := ⟨si,m.ind,m.cap.mono sdiff_subset⟩
  have c : mass Gᶜ W = 0 := indep_mass ((isIndepSet_compl G).mpr (b.row_cl hi))
  have dj : Disjoint A W :=
    disjoint_right.mpr (fun _ hy => (mem_sdiff.mp (row_sub G (X\A) I i hy)).2)
  have j := M.pal.small_mass (A∪W)
  rw [mass_union _ dj,card_union_of_disjoint dj,c,n] at j
  have p := cnt_compl G dj
  rw [n] at p
  have u := cnt_sum G W A _ (fun _ hy => contact si m f hi hy)
  change W.card * _ ≤ W.card + h
  linarith only [j,p,u,small,congrArg (· * W.card)
    (show r-1+1=r by have := M.hr; omega)]


lemma pair (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (hx : x ∈ A) (hy : y ∈ A) (ne : y ≠ x) (bad : ¬G.Adj x y) :
    3*r ≤ deg G X x+1+(deg G X y+1)+h := by
  have ma := M.lo
  have c : PairBound G X ((a-2)*r) := by
    have v : IndepCap G X (a-2+2) := by rw [Nat.sub_add_cancel (by omega)]; exact M.cap
    exact v.pair_bound (M.strict (by omega))
  have b := c.outside sub hx hy ne.symm bad
  have w := card_sdiff_add_card_eq_card sub
  have k := M.n
  have g := congrArg (· * r) (show a-2+2=a by omega)
  rw [add_mul] at g
  have sl := mass_erase Gᶜ hx
  have sl' := mass_erase Gᶜ (show y ∈ A.erase x from mem_erase.mpr ⟨ne,hy⟩)
  have eq := deg_erase_loss Gᶜ A x y
  have dx := deg_self_compl G hx
  have dy := deg_self_compl G hy
  have ex := deg_split G sub x
  have ey := deg_split G sub y
  omega

lemma local_charge (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    r*(r+Z)+(r-(2*Z+h)) ≤ cnt G A X+r := by
  have hr := M.hr
  have c : ¬ G.IsClique (A:Set V) := fun e => by have := M.cl A sub e; omega
  have w : ∃ x ∈ A, ∃ y ∈ A, y ≠ x ∧ ¬G.Adj x y := by
    by_contra! d
    exact c fun i hi j hj ne => d i hi j hj ne.symm
  obtain ⟨x,hx,y,hy,ne,bad⟩ := w
  have yx := mem_erase.mpr ⟨ne,hy⟩
  have u := pair M sub n small hx hy ne bad
  have f := cnt_erase G X hx
  have g := cnt_erase G X yx
  have b := card_erase_add_one hx
  have d := card_erase_add_one yx
  have v := cnt_sum G ((A.erase x).erase y) X (r+Z-1) (fun i hi =>
    by have := lo i (sub (mem_of_mem_erase (mem_of_mem_erase hi))); omega)
  rw [n] at b
  have e : ((A.erase x).erase y).card+2=r := by omega
  have er : ((A.erase x).erase y).card * (r+Z-1) + r+2*(r+Z)=r*(r+Z)+2 := by
    have q : r+Z-1+1=r+Z := by omega
    linarith only [congrArg (· * (r+Z)) e,congrArg (((A.erase x).erase y).card * ·) q,e]
  have l := lo x (sub hx)
  have j := lo y (sub hy)
  omega

lemma row_bound (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h) (si : I ⊆ X\A)
    (m : Base G X I) (f : first G X A I) (hi : i ∈ I) (u : 2 ≤ deg G A i) :
    (row G (X\A) I i).card + deg G A i ≤ h+2 := by
  have c := charge M n small si m f hi
  have d : Base G (X\A) I := ⟨si,m.ind,m.cap.mono sdiff_subset⟩
  have l := card_pos.mpr (show (row G (X\A) I i).Nonempty from ⟨i,d.row_mem hi⟩)
  obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le u
  rw [he] at c ⊢
  linarith only [c,Nat.mul_le_mul_right k l]

structure Record (r Z a h m e : ℕ) : Prop where
  ma : m ≤ a
  bal : ∀ t : ℕ, 2*t*r+m ≤ 2*t*a+m^2+h*t*(t+1)
  row : 2*(a*r+1-r)+2*r+(r-(2*Z+h)) ≤
    (a-m)*r+m*(h+2)+a*(r+Z)+e
  pay : e+Z*(a*r+1) ≤ r^2+1
  alt : e+Z*(a*r+1)+(r-1)*(3*a-1) ≤ (a*r+1)*a

lemma record (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    ∃ m e, Record r Z a h m e := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have si' := si.trans sdiff_subset
  have hr := M.hr
  let P := I.filter (fun i => 2 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have cn := card_sdiff_add_card_eq_card sp
  have c : cnt G (I\P) A ≤ a-P.card := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      simp [P,u] at v
      omega
    rw [smul_eq_mul,mul_one]
    omega
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have k := cnt_sdiff (G:=G) sp A
  have l : r + P.card ≤ a + cnt G P A := by omega
  have u := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo i hi; omega)
  change _ ≤ mass G X at u
  have er : X.card*(r+Z-1)+X.card=X.card*(r+Z) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le
    (show X.card*(r+Z) ≤ mass G X + X.card by omega)
  refine ⟨P.card,e,by rw [← na]; exact card_le_card sp,?_,?_,?_,?_⟩
  · intro t
    have dj : Disjoint A P :=
      disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si (sp hy))).2
    have g := M.pal.mixed dj (d:=0) (by omega) t
    linarith only [g,mass_upper Gᶜ P,Nat.mul_le_mul_left (4*t) l,
      Nat.mul_le_mul_right (t*(t+1)) small]
  · let R := row G (X\A) I
    have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
    have sr : (∑ i ∈ P,(R i).card)+cnt G P A ≤ P.card*(h+2) := by
      rw [cnt,← sum_add_distrib]
      exact sum_le_card_nsmul _ _ _ (fun i hi =>
        row_bound M n small si b f (sp hi) (mem_filter.mp hi).2)
    have sf : (∑ i ∈ I\P,(R i).card) ≤ (I\P).card*(r-1) :=
      sum_le_card_nsmul _ _ _ (fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
        (w.row_cl (mem_sdiff.mp hi).1))
    have rs := sum_sdiff (f:=fun i => (R i).card) sp
    have nr : (I\P).card*(r-1)+(I\P).card = (a-P.card)*r := by
      rw [← mul_add_one,Nat.sub_add_cancel (by omega),card_sdiff_of_subset sp,na]
    have bound : (∑ i ∈ I,(R i).card)+r ≤ (a-P.card)*r+P.card*(h+2) := by omega
    have o := row_total w
    have num := card_sdiff_add_card_eq_card sub
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,card_sdiff_of_subset sub,n,M.n] at o
    have fc : cnt G I (X\A) + cnt G I A = cnt G I X := by
      unfold cnt
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => deg_split G sub i)
    change 2*(a*r+1-r) ≤ (∑ i ∈ I, (R i).card)+(cnt G I (X\A)+a) at o
    have right : 2*(a*r+1-r)+2*r ≤ (a-P.card)*r+P.card*(h+2)+(cnt G I X+a) := by omega
    have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
    have sx : A∪I ⊆ X := union_subset sub si'
    have all := cnt_sdiff (G:=G) sx X
    unfold cnt at all
    rw [sum_union dj] at all
    change cnt G (X\(A∪I)) X+(cnt G A X+cnt G I X)=mass G X at all
    have ord := cnt_sum G (X\(A∪I)) X (r+Z-1)
      (fun i hi => by have := lo i (mem_sdiff.mp hi).1; omega)
    have eq := card_sdiff_add_card_eq_card sx
    rw [card_union_of_disjoint dj,n,na] at eq
    have ar : (X\(A∪I)).card*(r+Z-1)+(X\(A∪I)).card+(r+a)*(r+Z)=X.card*(r+Z) := by
      rw [← mul_add_one,Nat.sub_add_cancel (by omega),← add_mul,eq]
    linarith only [right,all,he,ord,ar,eq,local_charge M sub n small lo]
  · rw [M.n] at he
    have g := M.pay
    rw [M.n] at g
    linarith only [g,he]
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at he g
  have h : r-1+1=r := by omega
  have c : a-1+1=a := by have := M.lo; omega
  have k : 3*a-1+1=3*a := by have := M.lo; omega
  linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
    congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,congrArg (fun m => (r-1)*m) k,
    congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]


def limit (r Z a : ℕ) :=
  min (r^2+1-Z*(a*r+1)) ((a*r+1)*a-(Z*(a*r+1)+(r-1)*(3*a-1)))

def bound (r Z a h : ℕ) :=
  min a ((a*Z+limit r Z a-(2+(r-(2*Z+h))))/(r-(h+2)))

def omitAt (r Z a h : ℕ) : Bool :=
  let t := (r-a)/h
  let m := bound r Z a h
  decide (h+2 < r ∧ 2*t*a+m^2+h*t*(t+1) < 2*t*r+m)

lemma excludes {e : ℕ} (hd : 0 < a) (b : Record r Z a h m e)
    (p : omitAt r Z a h) : False := by
  unfold omitAt at p
  dsimp only [decide_eq_true_eq] at p
  have l := of_decide_eq_true p
  have e1 : e ≤ limit r Z a :=
    le_min (by have := b.pay; omega) (by have := b.alt; omega)
  have u : m ≤ bound r Z a h := by
    apply le_min b.ma
    refine (Nat.le_div_iff_mul_le (by have := l.1; omega)).mpr ?_
    have z := b.row
    have v : r ≤ a*r+1 := by nlinarith
    have eq := Nat.sub_add_cancel v
    have q := Nat.sub_add_cancel b.ma
    have g := Nat.sub_add_cancel l.1.le
    have s : m*(r-(h+2))+(2+(r-(2*Z+h))) ≤ a*Z+limit r Z a := by
      linarith only [z,e1,eq,congrArg (· * r) q,congrArg (m * ·) g]
    omega
  have y : m^2+bound r Z a h ≤ (bound r Z a h)^2 + m := by
    rcases eq_or_lt_of_le u with f|f
    · rw [f]
    nlinarith
  linarith only [b.bal ((r-a)/h),l.2,y]

lemma few [Fintype V] (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1)
    (p : omitAt r Z a h) : Few G X r (h+1) := by
  intro A s n
  by_contra! v
  have ce := Packet617.Pool.two_pins (Packet617.fromGraph G) A
  rw [Packet617.Pool.missing_count] at ce
  obtain ⟨_,_,b⟩ := record M s n (h:=h) (by omega) lo
  exact excludes (by have := M.lo; omega) b p

def test (r Z H : ℕ) : Bool :=
  decide (1 ≤ H) && (List.range (r/Z+1)).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a) || omitAt r Z a (H-1)

lemma tested [Fintype V] (M : Core G r X a) (nz : 1 ≤ Z) (za : Z*a < r) (pa : Z+3 ≤ a)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) (p : test r Z h) : Few G X r h := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at p
  have u : a ≤ r/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm]; exact za.le)
  have l := p.2 a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at l
  have b := few M lo (l.resolve_left (by omega))
  rwa [Nat.sub_add_cancel p.1] at b

end Bloom

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Garden
variable {C F : Finset V} {k Z D H L M : ℕ}

lemma arc (k d : ℕ) : (d+1)*(2*k-d) ≤ k*(k+1) := by
  rcases le_total d (2*k) with s|s
  · have e := Nat.sub_add_cancel s
    have g : (d+1)*(2*k) ≤ k*(k+1)+(d+1)*d := by
      rcases le_or_gt k d with h|h
      · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_of_lt h)
      nlinarith
    linarith only [congrArg ((d+1)*·) e,g]
  simp [Nat.sub_eq_zero_of_le s]

def tip (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ) (i : V) :=
  (2*k-deg G F i)*w i

lemma choose (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ) :
    ∃ I ⊆ F, G.IsIndepSet (I:Set V) ∧
      (∑ i ∈ F, tip G F w k i) ≤ k*(k+1)*(∑ i ∈ I, w i) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨x,hx,l⟩ := F.exists_max_image (tip G F w k) ne
    have s := block_subset G hx
    have q : F\block G F x ⊂ F := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (block_free G (h hx)).1 rfl
    obtain ⟨I,si,ind,t⟩ := ih _ q
    have ins : G.IsIndepSet (↑(insert x I) : Set V) :=
      indep_insert ind (fun _ hi => (block_free G (si hi)).2)
    refine ⟨insert x I,insert_subset_iff.mpr ⟨hx,si.trans sdiff_subset⟩,ins,?_⟩
    rw [sum_insert (show x ∉ I from fun h => (block_free G (si h)).1 rfl),
      mul_add, add_comm, ← sum_sdiff s]
    refine add_le_add (le_trans (sum_le_sum (fun i _ => ?_)) t) ?_
    · unfold tip
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (deg_mono G sdiff_subset _) _)
    exact le_trans (sum_le_card_nsmul _ _ _ (fun i hi => l i (s hi))) (by
      rw [smul_eq_mul,block_card,tip,← mul_assoc]
      exact Nat.mul_le_mul_right _ (arc _ _))

lemma weighted (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ)
    (uw : ∀ i ∈ F, w i ≤ L)
    (lim : ∀ I ⊆ F, G.IsIndepSet (I:Set V) → (∑ i ∈ I,w i) ≤ M) :
    2*k*(∑ i ∈ F,w i) ≤ k*(k+1)*M+mass G F*L := by
  obtain ⟨I,si,ind,t⟩ := choose G F w k
  refine le_trans ?_ (add_le_add (t.trans (Nat.mul_le_mul_left _ (lim I si ind))) le_rfl)
  rw [mass,cnt,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold tip
  have v : 2*k ≤ 2*k-deg G F i+deg G F i := by omega
  exact (Nat.mul_le_mul_right _ v).trans (by
    rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (uw i hi)) _)


def lack (G : SimpleGraph V) (X C : Finset V) (r : ℕ) (i : V) :=
  r-(deg G (X\C) i + 1)

lemma cover (M : Core G r X a) (sc : C ⊆ X)
    (si : I ⊆ X\C) (ind : G.IsIndepSet (I:Set V)) (pos : I.Nonempty) :
    I.card*r+1 ≤ C.card+∑ i ∈ I,(deg G (X\C) i+1) := by
  let T := I.biUnion (block G (X\C))
  have sub : T ⊆ X\C := by
    intro i hi
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp hi
    exact block_subset G (si hj) u
  have s := si.trans sdiff_subset
  have l := M.cap I s ind
  have e : I.card+(a-I.card)=a := Nat.add_sub_of_le l
  have p : a-I.card < a := by have := card_pos.mpr pos; omega
  have cap : IndepCap G ((X\C)\T) (a-I.card) := by
    apply M.cap.delete_set s ind _ _ e
    · intro v hv
      obtain ⟨u,b⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,fun h => b
        (mem_biUnion.mpr ⟨v,h,mem_insert_self ..⟩)⟩
    intro v hv i hi no
    obtain ⟨u,b⟩ := mem_sdiff.mp hv
    exact b (mem_biUnion.mpr ⟨i,hi,mem_insert_of_mem
      (mem_filter.mpr ⟨u,no.symm⟩)⟩)
  have k := M.strict p _ (sdiff_subset.trans sdiff_subset) cap
  have cnt : T.card ≤ ∑ i ∈ I,(deg G (X\C) i+1) := by
    apply card_biUnion_le.trans
    simp [block_card]
  have t := congrArg (· * r) e
  rw [add_mul] at t
  have u := card_sdiff_add_card_eq_card sub
  have v := card_sdiff_add_card_eq_card sc
  have n := M.n
  omega

lemma total (M : Core G r X a) (sc : C ⊆ X)
    (si : I ⊆ X\C) (ind : G.IsIndepSet (I:Set V)) :
    (∑ i ∈ I,lack G X C r i) ≤ C.card-1 := by
  let J := I.filter (fun i => deg G (X\C) i + 1 ≤ r)
  have sj : J ⊆ I := filter_subset ..
  have eq : (∑ i ∈ I,lack G X C r i) = ∑ i ∈ J,lack G X C r i := by
    refine (sum_subset sj ?_).symm
    intro i hi hj
    simp [J,hi] at hj
    exact Nat.sub_eq_zero_of_le (show r ≤ deg G (X\C) i+1 by omega)
  rw [eq]
  rcases J.eq_empty_or_nonempty with e|ne
  · simp [e]
  have t := cover M sc (sj.trans si) (fun _ x _ y => ind (sj x) (sj y)) ne
  have b : (∑ i ∈ J,lack G X C r i)+(∑ i ∈ J,(deg G (X\C) i+1))=J.card*r := by
    rw [← sum_add_distrib, ← smul_eq_mul]
    exact sum_eq_card_nsmul (fun i hi => Nat.sub_add_cancel (mem_filter.mp hi).2)
  omega

lemma upper (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    mass G X+X.card ≤ X.card*(r+Z)+Bloom.limit r Z a := by
  have hr := M.hr
  have u := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo i hi; omega)
  change _ ≤ mass G X at u
  have er : X.card*(r+Z-1)+X.card=X.card*(r+Z) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le
    (show X.card*(r+Z) ≤ mass G X + X.card by omega)
  rw [he]
  apply Nat.add_le_add_left
  unfold Bloom.limit
  apply le_min
  · have g := M.pay
    rw [M.n] at he g
    have l : e + Z*(a*r+1) ≤ r^2+1 := by linarith only [g,he]
    omega
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at he g
  have h : r-1+1=r := by omega
  have c : a-1+1=a := by have := M.lo; omega
  have v : 3*a-1+1=3*a := by have := M.lo; omega
  have l : e + (Z*(a*r+1)+(r-1)*(3*a-1)) ≤ (a*r+1)*a := by
    linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
      congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,
      congrArg (fun m => (r-1)*m) v,congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]
  omega


lemma energy (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) (sf : F ⊆ X) :
    cnt G F X+F.card ≤ F.card*(r+Z)+Bloom.limit r Z a := by
  have u := cnt_sum G (X\F) X (r+Z-1) (fun i hi =>
    by have := lo i (mem_sdiff.mp hi).1; omega)
  have hr := M.hr
  have v : (X\F).card*(r+Z-1)+(X\F).card+F.card*(r+Z)=X.card*(r+Z) := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega),← add_mul,card_sdiff_add_card_eq_card sf]
  have c := cnt_sdiff (G:=G) sf X
  change _=mass G X at c
  linarith only [upper M lo,c,card_sdiff_add_card_eq_card sf,u,v]

lemma area (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1)
    (sc : C ⊆ X) (sf : F ⊆ X\C) (cl : G.IsClique (C:Set V))
    (n : C.card+F.card=r+Z) (j : ℕ) :
    let L := r-F.card
    2*j*F.card*L+L*(2*(r-1)*Z+F.card) ≤
      (2*j+2*L)*cnt Gᶜ F C+L*F.card^2+j*(j+1)*(C.card-1)+2*j*Bloom.limit r Z a := by
  let L := r-F.card
  have dj : Disjoint C F := disjoint_right.mpr (fun _ hi => (mem_sdiff.mp (sf hi)).2)
  have mass' : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr cl)
  have u : mass G F+2*(r-1)*Z+F.card ≤ 2*cnt Gᶜ F C+F.card^2 := by
    have b := M.pal.small_mass (C∪F)
    rw [mass_union _ dj,card_union_of_disjoint dj,n,mass'] at b
    linarith only [b,mass_compl G F]
  have cap (i : V) (hi : i ∈ F) : lack G X C r i ≤ L := by
    have a := lo i (mem_sdiff.mp (sf hi)).1
    have b := deg_bound G C i
    have c := deg_split G sc i
    unfold lack L
    omega
  have w := weighted G F _ j cap
    (fun I si ind => total M sc (si.trans sf) ind)
  rcases le_total F.card r with f|f
  · have cl : (∑ i ∈ F,lack G X C r i)+cnt Gᶜ F C+Bloom.limit r Z a ≥ F.card*L := by
      have z : (∑ i ∈ F,lack G X C r i)+cnt Gᶜ F C+(cnt G F X+F.card) ≥
          F.card*(r+C.card) := by
        rw [cnt,cnt,← mul_one F.card,← smul_eq_mul,← sum_const,← sum_add_distrib,
          ← sum_add_distrib,← sum_add_distrib]
        refine le_trans (b:=∑ _i ∈ F,(r+C.card)) ?_ (sum_le_sum (fun i hi => ?_))
        · simp [smul_eq_mul]
        · have a := deg_split G sc i
          have b := deg_compl G (mem_sdiff.mp (sf hi)).2
          unfold lack
          omega
      unfold L
      linarith only [z,energy M lo (sf.trans sdiff_subset),congrArg (F.card * ·) n,
        congrArg (F.card * ·) (Nat.sub_add_cancel f)]
    change 2*j*F.card*L+L*(2*(r-1)*Z+F.card) ≤ _
    unfold L at *
    linarith only [w,Nat.mul_le_mul_left (r-F.card) u,Nat.mul_le_mul_left (2*j) cl]
  simp [Nat.sub_eq_zero_of_le f]
end Garden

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

namespace Torch
open Arcs Mast Wall Coast
open Bay (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def scale := 100000

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (8*X+13*T ≤ 8*(L+(scale+A)*scale*b) ∧
    scale*(X*(1080*r*L+(515*r+8200)*X)+T*(2023*r*L+(1520*r+11530)*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(1080*r*L+(515*r+8200)*X)+T*(2023*r*L+(1520*r+11530)*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)) :
    Mast.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.05 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Mast.phi Mast.quad tilt
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+1.625*t ≤ 1 ∧ Mast.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((scale+A)*scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : scale*(b^2+scale^2)+c*n^2 ≤ X+(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (100000*((b:ℝ)*(100000*Z+n)+(100000*Z:ℝ)^2)+k*(100000:ℝ)^2) =
        100000*((b:ℝ)^2+100000^2)+c*(n:ℝ)^2 := by
      unfold L b n scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 8*X+13*T ≤ 8*(L+(scale+A)*scale*b) := ok'.1
    push_cast at em
    rify at g
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,em,xu,g]
  exact result p e pl pr xt nm xu ok'.2

theorem launch [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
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
  have b := holds p a t (v.box box sub R) (gap.update v.toReady sub) pa
    (by unfold Safe; rwa [line])
  have claim := b.2
  rw [line,D.new_total sub,size,n] at claim
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  rw [norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])


def Credit (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ z u : ℝ) :=
  D.Valid G Y w δ ∧ D.total=z+u*δ ∧
    D.total^2/2 ≤ D.returned G Y+gone G Y (w-D.pay)

lemma pattern [Fintype V] (v : D.Pattern G Y C w δ) (e : D.total=z+u*δ) :
    Credit D G Y w δ z u := by
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  exact ⟨v.toValid,e,by linarith only [a,Savings.half v]⟩

open Pool Local617
variable {s B : ℝ} {S I : Finset V} {N : SimpleGraph V}
lemma pack (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C)
    (pa : δ ≤ 1) (lb : 0 < z+u*δ)
    (bound : z+u*δ ≤ D.total+E.total) (v : D.total ≤ E.total)
    (full : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    ∃ L : Arcs V (W ⊕ U), Credit L G Y w δ z u := by
  have pt := lb.trans_le bound
  let s := (z+u*δ)/(D.total+E.total)
  have ps : 0 < s := div_pos lb pt
  have d : s ≤ 1 := (div_le_one pt).mpr bound
  have A := a.scale_of pa ps d
  have B := b.scale_of pa ps d
  have R := join_valid A B (I:=I) (C:=C) p q j
  have l : (join (D.scale s) (E.scale s)).total=z+u*δ := by
    rw [join_total,scale_total,scale_total,← mul_add]
    exact div_mul_cancel₀ _ pt.ne'
  refine ⟨_,R,l,?_⟩
  have k := bonus A.toReady B.toReady full
  have g : 0 ≤ gone G Y (w-(join (D.scale s) (E.scale s)).pay) :=
    sub_nonneg.mpr (sq_upper _ R.residual)
  rw [l,scale_total] at k
  have r : z+u*δ ≤ 2*(s*E.total) := by
    rw [join_total,scale_total,scale_total] at l
    linarith only [l,mul_le_mul_of_nonneg_left v ps.le]
  rw [l]
  linarith only [k,g,mul_le_mul_of_nonneg_right r lb.le]

lemma from_pins [Fintype V] (pu : 0 < u) (M : Core N r X a) (sub : Y ⊆ X) (sy : S ⊆ Y)
    (ns : S.card = r) (ny : Y.card = r+Z) (nz : 0 < Z) (zz : Z ≤ r-1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (fine : Enough ((r:ℝ)-1) (pins (fromGraph N) S).card Z u) :
    ∃ D : Arcs V ((V × V) ⊕ (V × V)),
      Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) u := by
  let G := fromGraph N
  let B : ℝ := r-1
  let I := touched G S
  let C := S \ I
  let F := Y \ S
  let D := Pool.inner G S δ B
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
      have st : r ≤ (Pool.holes G C i).card + 3*(pins G S).card + 1 := by
        change r-1 ≤ (Pool.holes G C i).card + 3*(pins G S).card at sh
        omega
      unfold B H
      rw [sub_le_iff_le_add,sub_le_iff_le_add]
      exact_mod_cast st) hk
    unfold unitCost at sm
    rw [nf] at sm
    exact sm
  have wg : Within D I := fun e he => touch he
  refine Torch.pack gd bch.valid wg outer_within ?_ d (by positivity) ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    intro i hi hj
    rcases mem_union.mp hj with h|h
    · exact (mem_sdiff.mp h).2 (touched_sub hi)
    · exact (mem_sdiff.mp h).2 hi
  · change (Z:ℝ)+u ≤ H/(H+1-1/B)+Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gu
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
    (br : 45 ≤ B) (hh : 3 ≤ h) (hi : h ≤ 9)
    (lo : 1 ≤ z) (up : z ≤ m)
    (cost : 0 ≤ (B*h-u*(B*h+B-1))*(B*(B-3*h)+3*h*m)-3*h*m^2*(B*h+B-1)) :
    Enough B h z u := by
  have pb : 0 < B := by linarith
  have ph : 0 < h := by linarith
  have pz : 0 < z := by linarith
  have pm : 0 < m := by linarith
  have p : 0 < B*h+B-1 := by nlinarith
  have k : 18 ≤ B-3*h := by linarith
  have ok : 810 ≤ B*(B-3*h) := by nlinarith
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




lemma enough (br : 55 ≤ B) (hh : 3 ≤ H) (hi : H ≤ 9)
    (lo : 1 ≤ Z) (up : Z ≤ 3) (hhz : H = 3 → Z ≤ 1) :
    Enough B H Z 0.749 := by
  have d : 0 ≤ B-55 := by linarith
  have h : B = (B-55)+55 := by ring
  have f : (3:ℝ) ≤ H := by exact_mod_cast hh
  have g : (H:ℝ) ≤ 9 := by exact_mod_cast hi
  have l : (1:ℝ) ≤ Z := by exact_mod_cast lo
  by_cases hi3 : H = 3
  · apply Torch.enough_arith (by linarith) f g l (show (Z:ℝ) ≤ 1 by exact_mod_cast hhz hi3)
    rw [hi3,h]
    generalize B-55=t at d ⊢
    linarith only [d,sq_nonneg t,pow_nonneg d 3]
  apply Torch.enough_arith (by linarith) f g l (show (Z:ℝ) ≤ 3 by exact_mod_cast up)
  have h4 : 4 ≤ H := by omega
  rw [h]
  generalize B-55=t at d ⊢
  interval_cases H <;> norm_num <;> linarith only [d,sq_nonneg t,pow_nonneg d 3]

end Torch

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

namespace Dew
open Local617 Wall Soft
variable {q Z d H j J U L A c u : ℕ} {N : SimpleGraph V} {p : ℝ}
variable {F E : V → ℝ}

def Rich (X : Finset V) (F : V → ℝ) (q Z d : ℕ) : Prop :=
  ∃ a s : ℕ, Z+3 ≤ a ∧ Z*a ≤ q ∧ (q:ℝ)*(∑ i ∈ X, F i) = s ∧
    ∀ j : ℕ,
    let k := Z+d
    let l := q+1-k
    2*j*k*l+l*(2*q*Z+k) ≤
      (2*j+2*l)*s+l*k^2+j*(j+1)*(q-d)+2*j*Bloom.limit (q+1) Z a

lemma rich (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (sc : C ⊆ Y) (cl : Full (fromGraph N) C)
    (pa : Z+3 ≤ a) (za : Z*a < q+1) (mi : ∀ i ∈ X, q+1+Z ≤ deg N X i+1)
    (ny : Y.card=q+1+Z) (n : C.card+d=q+1) :
    Rich (Y\C) (index N C q) q Z d := by
  refine ⟨a,_,pa,by omega,index_sum N C _ pq,?_⟩
  intro j
  have sf : Y\C ⊆ X\C := sdiff_subset_sdiff sy (by rfl)
  have hcard := card_sdiff_add_card_eq_card sc
  have area := Garden.area M mi (sc.trans sy) sf
    (fun i hi k hk ne => (cl i hi k hk).resolve_left ne) (by omega) j
  simpa only [Nat.add_sub_cancel,show (Y\C).card=Z+d by omega,
    show C.card-1 = q-d by omega] using area

def richTest (q a Z d J j : ℕ) : Bool :=
  let k := Z+d
  let l := q+1-k
  decide (0 < j+l ∧
    (j+l)*(2*J+2*q*Z+k)+l*k^2+j*(j+1)*(q-d)+2*j*Bloom.limit (q+1) Z a ≤
      2*j*k*l+l*(2*q*Z+k)+(j+l)*k^2)

def allowed (L U Z d J j : ℕ) : Bool :=
  decide (J=0) || (decide (0 < Z ∧ 2*J+(Z+d) ≤ (Z+d)^2) &&
    (List.range (U+1-L)).all fun w =>
      (List.range ((L+w)/Z+1)).all fun a =>
        decide (a < Z+3) || richTest (L+w) a Z d J j)

lemma rich_test (t : Rich X F q Z d) (hl : L ≤ q) (hu : q ≤ U)
    (ok : allowed L U Z d J j) (nz : J ≠ 0) :
    2*J+(Z+d) ≤ (Z+d)^2 ∧ 2*(q:ℝ)*(Z-∑ i ∈ X,F i)+2*J ≤ ((Z:ℝ)+d)*(Z+d-1:ℝ) := by
  obtain ⟨a,s,pa,za,e,v⟩ := t
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨pz,b⟩,w⟩ := ok.resolve_left nz
  have u := w (q-L) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl] at u
  have bnd : a ≤ q/Z := (Nat.le_div_iff_mul_le pz).mpr (by rw [mul_comm]; exact za)
  have l := (u a (List.mem_range.mpr (by omega))).resolve_left (by omega)
  obtain ⟨h,k⟩ := of_decide_eq_true l
  have y : 2*J+2*q*Z+(Z+d) ≤ 2*s+(Z+d)^2 := by
    apply Nat.le_of_mul_le_mul_left _ h
    linarith only [k,v j]
  rify at y
  exact ⟨b,by linarith only [e,y]⟩

lemma cut (m : Board X F E p q Z d H) (t : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U) (pl : 0 < L)
    (ok : allowed L U Z d J j) :
    2*(L:ℝ)*(Z-∑ i ∈ X,F i)+2*J ≤ ((Z:ℝ)+d)*(Z+d-1:ℝ) := by
  have l : (L:ℝ) ≤ q := by exact_mod_cast hl
  rcases eq_or_ne J 0 with rfl|nz
  · have s := m.slope l pl (show X ⊆ X from by rfl)
    rw [m.size,Nat.cast_add] at s
    simp only [Nat.cast_zero,add_sub_cancel_right,mul_zero,add_zero] at s ⊢
    exact s
  obtain ⟨e,u⟩ := rich_test t hl hu ok nz
  rify at e
  rcases le_total (Z:ℝ) (∑ i ∈ X,F i) with i|i
  · linarith only [e,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(L:ℝ) by positivity)
      (sub_nonpos.mpr i)]
  linarith only [u,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr i)]


def port (L U Z d H A c u J j : ℕ) (ws : List Ticket) : Bool :=
  decide (0 < L ∧ ws.length=Z+d ∧ countPay ws ≤ 0x186a0*L ∧
    2*L*(countCost ws+A)+c*((Z+d)*(Z+d)) <
      2*L*(0x186a0*d+c*Z)+c*(Z+d)+2*c*J) &&
    allowed L U Z d J j &&
    topTest U d u && tests L U d H c u 1 ws

lemma close (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl' : L ≤ q) (hu' : q ≤ U)
    {ws : List Ticket} (ok : port L U Z d H A c u J j ws) :
    (∑ i ∈ X,E i)+unit A < d+(q:ℝ)*p := by
  have hl : (L:ℝ) ≤ q := by exact_mod_cast hl'
  have hu : (q:ℝ) ≤ U := by exact_mod_cast hu'
  simp only [port,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pl,le,py,main⟩,tst⟩,up⟩,ok⟩ := ok
  have t := brd.run hl hu pl up ws (S:=∅) (R:=X) ok (brd.size.trans le.symm)
    (by simp) (empty_union X) (by simp)
  rw [sum_add_distrib,← mul_sum] at t
  have s := cut brd t0 hl' hu' pl tst
  have pc : 0 ≤ unit c := by unfold unit; positivity
  have ep : unit (countPay ws) ≤ (q:ℝ) := by
    apply le_trans _ hl
    unfold unit
    rify at py
    linarith only [py]
  have k : (∑ i ∈ X,E i)+unit c*(∑ i ∈ X,F i) ≤ unit (countCost ws)+q*p :=
    t.trans (add_le_add_right (mul_le_mul_of_nonneg_right ep brd.np) _)
  have pL : (0:ℝ) < L := by exact_mod_cast pl
  apply lt_of_mul_lt_mul_left _ pL.le
  rify at main
  have cost := mul_le_mul_of_nonneg_left s pc
  have bound := mul_le_mul_of_nonneg_left k pL.le
  unfold unit at *
  linarith only [main,cost,bound]


structure Dock where
  high : ℕ
  c : ℕ
  u : ℕ
  gain : ℕ
  slope : ℕ
  ws : List Ticket

def links (U Z d H A : ℕ) (L : ℕ) : List Dock → Bool
  | [] => decide (U < L)
  | v::vs => port L v.high Z d H A v.c v.u v.gain v.slope v.ws && links U Z d H A (v.high+1) vs

def cubes (L U Z H A d : ℕ) : List (List Dock) → Bool
  | [] => decide (0x124f9*Z+A < 0x61a7*d)
  | vs::vss => links U Z d H A L vs && cubes L U Z H A (d+1) vss

lemma run {q : ℕ} (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U)
    {vs : List Dock} (ok : links U Z d H A L vs) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vs generalizing L with
  | nil =>
    have : U < L := of_decide_eq_true ok
    omega
  | cons v vs ih =>
    rw [links,Bool.and_eq_true] at ok
    rcases le_or_gt q v.high with w|w
    · exact close brd t0 hl w ok.1
    exact ih (L:=v.high+1) w ok.2

lemma rangeB {q : ℕ} (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U) (hd : j ≤ d)
    {vss : List (List Dock)} (ok : cubes L U Z H A j vss) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vss generalizing j with
  | nil =>
    have a : 0x124f9*Z+A < 0x61a7*j := of_decide_eq_true ok
    have t := sum_le_sum fun i hi => (brd.step i hi).cap
    rw [sum_const,nsmul_eq_mul,brd.size,Nat.cast_add] at t
    rify at a hd
    unfold unit
    linarith only [t,hd,a,mul_nonneg (Nat.cast_nonneg q) brd.np]
  | cons vs vss ih =>
    rw [cubes,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le hd with w|w
    · subst j
      exact run brd t0 hl hu ok.1
    exact ih w ok.2

def Proof (L U Z H A : ℕ) : Prop :=
  ∀ (V : Type) (X : Finset V) (F E : V → ℝ) (p : ℝ) (q d : ℕ),
    L ≤ q → q ≤ U → Board X F E p q Z d H → Rich X F q Z d →
      (∑ i ∈ X,E i)+unit A < d+q*p

lemma proof (vss : List (List Dock)) (ok : cubes L U Z H A 1 vss) :
    Proof L U Z H A := by
  intro V X F E p q d hl hu b t
  exact rangeB b t hl hu b.zd ok

theorem seek [Fintype V] (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (rate : ((q:ℝ)+1)*δ=1) (pd : 0 < δ) (ud : δ < 1) (nz : 1 ≤ Z)
    (ny : Y.card=q+1+Z) (f : Few N Y (q+1) H)
    (pa : Z+3 ≤ a) (za : Z*a < q+1) (mi : ∀ i ∈ X, q+1+Z ≤ deg N X i+1)
    (hl : L ≤ q) (hu : q ≤ U) (z : Proof L U Z H A) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+unit A) := by
  obtain ⟨J,t,g,p,h,D,m⟩ := start (fromGraph N) Y pd ud
  have u := M.cl (part Y t) (m.book.sub.trans sy)
    (fun i hi j hj ne => (m.chart.cl i hi j hj).resolve_left ne)
  let d := q+1-(part Y t).card
  have w := board (d:=d) m M.pal pq rate nz ny
    (by unfold d; omega) (by unfold d; omega) f
  have e : (part Y t).card+d=q+1 := by unfold d; omega
  have cost := z V _ _ _ _ _ _ hl hu w
    (rich M sy pq m.book.sub m.chart.cl pa za mi ny e)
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



def data1 : List (List Dock) :=
  [[⟨68,0x3bde,0x186a0,0,0,[⟨0x33b3,0x413b38,0x3bdf⟩,⟨0xbfc2,0x12b128,0x3be1⟩]⟩],
   [⟨68,0x4c8d,0x180e2,0,0,[⟨0,0x132a4,0x124fa⟩,⟨0x16fa,0x3cf578,0x791d⟩,⟨0x7b1b,0x15be68,0x4bd6⟩]⟩],
   [⟨68,0x9205,0x17b23,0,0,[⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0xb7d,0x3d7e30,0xb70e⟩,⟨0x5700,0x116ee4,0x8ec3⟩]⟩],
   [⟨68,0x39ea,0x17565,0,0,[⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0x44e,0x174508,0x11533⟩,⟨0x3feb,0x39e838,0x37d8⟩]⟩],
   [⟨68,0x39bc,0x16fa6,0,0,[⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0x2f59,0x4f5880,0x36cf⟩]⟩],
   [⟨68,0x4f07,0x169e8,0,0,[⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0x227f,0x4c4b40,0x49d7⟩]⟩]]

lemma sector1 : Proof 55 68 1 9 0x12494 :=
  proof data1 (by decide +kernel)

def data2 : List (List Dock) :=
  [[⟨68,0x444e,0x186a0,0,0,[⟨0x33b3,0x371590,0x4514⟩,⟨0xbfc2,0x103664,0x444f⟩,⟨0xfd50,0xca06c,0x4450⟩]⟩],
   [⟨68,0x62ed,0x180e2,0,0,[⟨0,0x18c7c,0x124fa⟩,⟨0x16fa,0x371590,0x82e2⟩,⟨0x7b1b,0x100f54,0x6207⟩,⟨0xb8a8,0xb3718,0x6244⟩]⟩],
   [⟨68,0xb6f5,0x17b23,0,0,[⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0xb7d,0x358ef0,0xc598⟩,⟨0x5700,0xc8320,0xb304⟩,⟨0x8e0b,0xa567c,0xb351⟩]⟩],
   [⟨68,0x4148,0x17565,0,0,[⟨0,0x105b8,0x124fa⟩,⟨0,0x105b8,0x124fa⟩,⟨0,0x105b8,0x124fa⟩,⟨0x44e,0x10d88,0x124f4⟩,⟨0x3feb,0x3281b0,0x3ef3⟩,⟨0x7073,0x1d4c00,0x3f61⟩]⟩],
   [⟨68,0x551e,0x16fa6,0,0,[⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0x2f59,0x323390,0x50db⟩,⟨0x5a4c,0x1b0210,0x517d⟩]⟩],
   [⟨68,0x7bd0,0x169e8,0,0,[⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0x227f,0x2f2650,0x73b6⟩,⟨0x48cc,0x18f2b8,0x7499⟩]⟩],
   [⟨68,0xa7d0,0x16429,0,0,[⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0x17f8,0x2a9270,0x9a5c⟩,⟨0x3a65,0x144b50,0x9bd4⟩]⟩],
   [⟨68,0x11073,0x15e6a,0,0,[⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0xefe,0x16cfd8,0xf765⟩,⟨0x2e2a,0x9d788,0xfb3c⟩]⟩],
   [⟨68,0x13cee,0x158ac,0,0,[⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0x71a,0x8e364,0x12065⟩,⟨0x2382,0x81650,0x1213c⟩]⟩]]

lemma sector2 : Proof 55 68 2 9 0x12494 :=
  proof data2 (by decide +kernel)

def data3 : List (List Dock) :=
  [[⟨68,0x4d09,0x186a0,0,0,[⟨0x33b3,0x307258,0x4d0d⟩,⟨0xbfc2,0xe30d0,0x4d0a⟩,⟨0xfd50,0xb2390,0x4d0a⟩,⟨0x11a50,0xa25a8,0x4d0a⟩]⟩],
   [⟨68,0x63e4,0x180e2,0,0,[⟨0,0x19064,0x124fa⟩,⟨0x16fa,0x2d78a0,0x93c7⟩,⟨0x7b1b,0x100590,0x62fa⟩,⟨0xb8a8,0xb3718,0x6337⟩,⟨0xdc2b,0x9a6b4,0x6358⟩]⟩],
   [⟨68,0xd8e5,0x17b23,0,0,[⟨0,0x51c98,0x124fa⟩,⟨0,0x51c98,0x124fa⟩,⟨0xb7d,0x2eebb8,0xd309⟩,⟨0x5700,0x975e0,0xd46b⟩,⟨0x8e0b,0x8a8cc,0xd498⟩,⟨0xb18e,0x8a8cc,0xd498⟩]⟩],
   [⟨68,0x5218,0x17565,0,0,[⟨0,0x14a14,0x124fa⟩,⟨0,0x14a14,0x124fa⟩,⟨0,0x14a14,0x124fa⟩,⟨0x44e,0x151e4,0x124f3⟩,⟨0x3feb,0x268748,0x4f32⟩,⟨0x7073,0x1681b8,0x4fbd⟩,⟨0x921a,0x11b340,0x5006⟩]⟩],
   [⟨68,0x71b1,0x16fa6,0,0,[⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0x2f59,0x263928,0x6bfa⟩,⟨0x5a4c,0x14d408,0x6cc9⟩,⟨0x79a0,0xff208,0x6d54⟩]⟩],
   [⟨68,0x9d66,0x169e8,0,0,[⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0x227f,0x215728,0x933e⟩,⟨0x48cc,0x12b128,0x9458⟩,⟨0x65cc,0xf7cd8,0x94dc⟩]⟩],
   [⟨68,0xbd38,0x16429,0,0,[⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0x17f8,0x1bb1d8,0xc46c⟩,⟨0x3a65,0x10c8e0,0xb002⟩,⟨0x553a,0xd2924,0xb0dc⟩]⟩],
   [⟨68,0x12b46,0x15e6a,0,0,[⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0xefe,0xc6f98,0x111ea⟩,⟨0x2e2a,0x7aae4,0x11531⟩,⟨0x4705,0x7aae4,0x11531⟩]⟩],
   [⟨68,0xa0f2,0x158ac,0,0,[⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0x71a,0x2d2a8,0x1249e⟩,⟨0x2382,0x21cc58,0x905a⟩,⟨0x3a98,0x169540,0x9180⟩]⟩],
   [⟨68,0xa7a8,0x152ed,0,0,[⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0x1a0a,0x1b63b8,0xbd04⟩,⟨0x2f87,0x18a498,0x9826⟩]⟩],
   [⟨68,0xdcab,0x14d2f,0,0,[⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0x117b,0x543a8,0x11fc6⟩,⟨0x258a,0x1410b8,0xc1c4⟩]⟩],
   [⟨68,0xc1d3,0x14770,0,0,[⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0x9a3,0x3ad68,0x123f3⟩,⟨0x1c68,0x210908,0xa5ed⟩]⟩]]

lemma sector3 : Proof 55 68 3 9 0x12494 :=
  proof data3 (by decide +kernel)

def data4 : List (List Dock) :=
  [[⟨68,0x4b44,0x186a0,0,0,[⟨0x44ef,0x25c3f8,0x4b45⟩,⟨0xbfc2,0xe88b4,0x4b4e⟩,⟨0xfd50,0xb5e28,0x4b4e⟩,⟨0x11a50,0xa6040,0x4b45⟩,⟨0x12a4b,0x9e14c,0x4b4c⟩]⟩],
   [⟨68,0x6399,0x180e2,0,0,[⟨0,0x18e70,0x124fa⟩,⟨0x1f98,0x248b78,0x8d0e⟩,⟨0x7b1b,0x100f54,0x62b0⟩,⟨0xb8a8,0xb3718,0x62ed⟩,⟨0xdc2b,0x9a6b4,0x630e⟩,⟨0xf2a9,0x8e364,0x6323⟩]⟩],
   [⟨68,0xc20d,0x17b23,0,0,[⟨0,0x44d90,0x124fa⟩,⟨0,0x44d90,0x124fa⟩,⟨0x113b,0x238d90,0xc933⟩,⟨0x5700,0xb67ec,0xbdec⟩,⟨0x8e0b,0x99cf0,0xbe37⟩,⟨0xb18e,0x99cf0,0xbe37⟩,⟨0xc9e8,0x91dfc,0xbe51⟩]⟩],
   [⟨68,0x601e,0x17565,0,0,[⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0x89d,0x184ac,0x124f4⟩,⟨0x3feb,0x1fa978,0x5cef⟩,⟨0x7073,0x12b128,0x5d58⟩,⟨0x921a,0xeb988,0x5dbd⟩,⟨0xaa74,0xcd140,0x5e03⟩]⟩],
   [⟨68,0x973c,0x16fa6,0,0,[⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨588,0x29fe0,0x124e0⟩,⟨0x2f59,0x1aa068,0x8fbc⟩,⟨0x5a4c,0x10eff0,0x9087⟩,⟨0x79a0,0xeafc4,0x90dc⟩,⟨0x9133,0xcb3f4,0x9140⟩]⟩],
   [⟨68,0xbf83,0x169e8,0,0,[⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0x227f,0x1842f0,0xb365⟩,⟨0x48cc,0xdd8ec,0xb4d7⟩,⟨0x65cc,0xb8efc,0xb57c⟩,⟨0x7c4a,0xab824,0xb5cc⟩]⟩],
   [⟨68,0x10dcd,0x16429,0,0,[⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0x17f8,0xf387c,0xf9c1⟩,⟨0x3a65,0x86e34,0xfcb9⟩,⟨0x553a,0x7f904,0xfd1a⟩,⟨0x6a88,0x7f904,0xfd1a⟩]⟩],
   [⟨68,0x11307,0x15e6a,0,0,[⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0xefe,0x6d40c,0x11ec2⟩,⟨0x2e2a,0x97fa4,0xfdca⟩,⟨0x4705,0x802c8,0xff13⟩,⟨0x5b25,0x802c8,0xff13⟩]⟩],
   [⟨68,0xbc9e,0x158ac,0,0,[⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0x71a,0x3a598,0x12429⟩,⟨0x2382,0x110378,0xd326⟩,⟨0x3a98,0x1022dc,0xb355⟩,⟨0x4d94,0xea600,0xabdb⟩]⟩],
   [⟨68,0xccde,0x152ed,0,0,[⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0x1a0a,0x48828,0x11f4c⟩,⟨0x2f87,0x127690,0xb6ef⟩,⟨0x4171,0xeafc4,0xb7d9⟩]⟩],
   [⟨68,0xb6d8,0x14d2f,0,0,[⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0x117b,0x35f48,0x12380⟩,⟨0x258a,0x150ea0,0xb980⟩,⟨0x3673,0x13c298,0xa4be⟩]⟩],
   [⟨68,0xaae9,0x14770,0,0,[⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0x9a3,0x2f5d0,0x12484⟩,⟨0x1c68,0x15f900,0xcb3e⟩,⟨0x2c63,0x14e790,0xac35⟩]⟩],
   [⟨68,0xbfa1,0x141b1,0,0,[⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨606,0x38270,0x124c9⟩,⟨0x13f9,0x39dc8,0x122f0⟩,⟨0x2317,0x1bc560,0xa577⟩]⟩],
   [⟨68,0xad04,0x13bf3,0,0,[⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0xc1d,0x2f1e8,0x1247f⟩,⟨0x1a6f,0x221a78,0xa730⟩]⟩],
   [⟨68,0x926e,0x13634,0,0,[⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0x4bc,0x253b4,0x124f5⟩,⟨0x1250,0x2a09b8,0xb155⟩]⟩]]

lemma sector4 : Proof 55 68 4 12 0x12494 :=
  proof data4 (by decide +kernel)

def data5 : List (List Dock) :=
  [[⟨68,0x4bca,0x186a0,0,0,[⟨0x5be9,0x1c7528,0x4bce⟩,⟨0xbfc2,0xe752c,0x4bcb⟩,⟨0xfd50,0xb4aa0,0x4bd0⟩,⟨0x11a50,0xa4cb8,0x4bcb⟩,⟨0x12a4b,0x9d788,0x4bcb⟩,⟨0x133c3,0x9932c,0x4bcb⟩]⟩],
   [⟨68,0x6354,0x180e2,0,0,[⟨0,0x18e70,0x124fa⟩,⟨0x2b15,0x1c1380,0x8be7⟩,⟨0x7b1b,0x100f54,0x626c⟩,⟨0xb8a8,0xb3718,0x62a9⟩,⟨0xdc2b,0x9a6b4,0x62ca⟩,⟨0xf2a9,0x8e364,0x62f9⟩,⟨0x101b6,0x877f8,0x62eb⟩]⟩],
   [⟨68,0xc454,0x17b23,0,0,[⟨0,0x46cd0,0x124fa⟩,⟨0,0x46cd0,0x124fa⟩,⟨0x18e4,0x1b3ca8,0xc345⟩,⟨0x5700,0xb2d54,0xc02d⟩,⟨0x8e0b,0x97fa4,0xc073⟩,⟨0xb18e,0x97fa4,0xc073⟩,⟨0xc9e8,0x91438,0xc089⟩,⟨0xdb48,0x89544,0xc0a6⟩]⟩],
   [⟨68,0x8780,0x17565,0,0,[⟨0,0x2385c,0x124fa⟩,⟨0,0x2385c,0x124fa⟩,⟨0,0x2385c,0x124fa⟩,⟨0xe5c,0x23a50,0x124b7⟩,⟨0x3feb,0x17f4d0,0x83a0⟩,⟨0x7073,0x103664,0x8337⟩,⟨0x921a,0xcf850,0x83a2⟩,⟨0xaa74,0xb67ec,0x83ec⟩,⟨0xbc9a,0xa7d8c,0x8421⟩]⟩],
   [⟨68,0xb609,0x16fa6,0,0,[⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0x6e4,0x39fbc,0x12418⟩,⟨0x2f59,0x13fd30,0xad2f⟩,⟨0x5a4c,0xcee8c,0xae30⟩,⟨0x79a0,0xb5464,0xaea1⟩,⟨0x9133,0xadf34,0xaebc⟩,⟨0xa35a,0xad570,0xaebd⟩]⟩],
   [⟨68,0xf1bf,0x169e8,0,0,[⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨245,0x5af14,0x124ad⟩,⟨0x227f,0xf7314,0xe303⟩,⟨0x48cc,0x93184,0xe511⟩,⟨0x65cc,0x86470,0xe588⟩,⟨0x7c4a,0x86470,0xe588⟩,⟨0x8e0b,0x86470,0xe588⟩]⟩],
   [⟨68,0x1164d,0x16429,0,0,[⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0x17f8,0x6fb1c,0x11aa3⟩,⟨0x3a65,0x7d1f4,0x104fd⟩,⟨0x553a,0x7d1f4,0x104fd⟩,⟨0x6a88,0x7d1f4,0x104fd⟩,⟨0x7bb2,0x7d1f4,0x104fd⟩]⟩],
   [⟨68,0xc164,0x15e6a,0,0,[⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0xefe,0x3fb88,0x1229d⟩,⟨0x2e2a,0xd159c,0xd8df⟩,⟨0x4705,0xc8ce4,0xbfb3⟩,⟨0x5b25,0xbf0a4,0xb75c⟩,⟨0x6ba0,0xb7b74,0xb463⟩]⟩],
   [⟨68,0xc30d,0x158ac,0,0,[⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0x71a,0x3e800,0x123fa⟩,⟨0x2382,0x43044,0x11e56⟩,⟨0x3a98,0xea600,0xbd5a⟩,⟨0x4d94,0xde2b0,0xb1e3⟩,⟨0x5d58,0xc8ce4,0xb256⟩]⟩],
   [⟨68,0xb807,0x152ed,0,0,[⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0x1a0a,0x38270,0x12245⟩,⟨0x2f87,0xefde4,0xc852⟩,⟨0x4171,0xe57e0,0xb68b⟩,⟨0x507e,0xdbba0,0xaec4⟩]⟩],
   [⟨68,0xa8ff,0x14d2f,0,0,[⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0x117b,0x2f5d0,0x1240f⟩,⟨0x258a,0xfde80,0xd39c⟩,⟨0x3673,0xf6950,0xb9ca⟩,⟨0x44cd,0xecd10,0xadfe⟩]⟩],
   [⟨68,0x6b6d,0x14770,0,0,[⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0x9a3,0x1adb0,0x124f9⟩,⟨0x1c68,0x150ea0,0xcac8⟩,⟨0x2c63,0x1437c8,0xa81c⟩,⟨0x3a12,0x132658,0x9848⟩]⟩],
   [⟨68,0xa98f,0x141b1,0,0,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨606,0x2e054,0x124e3⟩,⟨0x13f9,0x2e43c,0x12431⟩,⟨0x2317,0x1360f0,0xc5b2⟩,⟨0x3023,0x129da0,0xb0ef⟩]⟩],
   [⟨68,0xc306,0x13bf3,0,0,[⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0xc1d,0x39bd4,0x123dc⟩,⟨0x1a6f,0x3b344,0x12225⟩,⟨0x26e0,0x139b88,0xbed3⟩]⟩],
   [⟨68,0xab9d,0x13634,0,0,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0x4bc,0x2e054,0x124d3⟩,⟨0x1250,0x2e824,0x1244c⟩,⟨0x1e2f,0x1d5f88,0xaa4d⟩]⟩],
   [⟨68,0x9c79,0x13076,0,0,[⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0xaa7,0x28488,0x124d9⟩,⟨0x15fb,0x2191c0,0xb75a⟩]⟩],
   [⟨68,0x7914,0x12ab7,0,0,[⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨865,0x1e848,0x124f7⟩,⟨0xe34,0x2c2c98,0xc2b6⟩]⟩],
   [⟨68,0xcc1d,0x124f8,0,0,[⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0x6cb,0x3b150,0x1246a⟩]⟩]]

lemma sector5 : Proof 55 68 5 16 0x12494 :=
  proof data5 (by decide +kernel)

def data6 : List (List Dock) :=
  [[⟨59,0x4514,0x186a0,0,0,[⟨0xda7c,0xe3a94,0x4515⟩,⟨0xda7c,0xe3a94,0x4515⟩,⟨0xfd50,0xc795c,0x4517⟩,⟨0x11a50,0xb5464,0x451e⟩,⟨0x12a4b,0xacbac,0x4520⟩,⟨0x133c3,0xa8750,0x4519⟩,⟨0x13983,0xa567c,0x4521⟩]⟩],
   [⟨59,0x6199,0x18002,0,0,[⟨0,0x186a0,0x124fa⟩,⟨0x69ee,0x12c4b0,0x6084⟩,⟨0x7b1b,0x105d74,0x6093⟩,⟨0xb8a8,0xb67ec,0x60dc⟩,⟨0xdc2b,0x9d788,0x60fd⟩,⟨0xf2a9,0x90a74,0x6114⟩,⟨0x101b6,0x89f08,0x6122⟩,⟨0x10c1c,0x85aac,0x612c⟩]⟩],
   [⟨59,0xb07e,0x17963,0,0,[⟨0,0x376b8,0x124fa⟩,⟨0,0x376b8,0x124fa⟩,⟨0x4235,0xfc134,0xabf6⟩,⟨0x5700,0xd5034,0xac14⟩,⟨0x8e0b,0xaf2bc,0xac6a⟩,⟨0xb18e,0xa42f4,0xac8a⟩,⟨0xc9e8,0x95894,0xacbd⟩,⟨0xdb48,0x8d9a0,0xacdc⟩,⟨0xe801,0x881bc,0xacf5⟩]⟩],
   [⟨59,0xe0a0,0x172c4,0,0,[⟨0,0x543a8,0x124ff⟩,⟨0,0x543a8,0x124ff⟩,⟨0,0x543a8,0x124ff⟩,⟨0x2cb0,0xe09c0,0xd805⟩,⟨0x3feb,0xafc80,0xd819⟩,⟨0x7073,0x89f08,0xd8f1⟩,⟨0x921a,0x89f08,0xd8f1⟩,⟨0xaa74,0x89f08,0xd8f1⟩,⟨0xbc9a,0x89f08,0xd8f1⟩,⟨0xca6a,0x89f08,0xd8f1⟩]⟩],
   [⟨59,0xe7ae,0x16c25,0,0,[⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0x1e74,0x5c29c,0x11a4c⟩,⟨0x2f59,0xd0bd8,0xdbe9⟩,⟨0x5a4c,0x8cfdc,0xdcda⟩,⟨0x79a0,0x89f08,0xdcf1⟩,⟨0x9133,0x89f08,0xdcf1⟩,⟨0xa35a,0x89f08,0xdcf1⟩,⟨0xb18e,0x89f08,0xdcf1⟩]⟩],
   [⟨59,0x102c4,0x16586,0,0,[⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0x13dc,0x65518,0x11d86⟩,⟨0x227f,0x68fb0,0x116be⟩,⟨0x48cc,0x8339c,0xf374⟩,⟨0x65cc,0x82014,0xf384⟩,⟨0x7c4a,0x82014,0xf384⟩,⟨0x8e0b,0x82014,0xf384⟩,⟨0x9c40,0x82014,0xf384⟩]⟩],
   [⟨59,0xc606,0x15ee7,0,0,[⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0xb59,0x42a68,0x12309⟩,⟨0x17f8,0x45178,0x1202b⟩,⟨0x3a65,0xadf34,0xdac2⟩,⟨0x553a,0xa73c8,0xc7cd⟩,⟨0x6a88,0x9fe98,0xc233⟩,⟨0x7bb2,0x9a6b4,0xc0cb⟩,⟨0x89ac,0xa1220,0xbbae⟩]⟩],
   [⟨59,0xc53c,0x15848,0,0,[⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0x423,0x3f994,0x1245f⟩,⟨0xefe,0x41104,0x1228e⟩,⟨0x2e2a,0x48440,0x11a1f⟩,⟨0x4705,0xb98c0,0xc7de⟩,⟨0x5b25,0xb19cc,0xbed5⟩,⟨0x6ba0,0xaae60,0xbbba⟩,⟨0x793e,0xa6040,0xbacd⟩]⟩],
   [⟨59,0xbfc0,0x151a9,18,6,[⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0x71a,0x3b150,0x1242a⟩,⟨0x2382,0x3e418,0x11fc4⟩,⟨0x3a98,0xb5e28,0xd53d⟩,⟨0x4d94,0xb0644,0xc683⟩,⟨0x5d58,0xaae60,0xbffa⟩,⟨0x6a88,0xa6040,0xbd24⟩]⟩],
   [⟨59,0xab15,0x14b0a,24,7,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x1a0a,0x2ff94,0x12396⟩,⟨0x2f87,0xca06c,0xd777⟩,⟨0x4171,0xc524c,0xc2b0⟩,⟨0x507e,0xbf0a4,0xb8c8⟩,⟨0x5d37,0xb8efc,0xb3f5⟩]⟩],
   [⟨59,0xbd48,0x1446b,31,8,[⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0x117b,0x38270,0x1236e⟩,⟨0x258a,0x3a1b0,0x120d4⟩,⟨0x3673,0xc0df0,0xd44b⟩,⟨0x44cd,0xbd358,0xc682⟩,⟨0x510c,0xb8538,0xbf7a⟩]⟩],
   [⟨59,0xad96,0x13dcc,39,9,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x9a3,0x2f7c4,0x12492⟩,⟨0x1c68,0x3037c,0x12392⟩,⟨0x2c63,0xd6d80,0xd70b⟩,⟨0x3a12,0xd3cac,0xc46a⟩,⟨0x45d6,0xce4c8,0xba9f⟩]⟩],
   [⟨59,0xbc90,0x1372e,48,10,[⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨606,0x35584,0x124d3⟩,⟨0x13f9,0x3613c,0x1238e⟩,⟨0x2317,0x370dc,0x12221⟩,⟨0x3023,0xdbba0,0xd073⟩,⟨0x3b6f,0xd7744,0xc36e⟩]⟩],
   [⟨59,0xb0ab,0x1308f,58,11,[⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0xc1d,0x2fbac,0x12488⟩,⟨0x1a6f,0x3037c,0x123e1⟩,⟨0x26e0,0xf4c04,0xd51f⟩,⟨0x31b7,0xf24f4,0xc317⟩]⟩],
   [⟨59,0x9430,0x129f0,69,11,[⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0x4bc,0x2579c,0x124fa⟩,⟨0x1250,0x26548,0x124bc⟩,⟨0x1e2f,0x13e9a8,0xcdf3⟩,⟨0x2895,0x137478,0xb770⟩]⟩],
   [⟨59,0xb83f,0x12351,81,12,[⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0xaa7,0x31aec,0x12494⟩,⟨0x15fb,0x31ed4,0x1241b⟩,⟨0x1ff5,0x12d838,0xd162⟩]⟩],
   [⟨59,0xa60d,0x11cb2,93,13,[⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨865,0x2ab98,0x124ef⟩,⟨0xe34,0x2ab98,0x124cc⟩,⟨0x17c6,0x195460,0xcc6c⟩]⟩],
   [⟨59,0x8164,0x11613,106,14,[⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0x6cb,0x20f58,0x124ef⟩,⟨0xffa,0x256250,0xc868⟩]⟩],
   [⟨59,0xc701,0x10f74,121,15,[⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0x885,0x38a40,0x12460⟩]⟩],
   [⟨59,0xc36a,0x108d5,136,16,[⟨0,0x33c20,0x124fa⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨349,0x33c20,0x124ef⟩]⟩],
   [⟨59,0xbf38,0x10236,152,17,[⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩]⟩]]

lemma sector6 : Proof 55 59 6 33 0x12494 :=
  proof data6 (by decide +kernel)

def data7 : List (List Dock) :=
  [[⟨68,0x46ba,0x186a0,0,0,[⟨0x841f,0x15f900,0x46bb⟩,⟨0xc00e,0xf9060,0x46bb⟩,⟨0xfde8,0xc2178,0x46c1⟩,⟨0x11b34,0xb1008,0x46bb⟩,⟨0x12b7a,0xa8750,0x46bb⟩,⟨0x1353e,0xa3930,0x46c2⟩,⟨0x13b4a,0xa1220,0x46bc⟩]⟩],
   [⟨68,0x7133,0x180e2,0,0,[⟨0,0x1cafc,0x124fa⟩,⟨0x3f30,0x1cafc0,0x6ff8⟩,⟨0x7bb2,0xf869c,0x701c⟩,⟨0xb98c,0xaf2bc,0x7059⟩,⟨0xdd5a,0x975e0,0x707a⟩,⟨0xf424,0x8bc54,0x708d⟩,⟨0x1037c,0x850e8,0x709b⟩,⟨0x10e2e,0x81650,0x70a2⟩]⟩],
   [⟨68,0xac64,0x17b23,0,0,[⟨0,0x3519c,0x124fa⟩,⟨0,0x3519c,0x124fa⟩,⟨0x264b,0x173180,0xadc6⟩,⟨0x57e4,0xd9e54,0xa8a5⟩,⟨0x8f3a,0xb3718,0xa8ee⟩,⟨0xb309,0xa42f4,0xa913⟩,⟨0xcbae,0x95894,0xa93f⟩,⟨0xdd5a,0x8cfdc,0xa95d⟩,⟨0xea60,0x877f8,0xa972⟩]⟩],
   [⟨68,0x9262,0x17565,0,0,[⟨0,0x27ac4,0x124fa⟩,⟨0,0x27ac4,0x124fa⟩,⟨0,0x27ac4,0x124fa⟩,⟨0x186a,0x4630c,0x11c93⟩,⟨0x411a,0x14c080,0x8ffb⟩,⟨0x71ee,0xf6950,0x8db4⟩,⟨0x93e1,0xc8ce4,0x8e1b⟩,⟨0xac86,0xb19cc,0x8e64⟩,⟨0xbef8,0xa3930,0x8e9a⟩,⟨0xcd14,0x9b078,0x8ebf⟩]⟩],
   [⟨68,0x10def,0x16fa6,0,0,[⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0xeef,0x134d68,0x10011⟩,⟨0x30d4,0x88b80,0x1025f⟩,⟨0x5c13,0x7b4a8,0x102d5⟩,⟨0x7bb2,0x7aae4,0x102db⟩,⟨0x9391,0x7aae4,0x102db⟩,⟨0xa604,0x7aae4,0x102db⟩,⟨0xb484,0x7aae4,0x102db⟩]⟩],
   [⟨68,0xf25c,0x169e8,0,0,[⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0x7a8,0x5c29c,0x12280⟩,⟨0x2445,0xec34c,0xe3bf⟩,⟨0x4ade,0x90a74,0xe5b5⟩,⟨0x682a,0x86470,0xe619⟩,⟨0x7ef4,0x86470,0xe619⟩,⟨0x9101,0x86470,0xe619⟩,⟨0x9f81,0x86470,0xe619⟩]⟩],
   [⟨68,0x113cf,0x16429,0,0,[⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨0,0x67c28,0x124fa⟩,⟨420,0x67c28,0x12464⟩,⟨0x1a0a,0x6ddd0,0x11a11⟩,⟨0x3cc3,0x7dbb8,0x102ae⟩,⟨0x57e4,0x7dbb8,0x102ae⟩,⟨0x6d7e,0x7dbb8,0x102ae⟩,⟨0x7ef4,0x7dbb8,0x102ae⟩,⟨0x8d39,0x7dbb8,0x102ae⟩]⟩],
   [⟨68,0xe8bc,0x15e6a,0,0,[⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0x115c,0x59b8c,0x11fa8⟩,⟨0x30d4,0x610bc,0x1118b⟩,⟨0x49fb,0x9450c,0xe1b8⟩,⟨0x5e66,0x90a74,0xd8e0⟩,⟨0x6f2d,0x8f6ec,0xd883⟩,⟨0x7d17,0x8f6ec,0xd883⟩]⟩],
   [⟨68,0xc482,0x158ac,0,0,[⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0x9c4,0x3fd7c,0x12381⟩,⟨0x2678,0x45178,0x11d1c⟩,⟨0x3dd9,0xcbdb8,0xc757⟩,⟨0x5121,0xc2b3c,0xbbdf⟩,⟨0x6130,0xbb60c,0xb726⟩,⟨0x6ead,0xb5464,0xb589⟩]⟩],
   [⟨68,0xbcaa,0x152ed,0,0,[⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨0,0x38e28,0x124fa⟩,⟨757,0x39210,0x124ac⟩,⟨0x1d4c,0x3b72c,0x1214a⟩,⟨0x3314,0xcc77c,0xd31e⟩,⟨0x454a,0xc65d4,0xc17b⟩,⟨0x54a2,0xbf0a4,0xb9cd⟩,⟨0x61a8,0xb98c0,0xb5de⟩]⟩],
   [⟨68,0xa459,0x14d2f,0,0,[⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0,0x2c8e4,0x124fa⟩,⟨0x1508,0x2d2a8,0x12419⟩,⟨0x2963,0xe7ef0,0xd418⟩,⟨0x3a98,0xe1d48,0xbc44⟩,⟨0x493e,0xd9490,0xb130⟩,⟨0x55c8,0xd1f60,0xab53⟩]⟩],
   [⟨68,0xb675,0x14770,0,0,[⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0,0x341fc,0x124fa⟩,⟨0xd7c,0x34bc0,0x123fe⟩,⟨0x208d,0x35f48,0x12232⟩,⟨0x30d4,0xea600,0xc85e⟩,⟨0x3ece,0xe30d0,0xb9e2⟩,⟨0x4ade,0xdb1dc,0xb293⟩]⟩],
   [⟨68,0xacd8,0x141b1,0,0,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x682,0x2f5d0,0x124b8⟩,⟨0x186a,0x30188,0x123c1⟩,⟨0x27d4,0xf116c,0xd445⟩,⟨0x352b,0xecd10,0xbfe2⟩,⟨0x40c2,0xe61a4,0xb519⟩]⟩],
   [⟨68,0x8748,0x13bf3,0,0,[⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0,0x220ec,0x124fa⟩,⟨0x10d9,0x224d4,0x124e4⟩,⟨0x1f77,0x12ff48,0xcdef⟩,⟨0x2c33,0x128a18,0xb3cc⟩,⟨0x3756,0x11d08c,0xa65b⟩]⟩],
   [⟨68,0xa158,0x13634,0,0,[⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0,0x2a1d4,0x124fa⟩,⟨0x9c4,0x2a3c8,0x124c9⟩,⟨0x17a4,0x2a9a4,0x1246d⟩,⟨0x23ce,0x152228,0xbae9⟩,⟨0x2e80,0x145ed8,0xaa14⟩]⟩],
   [⟨68,0x996c,0x13076,0,0,[⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨0,0x274e8,0x124fa⟩,⟨789,0x274e8,0x124f2⟩,⟨0x1046,0x274e8,0x124d2⟩,⟨0x1be6,0x157048,0xcdef⟩,⟨0x262c,0x14fb18,0xb5ab⟩]⟩],
   [⟨68,0x6127,0x12ab7,0,0,[⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0,0x184ac,0x124fa⟩,⟨0x94c,0x186a0,0x124f6⟩,⟨0x146b,0x1e70f8,0xc44d⟩,⟨0x1e49,0x1d3878,0xa4bf⟩]⟩],
   [⟨68,0xa027,0x124f8,0,0,[⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨0,0x29040,0x124fa⟩,⟨681,0x29040,0x124f6⟩,⟨0xd4d,0x29428,0x124cf⟩,⟨0x16c9,0x2093d8,0xb751⟩]⟩],
   [⟨68,0x8739,0x11f3a,0,0,[⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0,0x21d04,0x124fa⟩,⟨0x682,0x220ec,0x124f5⟩,⟨0xfa0,0x28d138,0xc21e⟩]⟩],
   [⟨68,0xcad9,0x1197b,0,0,[⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0,0x38464,0x124fa⟩,⟨0x8c3,0x39fbc,0x12452⟩]⟩],
   [⟨68,0xc774,0x113bd,0,0,[⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨0,0x36330,0x124fa⟩,⟨555,0x37aa0,0x124d9⟩]⟩]]

lemma sector7 : Proof 60 68 6 23 0x12494 :=
  proof data7 (by decide +kernel)

end Dew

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

namespace Yard
open Local617 Torch
variable {q Z : ℕ} {N : SimpleGraph V}
def target (r Z : ℕ) := if Z ≤ 3 then 9 else if Z=4 then 12 else
  if Z=5 then 16 else if r ≤ 60 then 33 else 23
def lower (r Z : ℕ) := if Z ≤ 3 then 4 else target r Z

def allOK (r Z : ℕ) :=
  (decide (Z=1) || Bloom.test r Z (lower r Z)) && price r Z 74900 350000 0

lemma confirmed : (List.range 14).all (fun i => (List.range 6).all
    fun k => allOK (56+i) (1+k)) := by decide +kernel

lemma checked (hr : 56 ≤ r) (ur : r < 70) (nz : 1 ≤ Z) (uz : Z ≤ 6) :
    (Z=1 ∨ Bloom.test r Z (lower r Z)) ∧ price r Z 74900 350000 0 := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp confirmed (r-56) (by simp; omega))
    (Z-1) (by simp; omega)
  simpa only [Nat.add_sub_of_le hr,Nat.add_sub_of_le nz,allOK,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq] using c

lemma estimate (hr : 56 ≤ q+1) (ur : q+1 < 70) (nz : 1 ≤ Z) (uz : Z ≤ 6) :
    Dew.Proof q q Z (target (q+1) Z) 74900 := by
  intro V X F E p b d hb ub v t
  interval_cases Z
  · exact Dew.sector1 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector2 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector3 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector4 V X F E p b d (by omega) (by omega) v t
  · exact Dew.sector5 V X F E p b d (by omega) (by omega) v t
  change Wall.Board X F E p b 6 d (if q+1 ≤ 60 then 33 else 23) at v
  split_ifs at v
  · exact Dew.sector6 V X F E p b d (by omega) (by omega) v t
  exact Dew.sector7 V X F E p b d (by omega) (by omega) v t

lemma split [Fintype V] (M : Core N r X a) (hr : 56 ≤ r) (ur : r < 70)
    (sub : Y ⊆ X) (nz : 1 ≤ Z) (up : Z ≤ 6) (ny : Y.card = r+Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X, r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (ok : Z=1 ∨ Bloom.test r Z (lower r Z)) :
    (∃ D : Arcs V ((V × V) ⊕ (V × V)),
      Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) 0.749) ∨
    Few N Y r (target r Z) := by
  by_cases hh : Few N Y r (target r Z)
  · exact Or.inr hh
  unfold Few at hh
  push Not at hh
  obtain ⟨S,ss,ns,sm⟩ := hh
  have pe := Pool.two_pins (fromGraph N) S
  rw [Pool.missing_count] at pe
  have le := M.three17 (by omega) S (ss.trans sub) ns
  have w : Z ≤ 3 ∧ (Pool.pins (fromGraph N) S).card ≤ 9 ∧
      ((Pool.pins (fromGraph N) S).card = 3 → Z ≤ 1) := by
    rcases ok with rfl|ok
    · change mass Nᶜ S < 2*9 at sm
      omega
    have v := Bloom.tested M nz za pa mi ok S (ss.trans sub) ns
    unfold lower at v
    split_ifs at v
    · unfold target at sm
      split_ifs at sm
      omega
    omega
  left
  apply Torch.from_pins (by norm_num) M sub ss ns ny nz (by omega) pd rate
  exact Torch.enough (by rw [le_sub_iff_add_le]; exact_mod_cast hr) (by omega)
    w.2.1 nz w.1 w.2.2

theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 56 ≤ r) (ur : r < 70) : False := by
  have lo := M.lo
  have rp : (56:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.01428 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤70 by exact_mod_cast ur.le])
  have ud : 46*δ ≤ 1 := by unfold δ; field_simp; linarith
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨h,size,L,en⟩ := initial M rate
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  rw [← fromGraph_row K hx] at s
  let z : ℝ := Z*δ
  have uz : Z ≤ 6 := by nlinarith
  obtain ⟨ok,pay⟩ := checked hr ur loz uz
  have n : (∑ _i ∈ row (fromGraph K) X x, δ) = 1+z := by
    rw [sum_const,nsmul_eq_mul,s,Nat.cast_add,add_mul,rate]
  have min : ∀ i ∈ X, 1+z ≤ load (fromGraph K) X (fun _ => δ) i := by
    intro i hi
    rw [← row_sum,fromGraph_row K hi,sum_const,nsmul_eq_mul,block_card]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mi i hi)) pd.le
    rw [Nat.cast_add,add_mul,rate] at l
    exact l
  have finish {W : Type} [Fintype W] {D : Arcs V W}
      (cr : Credit D (fromGraph K) (row (fromGraph K) X x) (fun _ => δ) δ z 0.749) : False := by
    obtain ⟨v,e,b⟩ := cr
    have m : 0 ≤ D.margin (row (fromGraph K) X x) (fun _ => δ)
        (Arcs.surplus (fromGraph K) X (fun _ => δ) z) :=
      v.margin_nn fun i hi => sub_nonneg.mpr (min i (row_sub _ _ _ hi))
    have g : Wall.unit 74900 = 0.749 := by norm_num [Wall.unit]
    refine launch h ((Initial.density M.pal (by omega) rate).box X) (Sharp.Gap.one _)
      (by omega) ⟨ld,ud⟩ rate en L size hx n rfl pay v (by rw [g]; exact e) ?_
    rw [show Wall.unit 350000=3.5 by norm_num [Wall.unit],
      show Wall.unit 0 = 0 by norm_num [Wall.unit]]
    linarith only [b,m]
  rcases split M hr ur (row_sub _ _ _) loz uz s za pa mi pd rate ok with ⟨D,v⟩|f
  · exact finish v
  cases r with
  | zero => omega
  | succ q =>
    obtain ⟨D,C,v,k⟩ := Dew.seek M (row_sub _ _ _) (by omega) (by simpa using rate)
      pd (by linarith) loz s f pa za mi le_rfl le_rfl (estimate hr ur loz uz)
    apply finish (Torch.pattern v _)
    rw [k]
    unfold z Wall.unit
    norm_num
    ring

theorem fiftySix (r : ℕ) (hr : 56 ≤ r) (ur : r < 70) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Yard

end
end Packet617

end Bounty
