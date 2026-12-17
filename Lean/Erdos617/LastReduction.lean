import Erdos617.LastTables

/-! How the inequalities imply the result for 17 through 23. -/

namespace Bounty

/- Application of the certificates and the conditional result for this range -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Kite

open Delta17
open Bay (overall)
open Swell (mark slope)
open Cascade (cv cv_n cv_u cv_m cv_pos)
variable {δ z k c e T γ N Q n H L U s b m M Y w v D j p o t x y i v₁ v₂ t₁ f A B h d : ℝ}
variable {σ τ Λ K Z K₀ H₀ M₀ L₀ R R₀ : ℝ}

def Line (A B D h n f x y d : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ d ∧ 0 ≤ B-x*(2*A+x*h) ∧
    ((x=0 ∧ y=0) ∨ (0 ≤ h-n+d ∧ (d=0 ∨
      0 ≤ B*(h+d)+D*f*d-(x*(h+d)+y*d)*(2*A+(x*(h+d)+y*d)))))

lemma Line.valid (g : Line A B D h n f x y d)
    (na : 0 ≤ A) (nb : 0 ≤ B) (nd : 0 ≤ D) (nh : 0 ≤ h) (nf : 0 ≤ f) :
    Canal.Accept A B D h n f x y := by
  obtain ⟨nx,ny,nr,q,r⟩ := g
  have qa := sub_nonneg.mp q
  refine ⟨nx,ny,qa,?_⟩
  rcases r with a|⟨u,rfl|r⟩
  · exact .inr (.inl a)
  · left;linarith only [u]
  rcases le_total n h with l|l
  · exact .inl l
  right;right
  have e : Canal.Accept A B D h (h+d) f x y := by
    refine ⟨nx,ny,qa,.inr (.inr ?_)⟩
    rw [add_sub_cancel_left,add_assoc (2*A)]
    exact sub_nonneg.mp r
  have tn : n ≤ h+d := by linarith only [u]
  have a := Canal.square_line na nb nd nh nf e tn
  have hn := sub_nonneg.mpr l
  have nn := nh.trans l
  rw [max_eq_right (by positivity : 0 ≤ A+x*n+y*(n-h)),max_eq_right nn,max_eq_right hn] at a
  linarith only [a]

def adjusted (σ Z z τ s b M₀ Y w : ℝ) :=
  M₀+(1+2*Y)*Z+s*τ*τ+σ*overall s b*w*w*z

def basis (σ τ Λ K₀ δ z k T n H₀ L₀ s b m M₀ Y w v j : ℝ) :=
  let c := 1+z-k
  L₀+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L₀-0.24999*k)-
   overall s b*(v*z*c+w*w*z*(z*n+σ*H₀))-m*(3.5*δ)*T-M₀*H₀+
     s*τ*(2*(z+δ-Λ)*c-τ*K₀)

def mainTerm (σ τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v j p o t x y i v₁ v₂ t₁ f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den U a t k f
  W*(basis σ τ Λ K₀ δ z k T n H₀ L₀ s b m M₀ Y w v j+
    test τ Λ δ z k e s b w v₁ v₂ x y i f+mark τ Λ δ z k T γ s b m a x y*E)-
    (k*total p o U a t k f+share p a k * γ * E)+k*(al p o U a t k f+W*Y)*N*(t₁*(f-z))

structure Trial (σ Z τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v D j p o t x y i v₁ v₂ t₁ d f : ℝ) :
    Prop where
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
  line : Line (w*z) (v*z) D (z-e) (1-k+e-f) f v₁ v₂ d
  first : 0 ≤ mainTerm σ τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v j p o t x y i v₁ v₂ t₁ f 0
  last : 0 ≤ mainTerm σ τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v j p o t x y i v₁ v₂ t₁ f T
  two : 0 ≤ secondary τ Λ δ z k T γ U s b m Y j p o t x y f
  three : 0 ≤ third τ k N U s b (adjusted σ Z z τ s b M₀ Y w) Y v₁ v₂ j p o t x y i f
  four : 0 ≤ fourth τ k N U s b (adjusted σ Z z τ s b M₀ Y w) Y D j p t i f

structure Catalog (σ Z τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v D : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M₀
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  nD : 0 ≤ D
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i v₁ v₂ t₁ d,
    Trial σ Z τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v D j p o t x y i v₁ v₂ t₁ d f


variable {a E r : ℝ}

structure Lift (σ Z K₀ K z n a H₀ H L₀ L r : ℝ) : Prop where
  nz : 0 ≤ z
  nσ : 0 ≤ σ
  nZ : 0 ≤ Z
  nr : 0 ≤ r
  small : H ≤ r
  large : r ≤ H₀
  cap : z*(a-n) ≤ σ*(H₀-H)
  loss : L=L₀+Z*r
  pal : K=K₀-r

lemma Lift.bound (g : Lift σ Z K₀ K z n a H₀ H L₀ L r)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M₀)
    (nY : 0 ≤ Y) (nj : 0 ≤ j) :
    basis σ τ Λ K₀ δ z k T n H₀ L₀ s b m M₀ Y w v j ≤
      quote τ Λ K δ z k T a H L s b m (adjusted σ Z z τ s b M₀ Y w) Y w v j := by
  have n := g.nZ
  have p := g.nz
  have f : 0 ≤ overall s b := by unfold overall; positivity
  have p1 := mul_nonneg (mul_nonneg nj n) g.nr
  have p2 := mul_nonneg (show 0 ≤ (1+2*Y)*Z+s*τ^2 by positivity) (sub_nonneg.mpr g.small)
  have p3 := mul_nonneg nM (sub_nonneg.mpr (g.small.trans g.large))
  have p4 := mul_le_mul_of_nonneg_left g.cap (mul_nonneg (mul_nonneg f (sq_nonneg w)) p)
  rw [g.loss,g.pal]
  unfold basis quote adjusted
  linarith only [p1,p2,p3,p4]

variable (book : Catalog σ Z τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v D)
variable (g : Lift σ Z K₀ K z n a H₀ H L₀ L r)
include book g

lemma stronger (nj : 0 ≤ j) (pt : 0 < t) (nf : 0 ≤ f) (uf : f*U ≤ 1) (nk : 0 ≤ k)
    (ok : 0 ≤ mainTerm σ τ Λ K₀ δ z k e T γ N n H₀ L₀ U s b m M₀ Y w v j p o t x y i v₁ v₂ t₁ f E) :
    0 ≤ primary τ Λ K δ z k e T γ N a H L U s b m
      (adjusted σ Z z τ s b M₀ Y w) Y w v j p o t x y i v₁ v₂ t₁ f E := by
  have nw : 0 ≤ den U (1+2*Y+j) t k f := by
    have := book.nY
    exact add_nonneg (mul_nonneg (by positivity) nf)
      (mul_nonneg (mul_nonneg pt.le nk) (sub_nonneg.mpr uf))
  have z₀ := mul_le_mul_of_nonneg_left
    (g.bound (τ:=τ) (Λ:=Λ) (δ:=δ) (k:=k) (T:=T) (m:=m) (w:=w) (v:=v)
      book.ns book.nb book.nM book.nY nj) nw
  unfold mainTerm at ok
  unfold primary
  linarith only [ok,z₀]

lemma translate (ez : e ≤ z) (nk : 0 ≤ k) (le : 1+z-k ≤ 1)
    (pu : 0 < U) (uc : (1+z-k)*U ≤ 1) :
    Table τ Λ K δ z k e T γ N N a H L U s b m
      (adjusted σ Z z τ s b M₀ Y w) Y w v D := by
  have nm : 0 ≤ adjusted σ Z z τ s b M₀ Y w := by
    have ns := book.ns
    have nb := book.nb
    have nM := book.nM
    have nY := book.nY
    have n := g.nZ
    have p := g.nz
    have l := g.nσ
    have q : 0 ≤ overall s b := by unfold overall;positivity
    unfold adjusted
    linarith only [nM,show 0 ≤ (1+2*Y)*Z by positivity,
      mul_nonneg ns (sq_nonneg τ),show 0 ≤ σ*overall s b*w^2*z by positivity]
  refine ⟨book.ns,book.nb,book.nm,nm,book.nY,book.nw,book.nv,book.nD,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,v₁,v₂,t₁,d,q⟩ := book.get f nf (uf.trans le)
  have a := (mul_le_mul_of_nonneg_right uf pu.le).trans uc
  exact ⟨j,p,o,t,x,y,i,v₁,v₂,t₁,
    q.nj,q.np,q.pt,q.nt,q.ut,q.no,q.uo,q.nx,q.ux,q.ny,q.uy,q.ni,q.lt₁,q.ut₁,
    q.line.valid (mul_nonneg book.nw g.nz) (mul_nonneg book.nv g.nz) book.nD (sub_nonneg.mpr ez) nf,
    stronger book g q.nj q.nt nf a nk q.first,stronger book g q.nj q.nt nf a nk q.last,
    q.two,q.three,q.four⟩

end Kite

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Kite
open Delta17
open Bay (overall)
open Swell (mark slope)
open Cascade (cv cv_n cv_u cv_m cv_pos)
open Bits (Block Tree Inside)

def Rule.bottom (c : Rule) (δ z T : ℝ) := z*((c.cnt:ℝ)+δ*(cv c.α*z+2*T))
def Rule.roof (c : Rule) (δ T : ℝ) :=
  δ*(((c.cnt:ℝ)+0.117+T)^2-((c.cnt:ℝ)+0.117))
def Rule.guess (c : Rule) (δ T : ℝ) := δ*((c.cnt:ℝ)+0.117+T)
def Rule.capCost (c : Rule) (δ T : ℝ) :=
  c.guess δ T*((c.cnt:ℝ)+0.117+T)-δ*((c.cnt:ℝ)+0.117)
def Rule.rate (c : Rule) (δ z T : ℝ) := δ*(2+1.04*δ+T+cv c.gz*z)
def Rule.due (c : Rule) (δ z : ℝ) := δ*(cv c.n0+cv c.n1*z)
def Rule.width (c : Rule) (δ z T : ℝ) := δ*z*(cv c.rootP+cv c.w0*z+cv c.t0*T)
def Rule.grad (c : Rule) (δ z T : ℝ) := δ*(cv c.k0+cv c.k1*z+cv c.k2*T)
def Rule.init (c : Rule) (δ z T : ℝ) :=
  δ*z*(cv c.l0+(cv c.l1-2)*z+(cv c.l2-1)*T+cv c.l3*δ)+
    c.grad δ z T*(c.bottom δ z T-(c.cnt:ℝ)*z)
def Bid.limit (p : Bid) (c : Rule) (δ T : ℝ) :=
  (p.torootP:ℝ)*δ*(((c.cnt:ℝ)+0.117+T)^2-((c.cnt:ℝ)+0.117))+
    (p.top1:ℝ)*(1.026-1.53*T)+(p.top2:ℝ)*(1.026-2.53*δ)

def Bid.win (p : Bid) (c : Rule) (δ a z T f : ℝ) :=
  ∃ j q o t x y i v₁ v₂ t₁ d, Trial c.flex (c.grad δ z T) (cv p.lam)
    (c.guess δ T) (c.capCost δ T-c.bottom δ z T) δ z (z*a) (c.width δ z T) T
    (c.rate δ z T) (c.due δ z) c.cnt (p.limit c δ T-c.bottom δ z T)
    (c.init δ z T) (1+δ*cv p.U0) (cv p.s0) (cv p.b0) (cv p.m0) (cv p.M0)
    (cv p.Y0) (cv p.wv) (cv p.vv) (cv p.D0) j q o t x y i v₁ v₂ t₁ d f

lemma half (t : ℝ) : t/2=t*0.5 := by ring

lemma Bid.sound (p : Bid) (c : Rule) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (r : p.accept c B i = true) :
    p.win c (y 3) (y 1) (y 4) (y 0) (y 2) := by
  let m := unpack i
  simp only [accept,acceptOn,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,ht,ut,uo,ux,uy,uw⟩,a0⟩,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := r
  refine ⟨cv m.jv,cv m.pv,cv m.ov,cv m.tv,cv m.xv,cv m.yv,cv m.iv,cv m.w1,cv m.w2,
    cv m.t1,cv m.dist,cv_n _,cv_n _,cv_m hp,cv_pos ht,cv_u ut,cv_n _,cv_u uo,
    cv_n _,cv_u ux,cv_n _,cv_u uy,cv_n _,cv_n _,cv_u uw,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨cv_n _,cv_n _,cv_n _,pluck5_ok p.vv m.w1 p.wv c.rootP c.w0 c.t0 y B h a5,?_⟩
    rcases a6 with ⟨l,r⟩|⟨k,l|l⟩
    · left; simp [m,cv,l,r]
    · exact .inr ⟨pluck6_ok c.rootP c.w0 c.t0 m.dist y B h k,.inl (by simp [m,cv,l])⟩
    · exact .inr ⟨pluck6_ok c.rootP c.w0 c.t0 m.dist y B h k,.inr (pluck7_ok p.vv c.rootP c.w0 c.t0 m.dist p.D0 m.w1 m.w2 p.wv y B h l)⟩
  all_goals simp only [mainTerm,basis,secondary,third,fourth,den,test,mark,Swell.slope,al,total,
    share,hit,base,off,adjusted,overall,Bay.charge,Bid.limit,pow_two,mul_zero,add_zero,half]
  · exact pluck0_ok p.Y0 m.jv m.tv p.U0 c.l0 c.l1 c.l2 c.l3 c.k0 c.k1 c.k2 c.cnt c.α p.s0 p.b0 p.vv p.wv c.flex p.torootP p.top1 p.top2 p.m0 p.M0 p.lam m.xv m.yv m.w1 c.rootP c.w0 c.t0 m.w2 m.iv m.pv m.ov c.n0 c.n1 m.t1 y B h a0
  · exact pluck1_ok p.Y0 m.jv m.tv p.U0 c.l0 c.l1 c.l2 c.l3 c.k0 c.k1 c.k2 c.cnt c.α p.s0 p.b0 p.vv p.wv c.flex p.torootP p.top1 p.top2 p.m0 p.M0 p.lam m.xv m.yv m.w1 c.rootP c.w0 c.t0 m.w2 m.iv c.gz m.pv m.ov c.n0 c.n1 m.t1 y B h a1
  · exact pluck2_ok p.Y0 m.jv m.tv p.U0 p.m0 c.gz p.s0 m.xv p.b0 m.yv p.lam c.cnt m.pv m.ov y B h a2
  · exact pluck3_ok p.Y0 m.jv m.tv p.U0 p.M0 c.k0 c.k1 c.k2 p.s0 p.lam c.flex p.b0 p.wv m.xv c.n0 c.n1 m.yv m.w1 m.w2 m.iv m.pv m.ov y B h a3
  · exact pluck4_ok p.Y0 m.jv m.tv p.U0 p.M0 c.k0 c.k1 c.k2 p.s0 p.lam c.flex p.b0 p.wv p.D0 c.n0 c.n1 m.iv m.pv y B h a4


variable {δ a z T Q : ℝ} {c : Rule}

structure Bounds (c : Rule) (δ z T Q : ℝ) : Prop where
  floor : (c.cnt:ℝ)*z ≤ Q
  cap : c.cnt ≠ 5 → Q ≤ c.roof δ T
  top : Q+1.53*T ≤ 1.026
  start : Q+2.53*δ ≤ 1.026

def Choice (c : Rule) (δ a z T Q : ℝ) :=
  ∃ u τ R s b m M Y w v D, 0 ≤ u ∧ u ≤ 1 ∧ (1+z-z*a)*(1+δ*u) ≤ 1 ∧
   0 ≤ τ ∧ (c.cnt=5 → τ=0) ∧ Q ≤ R ∧
   Catalog c.flex (c.grad δ z T) τ (c.guess δ T) (c.capCost δ T-c.bottom δ z T)
     δ z (z*a) (c.width δ z T) T (c.rate δ z T) (c.due δ z) c.cnt
     (R-c.bottom δ z T) (c.init δ z T) (1+δ*u) s b m M Y w v D

lemma Bid.bound (p : Bid) (b : Bounds c δ z T Q)
    (u : p.cap ≤ 2) (k : c.cnt=5 → p.cap ≠ 0 ∧ p.lam=0) :
    Q ≤ p.limit c δ T := by
  have e : p.cap=0 ∨ p.cap=1 ∨ p.cap=2 := by omega
  rcases e with h|h|h
  · have l : c.cnt ≠ 5 := fun f => (k f).1 h
    simpa [limit,torootP,top1,top2,h,Rule.roof] using b.cap l
  · norm_num [limit,torootP,top1,top2,h]
    linarith only [b.top]
  norm_num [limit,torootP,top1,top2,h]
  linarith only [b.start]

lemma Covers.obtain {B : Block 4} (p : Covers c B) (b : Bounds c δ z T Q)
    (g : Inside 100000 B ![δ,a,z,T]) : Choice c δ a z T Q := by
  obtain ⟨B,e,h,hv⟩ := p _ g
  cases e with
  | void =>
    simp only [Entry.run,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
    rcases hv with (a'|a')|⟨x,a'⟩
    · have y := void1_ok c.cnt _ B h a'
      change 0 ≤ (c.cnt:ℝ)*z-1.026+1.53*T-0.0000001 at y
      linarith only [y,b.floor,b.top]
    · have y := void2_ok c.cnt _ B h a'
      change 0 ≤ (c.cnt:ℝ)*z-1.026+2.53*δ-0.0000001 at y
      linarith only [y,b.floor,b.start]
    have y := void3_ok c.cnt _ B h a'
    change 0 ≤ (c.cnt:ℝ)*z-δ*(((c.cnt:ℝ)+0.117+T)*((c.cnt:ℝ)+0.117+T)-((c.cnt:ℝ)+0.117))-0.0000001 at y
    have u := b.cap x
    unfold Rule.roof at u
    linarith only [y,b.floor,u]
  | cert q t =>
    simp only [Entry.run,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨ur,uu,k⟩,u⟩,v⟩ := hv
    have cap := sub_nonneg.mp (sway_ok q.U0 _ B h u)
    refine ⟨cv q.U0,cv q.lam,q.limit c δ T,cv q.s0,cv q.b0,cv q.m0,cv q.M0,
      cv q.Y0,cv q.wv,cv q.vv,cv q.D0,cv_n _,cv_u uu,cap,cv_n _,
      fun m => by simp [cv,(k m).2],q.bound b ur k,
      cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
    intro f nf uf
    obtain ⟨I,i,hI,good⟩ := t.point ((100000:ℝ)*f)
      (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) v
    have box : Inside 100000 ![B 3,B 1,I,B 0,B 2] ![T,a,f,δ,z] := by
      intro j
      fin_cases j
      · exact h 3
      · exact h 1
      · exact hI
      · exact h 0
      exact h 2
    exact q.sound c _ _ i box good

end Kite

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Kite
open Forest
open Cascade (cv)
open Silo (band grad high fixedFee coefficient weight)
variable {b : ℕ} {δ z T W Q H m a L : ℝ} {c : Rule}

def pick (b : ℕ) (z T : ℝ) : Rule :=
  if b=3 then rule3 else if b=4 then
    (if 0.1 ≤ z ∧ T ≤ 0.24 then rule44 else rule4) else rule5

def price (b : ℕ) (δ z T : ℝ) := (pick b z T).width δ z T


def rule144 : Rule :=
  ⟨4,0,508000,127000,181600,289000,685000,220000,300000,62800,262000,38500,590000,
    18200,268000,32000⟩

def Zone (b : ℕ) (δ z T : ℝ) := b=4 ∧ 0.05 ≤ δ ∧ 0.15 ≤ z ∧ T ≤ 0.24

def special (δ z T Q : ℝ) :=
  z*(0.628+0.62*z-0.615*T+5.9*δ)+(0.182+2.68*z+0.32*T)*(Q-4*z)

def ceiling (b : ℕ) (δ z T Q : ℝ) :=
  if Zone b δ z T then max (high b δ z T Q) (special δ z T Q) else high b δ z T Q

structure Code (c : Rule) (b : ℕ) (δ z T Q L : ℝ) : Prop where
  cnt : c.cnt = band b
  flex : c.flex = if 5 ≤ b then 1 else 0
  floor : c.bottom δ z T = Silo.floor b δ z T
  rate : c.rate δ z T = δ*Ivy.factor b δ z T
  due : c.due δ z = δ*weight b z
  gain : c.grad δ z T = δ*coefficient b z T
  eq : δ*L = c.init δ z T+c.grad δ z T*(Q-c.bottom δ z T)

variable (v : Board δ H m T z Q b)
include v

lemma code : Code (pick b z T) b δ z T Q (high b δ z T Q) := by
  have u := v.three
  by_cases i : b ≤ 4
  · interval_cases b
    · constructor <;> norm_num [pick,rule3,band,Rule.bottom,Silo.floor,grad,Rule.rate,
        Ivy.factor,Rule.due,weight,Rule.grad,coefficient,high,fixedFee,Rule.init,cv]
      ring
    by_cases j : 0.1 ≤ z ∧ T ≤ 0.24 <;>
      simp only [pick,ite_eq_right (show (4:ℕ) ≠ 3 by decide),j,↓reduceIte] <;>
      constructor <;> norm_num [rule44,rule4,band,Rule.bottom,Silo.floor,grad,Rule.rate,
        Ivy.factor,Rule.due,weight,Rule.grad,coefficient,high,fixedFee,Rule.init,cv] <;> ring
  have h : 5 ≤ b := by omega
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  constructor <;> norm_num [pick,rule5,h,h3,h4,band,min_eq_right h,Rule.bottom,Silo.floor,
    grad,Rule.rate,Ivy.factor,Rule.due,weight,Rule.grad,coefficient,high,fixedFee,Rule.init,cv]
  ring


omit v in
lemma specialCode (h : Zone b δ z T) :
    Code rule144 b δ z T Q (special δ z T Q) ∧ rule144.width δ z T = price b δ z T := by
  obtain ⟨rfl,_,l,u⟩ := h
  have l₁ : 0.1 ≤ z := by linarith only [l]
  constructor
  · constructor <;> norm_num [rule144,band,Rule.bottom,Silo.floor,grad,Rule.rate,
      Ivy.factor,Rule.due,weight,Rule.grad,coefficient,special,Rule.init,cv]
    ring
  simp [price,pick,l₁,u,rule44,rule144,Rule.width]

lemma bounds : Bounds (pick b z T) δ z T Q := by
  refine ⟨by rw [(code v).cnt];exact Silo.value_bound v,?_,v.top,v.start⟩
  intro u
  unfold Rule.roof
  rw [(code v).cnt] at u ⊢
  have e : band b=b := by unfold band at *;omega
  rw [e]
  exact v.roof

lemma pp : 0 ≤ price b δ z T ∧ price b δ z T ≤ z := by
  have n : 0 ≤ δ*z := mul_nonneg v.pd.le v.pz.le
  have u : δ*z ≤ 0.05883*z := mul_le_mul_of_nonneg_right v.ud v.pz.le
  have aux (r : ℝ) (nr : 0 ≤ r) (ur : r ≤ 4) :
      0 ≤ δ*z*r ∧ δ*z*r ≤ z :=
    ⟨mul_nonneg n nr,by linarith only [u,v.pz,mul_le_mul_of_nonneg_left ur n]⟩
  unfold price Rule.width pick
  split_ifs <;> apply aux <;> norm_num [rule3,rule4,rule44,rule5,cv] <;>
    linarith only [v.uz,v.pz,v.ut,v.nt]


omit v in
lemma three (s : Board δ H m T z Q 3) :
    Crown.possible 3 δ z Q T (price 3 δ z T) := by
  have e : price 3 δ z T = δ*z*(1.08+0.66*z+1.815*T) := by
    norm_num [price,pick,rule3,Rule.width,cv]
  have t := s.base
  have r : 3*z*(1.08+0.66*z+0.865*T) ≤ Forest.unit 3 Q T*Q := by
    rw [mul_comm (3*z)]
    exact mul_le_mul
      (show 1.08+0.66*z+0.865*T ≤ Forest.unit 3 Q T by
        norm_num [Forest.unit,fare,quad,tilt];linarith only [t])
      t (by linarith only [s.pz]) (unit_nn _ s.nq s.nt)
  right
  rw [e]
  constructor
  · rw [Nat.cast_ofNat,show (3:ℝ)*(δ*z*(1.08+0.66*z+1.815*T)) = δ*(3*z*(1.08+0.66*z+1.815*T)) by ring]
    apply mul_le_mul_of_nonneg_left _ s.pd.le
    unfold Forest.phi
    linarith only [r,mul_le_mul_of_nonneg_right s.uz s.nt,mul_nonneg s.pd.le s.nt,s.nt,sq_nonneg T]
  intro a pa ua
  obtain rfl : a=1 := by omega
  have f : 2*z*(1.08+0.66*z+1.815*T) ≤ Forest.unit 3 Q T*Q := by
    linarith only [r,mul_le_mul_of_nonneg_left s.ut s.pz.le,s.pz,sq_nonneg z]
  have u : Forest.unit 1 (Crown.roof 1 δ T) T=0 := by norm_num [Forest.unit,fare,quad,tilt]
  unfold Forest.phi
  rw [u,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left f s.pd.le]

omit v in
lemma four (s : Board δ H m T z Q 4) (l : 0.1 ≤ z) (u : T ≤ 0.24) :
    Crown.possible 4 δ z Q T (price 4 δ z T) := by
  have e : price 4 δ z T = δ*z*(1.27+1.816*z+2.89*T) := by
    simp [price,pick,l,u]
    norm_num [Rule.width,rule44,cv]
  have t := s.az
  norm_num at t
  have r : 4*z*(1.27+1.816*z+0.89*T) ≤ Forest.unit 4 Q T*Q := by
    rw [mul_comm (4*z)]
    exact mul_le_mul
      (show 1.27+1.816*z+0.89*T ≤ Forest.unit 4 Q T by
        norm_num [Forest.unit,fare,quad,tilt];linarith only [t])
      t (by linarith only [s.pz]) (unit_nn _ s.nq s.nt)
  right
  rw [e]
  constructor
  · rw [Nat.cast_ofNat,show (4:ℝ)*(δ*z*(1.27+1.816*z+2.89*T)) = δ*(4*z*(1.27+1.816*z+2.89*T)) by ring]
    apply mul_le_mul_of_nonneg_left _ s.pd.le
    unfold Forest.phi
    linarith only [r,mul_le_mul_of_nonneg_right s.uz s.nt,mul_nonneg s.pd.le s.nt,s.nt,sq_nonneg T]
  intro a pa ua
  have : a ≤ 2 := by omega
  interval_cases a
  · have f : 3*z*(1.27+1.816*z+2.89*T) ≤ Forest.unit 4 Q T*Q := by
      linarith only [r,mul_le_mul_of_nonneg_left u s.pz.le,s.pz,sq_nonneg z]
    have b : Forest.unit 1 (Crown.roof 1 δ T) T=0 := by norm_num [Forest.unit,fare,quad,tilt]
    unfold Forest.phi
    rw [b,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left f s.pd.le]
  have b : Forest.unit 2 (Crown.roof 2 δ T) T=0.8 := by norm_num [Forest.unit,fare,quad,tilt]
  have hi : Crown.roof 2 δ T ≤ 0.203 := by
    unfold Crown.roof
    norm_num
    have r1 : (2.117+T)^2 ≤ 2.357^2 := pow_le_pow_left₀ (by linarith only [s.nt])
      (by linarith only [u]) 2
    linarith only [mul_le_mul_of_nonneg_left r1 s.pd.le,s.ud]
  have f : 2*z*(1.27+1.816*z+2.89*T) ≤ Forest.unit 4 Q T*Q-0.8*Crown.roof 2 δ T := by
    linarith only [r,hi,l,mul_le_mul_of_nonneg_left u s.pz.le,sq_nonneg z]
  unfold Forest.phi
  rw [b,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left f s.pd.le]


lemma possible : Crown.possible b δ z Q T (price b δ z T) := by
  have q := v.three
  rcases le_or_gt b 4 with h|h
  · interval_cases b
    · exact three v
    by_cases x : 0.1 ≤ z ∧ T ≤ 0.24
    · exact four v x.1 x.2
    left
    have e : price 4 δ z T = δ*z*(1.27+1.816*z+0.89*T) := by
      simp [price,pick,x]
      norm_num [Rule.width,rule4,cv]
    rw [e,mul_right_comm]
    have t := v.az
    norm_num at t
    apply mul_le_mul_of_nonneg_right _ v.pz.le
    apply mul_le_mul_of_nonneg_left _ v.pd.le
    norm_num [Forest.unit,fare,quad,tilt]
    linarith only [t]
  have l := Silo.value_bound v
  simp only [band,min_eq_right (show 5 ≤ b by omega),Nat.cast_ofNat] at l
  left
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  have e : price b δ z T = δ*z*(1.27+2.27*z+0.89*T) := by
    norm_num [price,pick,h3,h4,rule5,Rule.width,cv]
  rw [e,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ v.pz.le
  apply mul_le_mul_of_nonneg_left _ v.pd.le
  norm_num [Forest.unit,fare,quad,tilt,h3,show ¬b ≤ 1 by omega,
    show ¬b ≤ 2 by omega,show b ≠ 2 by omega]
  linarith only [l]


lemma lift {R : ℝ} (u : Code c b δ z T Q L) (ur : Q ≤ R) :
    Lift c.flex (c.grad δ z T) (c.capCost δ T-c.bottom δ z T) (c.capCost δ T-Q)
      z c.cnt b (R-c.bottom δ z T) H (c.init δ z T) (δ*L)
      (Q-c.bottom δ z T) := by
  have w := Silo.bottom v
  have lb : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  refine ⟨v.pz.le,Nat.cast_nonneg _,?_,?_,?_,?_,?_,u.eq,by ring⟩
  · rw [u.gain]
    apply mul_nonneg v.pd.le
    unfold coefficient
    split_ifs <;> linarith only [v.pz,v.nt]
  · rw [u.floor]
    exact sub_nonneg.mpr (Silo.floor_le v)
  · rw [u.floor]
    linarith only [w,mul_nonneg (sub_nonneg.mpr lb) v.pz.le]
  · exact sub_le_sub_right ur _
  rw [u.flex,u.cnt,u.floor]
  split_ifs with h
  · norm_num
    linarith only [w,ur]
  rw [show band b=b by unfold band;omega]
  simp

open Delta17

def Route (b : ℕ) (δ a z T Q H m L : ℝ) :=
  ∃ u τ Λ K s b₀ m₀ M Y w v D, 0 ≤ u ∧ u ≤ 1 ∧ (1+z-z*a)*(1+δ*u) ≤ 1 ∧
    0 ≤ τ ∧ (τ=0 ∨ δ*(m+T) ≤ Λ ∧ δ*((m+T)^2-m)-Q ≤ K) ∧
    Table τ Λ K δ z (z*a) (price b δ z T) T
      (δ*Ivy.factor b δ z T) (δ*weight b z) (δ*weight b z) b H
      (δ*L) (1+δ*u) s b₀ m₀ M Y w v D

lemma route (na : 1 ≤ a) (h : Code c b δ z T Q L) (e : c.width δ z T = price b δ z T)
    (q : Choice c δ a z T Q) :
    Route b δ a z T Q H m L := by
  obtain ⟨u,τ,R,s,b₀,m₀,M,Y,w,y,D,n,u1,uc,p,l,x,t⟩ := q
  have pz := v.pz
  have pd := v.pd
  have r := Kite.translate t (lift v h x) (e.le.trans (pp v).2) (by positivity)
    (by nlinarith only [na,pz]) (by positivity) uc
  rw [h.rate,h.due,e] at r
  refine ⟨u,τ,_,_,s,b₀,m₀,_,Y,w,y,D,n,u1,uc,p,?_,r⟩
  by_cases j : 5 ≤ b
  · exact Or.inl (l (h.cnt.trans (min_eq_right j)))
  right
  unfold Rule.capCost Rule.guess
  rw [h.cnt,show band b=b by unfold band;omega]
  have y₁ : (3:ℝ) ≤ b := by exact_mod_cast v.three
  have r₁ : 0 ≤ (b:ℝ)+0.117+m+2*T-1 := by linarith only [y₁,v.bm,v.nt]
  constructor
  · exact mul_le_mul_of_nonneg_left (add_le_add_left v.inc T) pd.le
  linarith only [mul_nonneg pd.le (mul_nonneg (sub_nonneg.mpr v.inc) r₁)]



def OptionOf (b : ℕ) (δ a z T Q : ℝ) :=
  Choice (pick b z T) δ a z T Q ∨ Zone b δ z T ∧ Choice rule144 δ a z T Q

lemma prepare (na : 1 ≤ a) (p : OptionOf b δ a z T Q) :
    ∃ L, L ≤ ceiling b δ z T Q ∧ Route b δ a z T Q H m L := by
  rcases p with y|⟨h,y⟩
  · exact ⟨_,by unfold ceiling; split; exact le_max_left _ _;exact le_rfl,route v na (code v) rfl y⟩
  obtain ⟨g,e⟩ := specialCode (Q:=Q) h
  exact ⟨_,by rw [ceiling,ite_eq_left h];exact le_max_right _ _,route v na g e y⟩

def Ready (δ : ℝ) : Prop :=
  ∀ {b : ℕ} {H m T z Q a : ℝ}, Board δ H m T z Q b → Ivy.limit b ≤ a →
    a ≤ 4.001 → 0.06 ≤ z → OptionOf b δ a z T Q

lemma compression {u F : ℝ} (n : 0 ≤ u) (h : u ≤ 1) (f : F ≤ δ^2/2) :
    (1-δ+F)*(1+δ*u) ≤ 1 := by
  have l := v.pd
  have s : 0 ≤ 1-δ+δ^2/2 := by linarith only [v.ud,sq_nonneg δ]
  have t : 1+δ*u ≤ 1+δ := by linarith only [mul_le_mul_of_nonneg_left h l.le]
  refine (mul_le_mul (by linarith only [f]) t (by positivity) s).trans ?_
  linarith only [mul_nonneg (sq_nonneg δ) (show 0 ≤ 1-δ by linarith only [v.ud])]

open Soft Infer
variable {V W : Type} {G : Web V} {X Y : Finset V} {w l t g : V → ℝ}
  {D : Arcs V W} {c₀ k E P J : ℝ}

lemma supply (cert : Ready δ) (sys : System G X w l δ b)
    (total : (∑ i ∈ X,w i) = m) (len : lengthCost X w l = T) (sqeq : sq G X w = Q + m)
    (p : Plan G X Y w l t g δ z (δ*Ivy.factor b δ z T) (δ*weight b z) (δ*weight b z)
      c₀ k (price b δ z T) T E P J H D)
    (fv : variance Y w t ≤ δ^2/2) (ak : a*z=k) (la : Ivy.limit b ≤ a)
    (ua : a ≤ 4.001) (lz : 0.06 ≤ z) :
    z ≤ D.total+D.margin Y w
      (Track.price G X Y w l z (δ*Ivy.factor b δ z T) (δ*weight b z) (δ*weight b z) t)+
        δ*ceiling b δ z T Q := by
  by_contra! cheap'
  have na : 1 ≤ a := le_trans (by unfold Ivy.limit;split <;> norm_num) la
  have pk : 0 < k := ak.symm.trans_gt (mul_pos (by linarith only [na]) v.pz)
  obtain ⟨r,up,u,τ,Λ,K,s,b₀,m₀,M,A,f,y,D₀,n,h,uc,nu,ab,tab⟩ := prepare v na (cert v la ua lz)
  have cheap : D.total+D.margin Y w
      (Track.price G X Y w l z (δ*Ivy.factor b δ z T) (δ*weight b z) (δ*weight b z) t)+δ*r < z :=
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left up v.pd.le) _) cheap'
  rw [mul_comm z a,ak] at uc tab
  have pu : 0 < 1+δ*u := by have := v.pd;positivity
  have uk : k*(1+δ*u) ≤ 1 := by
    have t1 : k ≤ 0.81 := by linarith only [ak,v.uz,mul_le_mul_of_nonneg_right ua v.pz.le]
    have t2 : 1+δ*u ≤ 1.06 := by linarith only [v.ud,mul_le_mul_of_nonneg_left h v.pd.le]
    linarith only [mul_le_mul t1 t2 pu.le (by norm_num)]
  have sh : Gale.Shift G X w l (Gale.field G X w l z δ Λ) δ τ K := by
    rcases ab with rfl|⟨i,j⟩
    · intro y ny
      simpa using sys.pal y ny
    exact Gale.shift sys nu i total len (by linarith only [sqeq,j])
  have q : Stage δ z k (price b δ z T) T (δ*Ivy.factor b δ z T)
      (δ*weight b z) (δ*weight b z) (1+δ*u) H c₀ E J P (variance Y w t) H :=
    ⟨v.pd,v.pz.le,pk,uk,pu,(pp v).2,mul_pos v.pd (Ivy.positive v).2.1,
      p.nν,p.nβ,by rw [show c₀=1+z-k by linarith only [p.edge]];exact uc,
      p.edge,p.nE,p.et,p.nJ,p.nP,compression v n h fv,le_rfl⟩
  refine cheap.not_ge (Canal.apply_charge p (pp v).2 sh sys.cap le_rfl pk cheap
    (Delta17.deliver q ?_ tab))
  have i : 0 ≤ ∑ i ∈ tail Y t,rem w t i *
      Track.price G X Y w l z (δ*Ivy.factor b δ z T) (δ*weight b z) (δ*weight b z) t i :=
    sum_nonneg fun i hi => mul_nonneg (p.wk.nn _ hi) (p.nL _ (tail_sub _ _ hi))
  linarith only [i,Canal.cost p cheap]

end Kite

end
end Packet617

/- Alternative cost within rank four. -/

namespace Packet617
namespace Forest.Silo.Ferry
open Bits
noncomputable section
variable {δ z T W : ℝ}

def card44 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,628,2620,385,5900,182,2680,320,3222⟩
def box44 : Block 4 := ![(0,30000),(5000,5883),(0,24000),(15000,20200)]
def tree440 : Tree 4 :=
  (.fork 3 17600
    (.fork 3 16300
     (.fork 1 5441
      (.leaf 1480000000)
      (.fork 2 12000
       (.fork 0 15000
        (.leaf 0)
        (.leaf 0))
       (.fork 0 15000
        (.leaf 0)
        (.leaf 0))))
     (.fork 1 5441
      (.leaf 3128021404)
      (.fork 2 12000
       (.fork 0 15000
        (.leaf 0)
        (.leaf 0))
       (.fork 0 15000
        (.leaf 0)
        (.leaf 0)))))
    (.fork 3 18900
     (.fork 1 5441
      (.leaf 3083026983)
      (.fork 2 12000
       (.leaf 7789)
       (.fork 0 15000
        (.leaf 5551000000)
        (.leaf 10866001034))))
     (.leaf 5355018534)))
theorem pass440 : tree440.run (accept card44 0 0) box44 = true := by decide +kernel
def tree441 : Tree 4 :=
  (.fork 3 17600
    (.fork 3 16300
     (.fork 1 5441
      (.leaf 0)
      (.fork 2 12000
       (.fork 0 15000
        (.leaf 0)
        (.leaf 0))
       (.leaf 0)))
     (.fork 1 5441
      (.leaf 0)
      (.fork 2 12000
       (.fork 0 15000
        (.leaf 0)
        (.leaf 0))
       (.leaf 0))))
    (.leaf 20138))
theorem pass441 : tree441.run (accept card44 1 0) box44 = true := by decide +kernel
def tree442 : Tree 4 :=
  (.leaf 0)
theorem pass442 : tree442.run (accept card44 0 1) box44 = true := by decide +kernel
def tree443 : Tree 4 :=
  (.leaf 0)
theorem pass443 : tree443.run (accept card44 1 1) box44 = true := by decide +kernel

theorem result44 (ins : Inside 100000 box44 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card44 δ z T W :=
  ⟨use_grid _ _ _ _ pass440 ins cond,
    use_grid _ _ _ _ pass441 ins cond,
    use_grid _ _ _ _ pass442 ins cond,
    use_grid _ _ _ _ pass443 ins cond⟩


end
end Forest.Silo.Ferry
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Forest.Silo
open Arcs Soft Infer
open Ivy (factor)
open Track (deep)
open Glacier (value)


variable {V W : Type} {G : Web V} {X Y : Finset V} {x : V} {w l t g : V → ℝ}
   {D : Arcs V W} {δ z H T Q m P E J c k : ℝ} {b a : ℕ} {i : Mode}


def Mode.fine (b : ℕ) (δ z T Q : ℝ) (i : Mode) :=
  if i=.far then Kite.ceiling b δ z T Q else i.fee b δ z T Q

lemma enlarged (b : ℕ) (δ z T Q : ℝ) (i : Mode) : i.fee b δ z T Q ≤ i.fine b δ z T Q := by
  unfold Mode.fine
  split
  · subst i
    simp only [Mode.fee,Kite.ceiling]
    split
    · exact le_max_left _ _
    exact le_rfl
  exact le_rfl

section
variable (v : Board δ H m T z Q b)
include v
open Kite (special Zone)

lemma rateFine (i : Mode) :
    Rate (i.fine b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  have u := rate v i
  refine ⟨u.nl.trans (enlarged ..),?_,u.ng,u.ug,u.nn,u.un,u.nc,u.uc⟩
  by_cases eq : i = .far
  · subst i
    simp only [Mode.fine,Kite.ceiling,↓reduceIte]
    split
    · next h =>
        obtain ⟨rfl,ld,lz,ut⟩ := h
        apply max_le u.ul
        have a : 0.628+0.62*z-0.615*T+5.9*δ ≤ 1.2 := by linarith only [v.uz,v.ud,v.nt]
        have n : 0 ≤ Q-4*z := by have := v.az;norm_num at this;linarith only [this]
        have r : Q-4*z ≤ 0.3 := by linarith only [v.start,lz,ld]
        have c : 0.182+2.68*z+0.32*T ≤ 1 := by linarith only [v.uz,ut]
        unfold special
        linarith only [mul_le_mul_of_nonneg_left a v.pz.le,v.uz,
          mul_le_mul_of_nonneg_right c n,r]
    exact u.ul
  simpa [Mode.fine,eq] using u.ul

lemma enoughFine (i : Mode) (h : i.fits z) :
    z ≤ maxPay δ z+δ*i.fine b δ z T Q :=
  (enough v i h).trans (add_le_add_right (mul_le_mul_of_nonneg_left (enlarged ..) v.pd.le) _)

lemma specialEnds (h : Zone b δ z T) :
    Ends b δ z T Q (special δ z T Q) (factor b δ z T) (weight b z) Mode.far.cost := by
  obtain ⟨rfl,ld,lz,ut⟩ := h
  have t : Bits.Inside 100000 Ferry.box44 ![Ferry.excess 4 Q z,δ,T,z] := by
    have l := v.az
    norm_num at l
    intro j
    fin_cases j <;> norm_num [Ferry.box44,Ferry.excess,band] <;> constructor <;>
      linarith only [l,v.start,lz,ld,ut,v.ud,v.uz,v.nt]
  refine Ferry.Match.ends ?_ (Ferry.result44 t (Ferry.room v))
  constructor <;>
    norm_num [Ferry.card44,Ferry.amount,Ferry.excess,band,fare,quad,tilt,special,Mode.cost,factor,weight]
  left
  ring

lemma allEnds (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fine b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  have a := Ferry.ready v i h
  by_cases eq : i = .far
  · subst i
    simp only [Mode.fine,Kite.ceiling,↓reduceIte]
    split
    · next y =>
        rcases le_total (high b δ z T Q) (special δ z T Q) with r|r
        · rw [max_eq_right r]
          exact specialEnds v y
        rw [max_eq_left r]
        exact a
    exact a
  simpa [Mode.fine,eq] using a
end

def tariff (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (b : ℕ) (δ z T : ℝ) (t : V → ℝ) :=
  Track.price G X Y w l z (δ*factor b δ z T) (δ*weight b z) (δ*weight b z) t

structure Deal (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (b : ℕ) (δ z T Q : ℝ) (i : Mode) (h : ℝ) : Prop where
  valid : D.Valid G Y w δ
  fits : i.fits z
  small : D.total ≤ maxPay δ z
  nh : 0 ≤ h
  gain : 2*D.total+0.85*z^2-i.cost*D.total^2+2*h ≤
    2*D.total+z^2-4*D.total^2+D.returned G Y+gone G Y (w-D.pay)+
      2*D.margin Y w (surplus G X w z)
  cash : z ≤ D.total+δ*bill (i.fine b δ z T Q) (factor b δ z T) (weight b z) (D.defect Y w l) h

variable (v : Board δ H m T z Q b)
include v

lemma nn (sys : System G X w l δ b) (sub : Y ⊆ X) (mi : ∀ i ∈ X,1+z ≤ load G X w i) :
    Nonneg Y (tariff G X Y w l b δ z T t) := by
  intro j hj
  have u := mul_nonneg v.pd.le (nRange v).1
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg v.pd.le (gRange v).1) (sub_nonneg.mpr (sys.len j (sub hj))))
    (mul_nonneg u (sub_nonneg.mpr (mi j (sub hj))))) (mul_nonneg u (le_max_left _ _))

lemma saving [Fintype V] (r : D.Pattern G Y (part Y t) w δ) (d : Cut Y t)
    (pw : Positive Y w) (j : Savings.SpreadBound D Y (part Y t) w δ) (q : D.total ≤ z)
    (all : i ≠ .free → (∑ j ∈ tail Y t,rem w t j) ≤ 4.001*z)
    (lo : i = .near → (∑ j ∈ tail Y t,rem w t j) ≤ 1.12*z) :
    (3.85-i.cost)*D.total^2 ≤
      D.returned G Y + gone G Y (w-D.pay)-2*D.margin Y w (deep G Y w t z)+
        0.15*(z^2-D.total^2) := by
  have l := Climb.rest_le d pw
  by_cases h : i = .free
  · subst i
    simp only [Mode.cost]
    linarith only [Track.paid r d pw.nn q,sq_nonneg (D.total-2*D.innerMass (part Y t)),
      mul_self_le_mul_self r.total_nn q]
  have u := Granite.info r j d pw.nn (by linarith only [v.ud]) q v.uz (l.trans (all h))
  by_cases ne : i = .near
  · have a := u.gain (α:=2.35) (c:=0.168) (t₀:=0.33) (r₀:=0.119)
      (by linarith only [l,lo ne,v.pz]) (by norm_num [Granite.Info.Check])
    subst i
    simp only [Mode.cost]
    linarith only [a]
  have e : i.cost = 3.222 := by cases i <;> simp_all only [Mode.cost,not_true_eq_false]
  rw [e]
  linarith only [u.gain_all]


lemma contract [Fintype V] (sys : System G X w l δ b) (sub : Y ⊆ X)
    (mi : ∀ j ∈ X,1+z ≤ load G X w j)
    (r : D.Pattern G Y (part Y t) w δ) (d : Cut Y t)
    (j : Savings.SpreadBound D Y (part Y t) w δ)
    (fit : i.fits z) (all : i ≠ .free → (∑ l ∈ tail Y t,rem w t l) ≤ 4.001*z)
    (lo : i = .near → (∑ l ∈ tail Y t,rem w t l) ≤ 1.12*z)
    (paid : z ≤ D.total+D.margin Y w (tariff G X Y w l b δ z T t)+δ*i.fine b δ z T Q) :
    ∃ (E : Arcs V W) (h : ℝ), Deal E G X Y w l b δ z T Q i h := by
  have nl := nn (t:=t) v sys sub mi
  obtain ⟨E,p,s,uq,cost⟩ :
      ∃ E : Arcs V W, E.Pattern G Y (part Y t) w δ ∧
        Savings.SpreadBound E Y (part Y t) w δ ∧ E.total ≤ maxPay δ z ∧
        z ≤ E.total+E.margin Y w (tariff G X Y w l b δ z T t)+δ*i.fine b δ z T Q := by
    rcases le_total D.total (maxPay δ z) with a|a
    · exact ⟨D,r,j,a,paid⟩
    have pos : 0 < maxPay δ z := by
      unfold maxPay
      split
      · exact v.pz
      linarith only [v.pz,mul_le_mul_of_nonneg_right v.ud v.pz.le]
    obtain ⟨E,p,s,q,_⟩ := Savings.thin r j pos a
      (by linarith only [(maxPay_range v).2,v.uz,v.ud])
    exact ⟨E,p,s,q.le,by linarith only [q,p.margin_nn nl,enoughFine v i fit]⟩
  have q := uq.trans (maxPay_range v).2
  have cost₀ := saving v p d (sys.pos.mono sub) s q all lo
  let h := E.margin Y w (surplus G X w z)+E.margin Y w (deep G Y w t z)
  have nh : 0 ≤ h := add_nonneg
    (p.margin_nn fun j hj => sub_nonneg.mpr (mi _ (sub hj)))
    (p.margin_nn fun _ _ => le_max_left _ _)
  refine ⟨E,h,p.toValid,fit,uq,nh,?_,?_⟩
  · unfold h
    linarith only [cost₀]
  unfold tariff at cost
  rw [Track.paid_eq] at cost
  unfold bill h
  linarith only [cost]

lemma choose (cert : Kite.Ready δ) (sys : System G X w l δ b)
    (total : (∑ j ∈ X,w j) = m) (len : lengthCost X w l = T) (sqeq : sq G X w = Q + m)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (p : Plan G X Y w l t g δ z (δ*factor b δ z T) (δ*weight b z) (δ*weight b z)
      c k (Kite.price b δ z T) T E P J H D)
    (fv : variance Y w t ≤ δ^2/2) :
    ∃ i : Mode, i.fits z ∧ (i ≠ .free → k ≤ 4.001*z) ∧ (i = .near → k ≤ 1.12*z) ∧
      z ≤ D.total+D.margin Y w (tariff G X Y w l b δ z T t)+δ*i.fine b δ z T Q := by
  have u : k ≤ 4.001*z := by
    linarith only [p.budget,p.nP,mul_nonneg p.nγ p.nE,mul_nonneg p.nν p.nJ,v.pz]
  have a := div_mul_cancel₀ k v.pz.ne'
  rcases le_total (k/z) (Ivy.limit b) with y|y
  · refine ⟨.near,trivial,fun _ => u,fun _ => (div_le_iff₀ v.pz).mp (y.trans (Ivy.limit_le b)),?_⟩
    simp [Mode.fine,Mode.fee,← mul_assoc]
    exact Ivy.low Oriole.low v p gap ir fv a y
  have g := (div_le_iff₀ v.pz).mpr u
  rcases le_total z 0.06 with h|h
  · refine ⟨.small,h,fun _ => u,by simp,?_⟩
    simp [Mode.fine,Mode.fee,← mul_assoc]
    exact Wren.Piper.small_z v p gap ir fv a
      (le_trans (by unfold Ivy.limit;split <;> norm_num) y) g h
  refine ⟨.far,h,fun _ => u,by simp,?_⟩
  rw [Mode.fine,ite_eq_left rfl]
  exact Kite.supply v cert sys total len sqeq p fv a y g h


open Strong

lemma offer [Fintype V] (cert : Kite.Ready δ) (h : System G X w l δ b)
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ j ∈ Y,w j) = 1+z) (mi : ∀ j ∈ X,1+z ≤ load G X w j)
    (total : (∑ j ∈ X,w j) = m) (len : lengthCost X w l = T) (sqeq : sq G X w = Q + m)
    (eh : (∑ j ∈ X,w j*surplus G X w z j) = H)
    (wide : Wide G X w (1+Kite.price b δ z T))
    (r : Chart G Y w (tariff G X Y w l b δ z T t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (fv : variance Y w t ≤ δ^2/2) :
    ∃ (E : Arcs V W) (i : Mode) (s : ℝ), Deal E G X Y w l b δ z T Q i s := by
  rcases le_or_gt z (D.total+D.margin Y w (tariff G X Y w l b δ z T t)) with ok|bad
  · obtain ⟨E,s,res⟩ := contract (i:=.free) v h sub mi r.pat r.cut j trivial
      (by simp) (by simp) (ok.trans (le_add_of_nonneg_right
        (mul_nonneg v.pd.le (rateFine v .free).nl)))
    exact ⟨E,.free,s,res⟩
  let c := ∑ j ∈ part Y t,main w t j
  let k := ∑ j ∈ tail Y t,rem w t j
  have y : Survey G X Y w l t δ c k (1+Kite.price b δ z T) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,v.pd.le,by linarith only [v.ud]⟩
  have nv := mul_nonneg v.pd.le (nRange v).1
  have p : Plan G X Y w l t g δ z (δ*factor b δ z T) (δ*weight b z) (δ*weight b z)
      c k (Kite.price b δ z T) T (lengthCost (part Y t) (main w t) l) P
      (∑ j ∈ part Y t,main w t j*surplus G X w z j) H D :=
    ⟨y,r,j,v.pz.le,mul_nonneg v.pd.le (gRange v).1,nv,nv,(r.cut.total w).trans mass,
      mi,eh.le,rfl,rfl,bad⟩
  obtain ⟨i,fit,all,lo,pay⟩ := choose v cert h total len sqeq gap ir p fv
  obtain ⟨E,s,res⟩ := contract v h sub mi r.pat r.cut j fit all lo pay
  exact ⟨E,i,s,res⟩

open Multiply

omit v in
lemma obtain_offer [Fintype V] {n : ℕ} [NeZero n] (cert : Kite.Ready δ)
    (s : State (extend G n) (Multiply.copies X n) (divide w n) (same l n) b δ z)
    (hs : System (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (gap : Sharp.Gap (Multiply.copies X n) (same l n))
    (ir : Iris.Bound (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ j ∈ Y,w j) = 1+z)
    (mi : ∀ j ∈ Multiply.copies X n,1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) j)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n)
      (1+Kite.price b δ z (lengthCost (Multiply.copies X n) (divide w n) (same l n)))) (big : 2000 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (i : Mode) (h : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) b δ z
        (lengthCost (Multiply.copies X n) (divide w n) (same l n)) (value (extend G n) (Multiply.copies X n) (divide w n) b) i h := by
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n := fun _ hi => member.mpr (sub (member.mp hi))
  let T := lengthCost (Multiply.copies X n) (divide w n) (same l n)
  let L := tariff (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) b δ z T
  have nl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := nn s hs sub' mi
  have ct : Continuous L := Track.continuous_price .. 
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L ct nl
    (fun t => uniform_price w l z _ _ _ t) (by linarith only [s.ud] : δ < 1)
    (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer s cert hs bx gap ir sub' ((Multiply.total _ _ n).trans mass) mi rfl rfl
    (by rw [unroll,sub_add_cancel]) rfl wide r j
    (c.trans (by
      have u : (2000:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,s.uz,mul_self_le_mul_self (by norm_num) s.ld,
        mul_le_mul_of_nonneg_left u (sq_nonneg δ)]))


omit v in
lemma drop [Fintype V] [Fintype W] {s : ℝ}
    (sys : System G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (hx : x ∈ X) (mass : (∑ j ∈ row G X x,w j) = 1+z)
    (v : State G X w l (a+1) δ z) (j : Holds δ a)
    (p : Deal D G X (row G X x) w l (a+1) δ z (lengthCost X w l) (value G X w (a+1)) i s) :
    False := by
  let Y := row G X x
  have sub := row_sub G X x
  obtain ⟨R,er,sav⟩ := p.valid.save_order
  have h := p.valid.ordered_step sys hx er
  have t := p.valid.ordered_drop sub sys.pos.nn a mass (R:=R) sav
  have n := new_total D sub w
  rw [mass] at n
  have e := p.valid.new_length sub w l
  have nq := p.valid.total_nn
  have uq := p.small.trans (maxPay_range v).2
  have nd := p.valid.defect_nn fun i hi => sys.len _ (sub hi)
  have ud := Climb.def_le sys sub p.valid
  let A := (X\Y).disjSum D.E
  let Q₁ := value (D.ordered G R) A (D.newW w) a
  let U := left (value G X w (a+1)) z i.cost D.total s
  have bd : Q₁ ≤ U := by
    unfold Q₁ A Y U left value
    push_cast
    linarith only [p.gain,t,n]
  have stay : U+1.53*D.total ≤ value G X w (a+1) := by
    unfold U left
    linarith only [safe_budget v nq p.small i,p.nh]
  have ge := h.energy_nn pa
  refine close v (rateFine v i) nd ud p.nh nq uq p.cash (allEnds v i p.fits) ?_ ?_
  · apply le_trans _ bd
    unfold Q₁ A Y value
    push_cast
    linarith only [ge,n]
  intro l₀
  have ge₁ : (a:ℝ) ≤ ∑ k ∈ A,D.newW w k := by
    unfold A Y
    push_cast at l₀
    linarith only [l₀,n]
  have safe : Safe (D.ordered G R) A (D.newW w) (D.newL l) δ a := by
    change Q₁+1.53*lengthCost A (D.newW w) (D.newL l) ≤ 1.026 ∧ Q₁+2.53*δ ≤ 1.026
    unfold A Y
    constructor <;> linarith only [e,bd,stay,nd,v.top,v.start,nq]
  have u := j h (p.valid.box box sub R) (gap.update p.valid.toReady sub)
    (ir.step p.valid.toReady sub sys.len R) pa ge₁ safe
  have nt := len_nonneg h.pos.nn h.len
  have np : 0 ≤ Q₁ := core_nn h pa ge₁
  have ut : lengthCost A (D.newW w) (D.newL l) ≤ 0.671 := by
    change Q₁+1.53*lengthCost A (D.newW w) (D.newL l) ≤ 1.026 ∧ _ at safe
    linarith only [np,safe.1]
  have g := rise v.toSpan (le_refl a) np bd nt e.le ut
  rw [Nat.add_sub_cancel]
  unfold Target at u
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_left g v.pd.le))
  push_cast
  linarith only [n]


omit v in
lemma positive [Fintype V] (cert : Kite.Ready δ) (p : Cutset.Span δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 2 ≤ a)
    (h : System G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (ir : Iris.Bound G X w l δ) (safe : Safe G X w l δ (a+1))
    (gt : ((a+1:ℕ):ℝ) ≤ ∑ j ∈ X,w j)
    (up : (∑ j ∈ X,w j) ≤ ((a+1:ℕ):ℝ)+1.98*δ)
    (hx : x ∈ X) (n : (∑ j ∈ row G X x,w j) = 1+z)
    (mi : ∀ j ∈ X, 1+z ≤ load G X w j) (pz : 0 < z) :
    Target G X w l δ (a+1) := by
  let N := 2000
  have : NeZero N := ⟨by decide⟩
  suffices Target (extend G N) (Multiply.copies X N) (Multiply.divide w N) (same l N) δ (a+1) by
    simpa only [Target,value,Multiply.total,energy_eq,length_eq] using this
  have g := system h (by linarith only [p.ud]) N
  have b := Multiply.box box N
  have t := Multiply.gap gap N
  have s : Safe (extend G N) (Multiply.copies X N) (Multiply.divide w N) (same l N) δ (a+1) := by
    simpa only [Safe,value,energy_eq,length_eq,Multiply.total] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ j ∈ Multiply.copies X N,Multiply.divide w N j := by
    simpa only [Multiply.total] using gt
  have l₂ : (∑ j ∈ Multiply.copies X N,Multiply.divide w N j) ≤ ((a+1:ℕ):ℝ)+1.98*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ j ∈ Multiply.copies X N, 1+z ≤ load (extend G N) (Multiply.copies X N) (Multiply.divide w N) j := by
    intro j hj
    rw [Multiply.fold_load,fold_divide]
    exact mi _ (member.mp hj)
  by_contra bad
  have u := Forest.state p g mi' (by omega) l₁ l₂ s pz bad
  have ir' := ir.splitCopies (n:=N) h.pos.nn
  have full := Crown.wide ih g b t ir' mi' u (Kite.pp u).1 (Kite.pp u).2 (Kite.possible u)
  let y : Copies V N := (x,0)
  have hy : y ∈ Multiply.copies X N := member.mpr hx
  have mass : (∑ j ∈ row (extend G N) (Multiply.copies X N) y,Multiply.divide w N j)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : Multiply.copies (row G X x) N = row (extend G N) (Multiply.copies X N) y := (row_eq G X y).symm
  obtain ⟨D,i,s',r⟩ := obtain_offer cert u g b t ir' (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' full le_rfl
  rw [key] at r
  exact drop g b t ir' (by omega) hy mass u (ih a (by omega)) r

omit v in
theorem holds (p : Cutset.Span δ) (cert : Kite.Ready δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro V _ G X w l h box gap ir pa ge ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact Forest.first h gap p
      have u : 0 < a := by omega
      apply Forest.reduce h pa p box ir ok ge
      intro v t b iw safe gt up
      by_cases d : a = 1
      · subst a
        exact Forest.second t gap p gt up safe
      have total := lt_of_lt_of_le (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact Forest.skip (ih a (by omega)) t b gap iw safe u p gt hx n mi small
      exact positive cert p ih (by omega) t b gap iw safe gt up hx n mi pz

end Forest.Silo

namespace Cherry
open Arcs Wall Hatch Gem Local617 Quartz
variable {V : Type} {X : Finset V} {r a : ℕ}

theorem withoutCore (cert : Kite.Ready ((1:ℝ)/r))
    [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 17 ≤ r) (ur : r < 24) : False := by
  have lo : 6 ≤ a+1 := by
    have := M.lo
    by_contra! b
    obtain rfl : a=4 := by omega
    exact no_five_core M (by omega)
  have rp : (17:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have ld : 0.04347 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤23 by exact_mod_cast (show r ≤ 23 by omega)])
  have ud : δ ≤ 0.05883 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  rcases Hatch.checked hr ur loz ((Nat.mul_le_mul_left _ lo).trans_lt za) with ok | ⟨rfl,rfl⟩
  · exact Sumac.run M hr loz za pa mi hx s
      (fun _ f => first (Forest.Silo.holds (δ:=δ) ⟨ld,ud⟩ cert) M (by omega) ⟨ld,ud⟩ rate loz mi f) ok
  exact Home.nineteen M za lo mi

theorem seventeen (r : ℕ) (cert : Kite.Ready ((1:ℝ)/r)) (hr : 17 ≤ r) (ur : r < 24) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact withoutCore cert M hr ur

end Cherry

end
end Packet617

end Bounty
