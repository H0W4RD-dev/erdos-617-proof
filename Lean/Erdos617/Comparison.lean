import Erdos617.From24

/-! Signed coefficients and the final interval of a box. -/

namespace Bounty

/- Sharing a coefficient grid and subdividing the last interval -/

namespace Bits

/- Use a sign and magnitude for the large intermediate integers. The map
   FastWord.read below verifies every operation against IntWord. -/
inductive SignedDigit where
  | pos (v : Nat)
  | neg (v : Nat)

namespace SignedDigit

def diff (a b : Nat) : SignedDigit := bif Nat.ble b a then pos (Nat.sub a b) else neg (Nat.sub b a)
def add : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => pos (Nat.add a b)
  | neg a, neg b => neg (Nat.add a b)
  | pos a, neg b => diff a b
  | neg a, pos b => diff b a
def sub : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => diff a b
  | neg a, neg b => diff b a
  | pos a, neg b => pos (Nat.add a b)
  | neg a, pos b => neg (Nat.add a b)
def mul : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => pos (Nat.mul a b)
  | neg a, neg b => pos (Nat.mul a b)
  | pos a, neg b => neg (Nat.mul a b)
  | neg a, pos b => neg (Nat.mul a b)
def liftN (k : Nat) : SignedDigit → SignedDigit
  | pos a => pos (Nat.add a (Nat.shiftLeft a k))
  | neg a => neg (Nat.add a (Nat.shiftLeft a k))
def withMask (m : Nat) : SignedDigit → Nat
  | pos a => Nat.add m a
  | neg a => Nat.sub m a
end SignedDigit

structure FastWord where
  size : Nat
  val : SignedDigit

def FastWord.plus (p q : FastWord) : FastWord := ⟨Nat.add p.size q.size,p.val.add q.val⟩
def FastWord.minus (p q : FastWord) : FastWord := ⟨Nat.add p.size q.size,p.val.sub q.val⟩
def FastWord.times (p q : FastWord) : FastWord := ⟨Nat.mul p.size q.size,p.val.mul q.val⟩
def FastWord.const (m : Nat) : FastWord := ⟨m,SignedDigit.pos m⟩
def FastWord.aff (b u L H : Nat) : FastWord :=
  ⟨Nat.add L H,SignedDigit.pos (Nat.add L (Nat.shiftLeft H (Nat.mul (Nat.succ b) u)))⟩
def FastWord.bump (p : FastWord) (b u : Nat) : FastWord :=
  ⟨Nat.add p.size p.size,SignedDigit.liftN (Nat.mul (Nat.succ b) u) p.val⟩
def FastWord.pass (b n : Nat) (p : FastWord) : Bool :=
  let m := mask b n
  Nat.ble (Nat.succ p.size) (mid b) && ((m &&& (p.val.withMask m)) == m)

namespace SignedDigit

def value : SignedDigit → ℤ
  | pos n => n
  | neg n => -(n:ℤ)

theorem difference (a b : ℕ) : (diff a b).value = (a:ℤ)-b := by
  by_cases h : b ≤ a
  · rw [diff,Nat.ble_eq_true_of_le h]
    change ((a-b:ℕ):ℤ) = _
    omega
  · have hb : Nat.ble b a = false := by
      cases t : Nat.ble b a with
      | false => rfl
      | true => exact False.elim (h (Nat.le_of_ble_eq_true t))
    rw [diff,hb]
    change -((b-a:ℕ):ℤ) = _
    omega

theorem sum (p q : SignedDigit) : (p.add q).value=p.value+q.value := by
  cases p <;> cases q <;> simp only [add,difference] <;> simp [value] <;> omega

theorem subtr (p q : SignedDigit) : (p.sub q).value=p.value-q.value := by
  cases p <;> cases q <;> simp only [sub,difference] <;> simp [value] <;> omega

theorem product (p q : SignedDigit) : (p.mul q).value=p.value*q.value := by
  cases p <;> cases q <;> simp [mul,value]

theorem increase (k : ℕ) (p : SignedDigit) :
    (p.liftN k).value=p.value+(p.value <<< k) := by
  cases p <;> simp [liftN,value,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

theorem masked (m : ℕ) (p : SignedDigit) :
    p.withMask m = (p.value + (m:ℤ)).toNat := by
  cases p <;> simp [withMask,value] <;> omega

end SignedDigit

namespace FastWord

def read (p : FastWord) : IntWord := ⟨p.size,p.val.value⟩

theorem sum (p q : FastWord) : (p.plus q).read=p.read.plus q.read := by
  simp [read,plus,IntWord.plus,SignedDigit.sum]

theorem subtr (p q : FastWord) : (p.minus q).read=p.read.minus q.read := by
  simp [read,minus,IntWord.minus,SignedDigit.subtr]

theorem product (p q : FastWord) : (p.times q).read=p.read.times q.read := by
  simp [read,times,IntWord.times,SignedDigit.product]

theorem increase (p : FastWord) (b u : ℕ) : (p.bump b u).read=p.read.bump b u := by
  simp [read,bump,IntWord.bump,SignedDigit.increase]

theorem passed {p : FastWord} {b m : ℕ} (h : pass b m p = true) :
    IntWord.pass b m p.read = true := by
  unfold pass at h
  have arg := Bool.and_eq_true_iff.mp h
  have size := Nat.le_of_ble_eq_true arg.1
  have test := arg.2
  simp only [SignedDigit.masked] at test
  simp only [IntWord.pass,read,Bool.and_eq_true]
  exact ⟨decide_eq_true (show p.size < mid b from size),test⟩

end FastWord

variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ}
    {p q : FastWord} {y z : ℝ} {a b m r D : ℕ}

def SR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : FastWord) (a : ℕ) (y : ℝ) : Prop := QR x s b d p.read a y

theorem SR.add (h : SR x s b d p a y) (h' : SR x s b e q a z) (eq : e=d) :
    SR x s b d (p.plus q) a (y+z) := by
  unfold SR at *
  rw [FastWord.sum]
  exact h.add h' eq

theorem SR.sub (h : SR x s b d p a y) (h' : SR x s b e q a z) (eq : e=d) :
    SR x s b d (p.minus q) a (y-z) := by
  unfold SR at *
  rw [FastWord.subtr]
  exact h.sub h' eq

theorem SR.mul (h : SR x s b d p a y) (h' : SR x s b e q m z) :
    SR x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold SR at *
  rw [FastWord.product]
  exact h.mul h'

theorem SR.scale (h : SR x s b d p a y) (m : ℕ) :
    SR x s b d (p.times (FastWord.const m)) (a*m) y := by
  unfold SR at *
  rw [FastWord.product]
  exact h.scale m

theorem SR.lift (h : SR x s b d p a y) (i : Fin n) :
    SR x s b (d + unit i) (p.bump b (s i)) a y := by
  unfold SR at *
  rw [FastWord.increase]
  exact h.lift i

theorem SR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    SR x s b 0 (FastWord.const m) a y := QR.atom m a y h

theorem SR.yes (h : SR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : FastWord.pass b m p = true) : 0 ≤ y :=
  QR.yes h hg hx pa (FastWord.passed ok)

lemma Inside.signedWord {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      SR t s b (unit i) (FastWord.aff b (s i) (B i).1 (B i).2) D (x i) :=
  h.compressed s b

end Bits


namespace Bits

/-- A common grid can be used for several polynomials of different degrees.
The order only controls the layout of the digits. -/
lemma Grid.reorder {n m : ℕ} {s d : Fin n → ℕ}
    (p q : Fin n → Fin n) (e : Fin n → ℕ)
    (hp : ∀ i, p (q i) = i) (hq : ∀ i, q (p i) = i)
    (hd : ∀ i, d (p i) ≤ e i)
    (g : Grid (fun i => s (p i)) e m) : Grid s d m := by
  let σ : Equiv.Perm (Fin n) := ⟨p,q,hq,hp⟩
  have hc (u : Fin n → ℕ) : code (fun i => s (p i)) (fun i => u (p i)) = code s u :=
    Equiv.sum_comp σ (fun i => s i * u i)
  have bound {u : Fin n → ℕ} (hu : u ≤ d) : (fun i => u (p i)) ≤ e :=
    fun i => (hu (p i)).trans (hd i)
  constructor
  · intro u hu
    rw [← hc]
    exact g.fits (bound hu)
  · intro u v hu hv he
    rw [← hc u, ← hc v] at he
    have eq := g.inj (bound hu) (bound hv) he
    funext i
    simpa only [hp] using congrFun eq (q i)

/-- For the last subdivision, hold the other coordinates fixed. Each
fork now partitions just one real interval, regardless of its index. -/
def Tree.slice {n : ℕ} (test : Pair → ℕ → Bool) : Tree n → ℕ → ℕ → Bool
  | .leaf i, l, h => test (l,h) i
  | .fork _ m a b, l, h => slice test a l m && slice test b m h

lemma Tree.point {n : ℕ} {test : Pair → ℕ → Bool} (t : Tree n)
    {l h : ℕ} (x : ℝ) (lo : (l:ℝ) ≤ x) (hi : x ≤ (h:ℝ))
    (ok : t.slice test l h = true) :
    ∃ I i, ((I.1:ℝ) ≤ x ∧ x ≤ (I.2:ℝ)) ∧ test I i = true := by
  induction t generalizing l h with
  | leaf i => exact ⟨(l,h),i,⟨lo,hi⟩,ok⟩
  | fork j m a b ha hb =>
    have w := Bool.and_eq_true_iff.mp ok
    rcases le_total x (m:ℝ) with hm|hm
    · exact ha lo hm w.1
    · exact hb hm hi w.2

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

namespace Gale.Soar
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)








def soar0On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))
  let a49 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a82 := FastWord.const 0x61a7
  let a95 := ((((((((FastWord.const 31).times a27).times a15).times a46).times (FastWord.const 50)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a82.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60)
  let a96 := FastWord.const 1
  let a101 := (FastWord.const gW).times a3
  let a102 := a101.times a15
  let a105 := (FastWord.const gV).times a3
  let a111 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a119 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a124 := (((a111.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a119.bump b 15)
  let a165 := (((a95.times (FastWord.const 0x5d21dba000)).minus ((((a54.times (FastWord.const 2)).plus (a62.times a96)).times ((((((((((a1.times a102).times a105).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a105.times a105).times a124)).times a59).bump b 60).plus ((((((a101.times a101).times a15).times a46).times (FastWord.const 0x186a0)).bump b 15).bump b 15))).bump b 1)).bump b 60).minus ((((((((FastWord.const gM).times a3).times (a27.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46)))).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 15).bump b 3)
  let a167 := (FastWord.const gU).times a3
  let a174 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a177 := ((a174.times (FastWord.const 1000)).bump b 60).plus a34
  let a178 := a27.times a177
  let a182 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a178.bump b 3)
  let a208 := (FastWord.const rX).times a3
  let a230 := a62.times ((FastWord.const rY).times a3)
  let a245 := ((a54.times a208).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a52.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a208).bump b 240))).plus ((a230.times ((((((a52.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a96).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a254 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a285 := ((a17.times (((a245.times (FastWord.const 20)).bump b 3).plus ((((a1.times a54).times a208).plus a230).times ((((((a102.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a105.times ((a124.bump b 240).minus a254)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a111.minus a49).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a119).bump b 15)).bump b 240).minus a254)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a303 := (((a165.plus ((((((a54.times a167).times (((((a1.times a182).times a59).times (FastWord.const 20)).bump b 60).minus ((a167.times ((((((a178.times a177).minus ((((a27.times a174).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).times (FastWord.const 20)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 0x4a817c800)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a285.bump b 60).plus ((((((((((a1.times a17).times a167).times a54).times a208).times a182).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a306 := (FastWord.const rP).times a3
  FastWord.pass b 960 ((a25.times a303).minus (((((((((((a17.times ((((a6.minus a306).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a82.times ((FastWord.const rO).times a3)))).times a25).plus ((a306.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 0x8e1bc9bf040000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240))

def soar0 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar0On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 5
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 0x2e90edd000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 0x186a0
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 0x186a0
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 0x2540be400
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 0x56bc75e2d63100000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 50
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p83 := p82.mul p17
  have p84 := p15.scale 0x2540be400
  have p85 := p84.lift 1
  have p86 := p85.sub p83 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.scale 0x2540be400
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 3
  have p95 := p80.sub p94 (by decide +kernel)
  have p96 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p97 := p62.mul p96
  have p98 := p54.scale 2
  have p99 := p98.add p97 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p101 := p100.mul p3
  have p102 := p101.mul p15
  have p103 := p1.mul p102
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p105 := p104.mul p3
  have p106 := p103.mul p105
  have p107 := p105.mul p105
  have p108 := p0.scale 0x2540be400
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.sub p17 (by decide +kernel)
  have p112 := p27.mul p15
  have p113 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p115 := p114.mul p15
  have p116 := p113.scale 0x13880
  have p117 := p116.lift 2
  have p118 := p117.add p115 (by decide +kernel)
  have p119 := p112.mul p118
  have p120 := p111.scale 0x1e8480
  have p121 := p120.lift 0
  have p122 := p121.lift 2
  have p123 := p119.lift 1
  have p124 := p122.add p123 (by decide +kernel)
  have p125 := p107.mul p124
  have p126 := p106.scale 0x2e90edd000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p125 (by decide +kernel)
  have p131 := p130.mul p59
  have p132 := p101.mul p101
  have p133 := p132.mul p15
  have p134 := p133.mul p46
  have p135 := p131.lift 3
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p135.add p138 (by decide +kernel)
  have p140 := p99.mul p139
  have p141 := p95.scale 0x5d21dba000
  have p142 := p140.lift 0
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p145 := p144.mul p3
  have p146 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p147 := p146.scale 0x1388
  have p148 := p147.lift 3
  have p149 := p148.add p34 (by decide +kernel)
  have p150 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p151 := p150.mul p46
  have p152 := p149.scale 0x1d1a94a2000
  have p153 := p152.lift 0
  have p154 := p153.lift 2
  have p155 := p154.lift 2
  have p156 := p155.add p151 (by decide +kernel)
  have p157 := p27.mul p156
  have p158 := p145.mul p157
  have p159 := p158.mul p34
  have p160 := p143.lift 3
  have p161 := p159.scale 0x77359400
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p160.sub p164 (by decide +kernel)
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p167 := p166.mul p3
  have p168 := p54.mul p167
  have p169 := p15.lift 0
  have p170 := p27.lift 2
  have p171 := p169.add p170 (by decide +kernel)
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p173 := p30.scale 100
  have p174 := p173.add p172 (by decide +kernel)
  have p175 := p174.scale 1000
  have p176 := p175.lift 3
  have p177 := p176.add p34 (by decide +kernel)
  have p178 := p27.mul p177
  have p179 := p171.scale 0x186a0
  have p180 := p179.lift 3
  have p181 := p178.lift 2
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p1.mul p182
  have p184 := p183.mul p59
  have p185 := p178.mul p177
  have p186 := p27.mul p174
  have p187 := p186.scale 0x5f5e100
  have p188 := p187.lift 3
  have p189 := p188.lift 3
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p190.scale 20
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p46.lift 3
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := p167.mul p195
  have p197 := p184.scale 20
  have p198 := p197.lift 3
  have p199 := p196.lift 1
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p168.mul p200
  have p202 := p201.scale 0x4a817c800
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p165.add p205 (by decide +kernel)
  have p207 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p208 := p207.mul p3
  have p209 := p54.mul p208
  have p210 := p52.mul p59
  have p211 := p210.lift 4
  have p212 := p11.scale 0x2540be400
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p1.mul p216
  have p218 := p27.mul p17
  have p219 := p52.scale 0x2540be400
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.add p218 (by decide +kernel)
  have p223 := p222.mul p208
  have p224 := p217.scale 0x186a0
  have p225 := p223.lift 4
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p209.mul p226
  have p228 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p229 := p228.mul p3
  have p230 := p62.mul p229
  have p231 := p17.mul p96
  have p232 := p52.scale 0x30d40
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p231.lift 0
  have p236 := p234.sub p235 (by decide +kernel)
  have p237 := p236.lift 4
  have p238 := p11.scale 0x30d40
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 2
  have p242 := p237.sub p241 (by decide +kernel)
  have p243 := p230.mul p242
  have p244 := p243.scale 0x12a05f200
  have p245 := p227.add p244 (by decide +kernel)
  have p246 := p1.mul p54
  have p247 := p246.mul p208
  have p248 := p247.add p230 (by decide +kernel)
  have p249 := p124.lift 4
  have p250 := p11.scale 0x2e90edd000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p249.sub p254 (by decide +kernel)
  have p256 := p105.mul p255
  have p257 := p102.scale 0x2e90edd000
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.add p256 (by decide +kernel)
  have p263 := p248.mul p262
  have p264 := p245.scale 20
  have p265 := p264.lift 2
  have p266 := p265.add p263 (by decide +kernel)
  have p267 := p17.mul p266
  have p268 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p269 := p268.mul p3
  have p270 := p269.mul p11
  have p271 := p111.sub p49 (by decide +kernel)
  have p272 := p1.mul p119
  have p273 := p271.scale 0x1e8480
  have p274 := p273.lift 0
  have p275 := p274.lift 2
  have p276 := p272.lift 1
  have p277 := p275.add p276 (by decide +kernel)
  have p278 := p277.lift 4
  have p279 := p278.sub p254 (by decide +kernel)
  have p280 := p270.mul p279
  have p281 := p267.lift 4
  have p282 := p280.scale 0x38d7ea4c68000
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p281.add p284 (by decide +kernel)
  have p286 := p1.mul p17
  have p287 := p286.mul p167
  have p288 := p287.mul p54
  have p289 := p288.mul p208
  have p290 := p289.mul p182
  have p291 := p285.lift 3
  have p292 := p290.scale 0x1e8480
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p291.add p296 (by decide +kernel)
  have p298 := p206.lift 4
  have p299 := p298.lift 4
  have p300 := p297.scale 2
  have p301 := p300.lift 0
  have p302 := p301.lift 3
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p25.mul p303
  have p305 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p306 := p305.mul p3
  have p307 := p6.sub p306 (by decide +kernel)
  have p308 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p309 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p310 := p309.mul p3
  have p311 := p82.mul p310
  have p312 := p308.scale 0x186a0
  have p313 := p312.add p311 (by decide +kernel)
  have p314 := p307.mul p313
  have p315 := p314.mul p25
  have p316 := p306.mul p21
  have p317 := p316.scale 0x2540be400
  have p318 := p315.add p317 (by decide +kernel)
  have p319 := p17.mul p318
  have p320 := p319.scale 0x8e1bc9bf040000
  have p321 := p320.lift 0
  have p322 := p321.lift 0
  have p323 := p322.lift 1
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 3
  have p327 := p326.lift 3
  have p328 := p327.lift 4
  have p329 := p328.lift 4
  have p330 := p304.sub p329 (by decide +kernel)
  refine p330.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar1On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))
  let a49 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a82 := FastWord.const 0x61a7
  let a95 := ((((((((FastWord.const 31).times a27).times a15).times a46).times (FastWord.const 50)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a82.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60)
  let a96 := FastWord.const 1
  let a101 := (FastWord.const gW).times a3
  let a102 := a101.times a15
  let a105 := (FastWord.const gV).times a3
  let a111 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a119 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a124 := (((a111.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a119.bump b 15)
  let a145 := (FastWord.const gM).times a3
  let a157 := a27.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46))
  let a165 := (((a95.times (FastWord.const 0x5d21dba000)).minus ((((a54.times (FastWord.const 2)).plus (a62.times a96)).times ((((((((((a1.times a102).times a105).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a105.times a105).times a124)).times a59).bump b 60).plus ((((((a101.times a101).times a15).times a46).times (FastWord.const 0x186a0)).bump b 15).bump b 15))).bump b 1)).bump b 60).minus ((((((a145.times a157).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 15).bump b 3)
  let a167 := (FastWord.const gU).times a3
  let a174 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a177 := ((a174.times (FastWord.const 1000)).bump b 60).plus a34
  let a178 := a27.times a177
  let a182 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a178.bump b 3)
  let a208 := (FastWord.const rX).times a3
  let a229 := (FastWord.const rY).times a3
  let a230 := a62.times a229
  let a245 := ((a54.times a208).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a52.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a208).bump b 240))).plus ((a230.times ((((((a52.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a96).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a246 := a1.times a54
  let a254 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a285 := ((a17.times (((a245.times (FastWord.const 20)).bump b 3).plus (((a246.times a208).plus a230).times ((((((a102.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a105.times ((a124.bump b 240).minus a254)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a111.minus a49).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a119).bump b 15)).bump b 240).minus a254)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a286 := a1.times a17
  let a303 := (((a165.plus ((((((a54.times a167).times (((((a1.times a182).times a59).times (FastWord.const 20)).bump b 60).minus ((a167.times ((((((a178.times a177).minus ((((a27.times a174).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).times (FastWord.const 20)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 0x4a817c800)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a285.bump b 60).plus (((((((((a286.times a167).times a54).times a208).times a182).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a344 := ((((a10.plus a145).times a157).bump b 15).minus (((((a54.times a27).times (((((a1.times a59).bump b 60).plus (((a34.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus ((a286.times a208).bump b 60))).times (FastWord.const 200)).bump b 1).bump b 3)).minus ((((a62.times ((((((a59.bump b 1).minus (((a52.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a96).times (FastWord.const 0xc350)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus (((a17.times a229).bump b 1).bump b 60))).times (FastWord.const 0x1312d00)).bump b 1).bump b 3)
  let a362 := (FastWord.const rP).times a3
  let a389 := ((((((((a17.times ((((a6.minus a362).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a82.times ((FastWord.const rO).times a3)))).times a25).plus ((a362.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 200)).bump b 1).bump b 1).bump b 3).bump b 60).bump b 60).plus ((((((a362.times a10).times a17).times a157).times a34).bump b 15).bump b 240)).times (FastWord.const 0xb5e620f48000)
  FastWord.pass b 960 ((a25.times (a303.plus (((((((a344.minus (((((((a246.times a167).times a178).times (FastWord.const 0x1312d00)).bump b 1).bump b 15).bump b 3).bump b 3)).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 3).bump b 240).bump b 240))).minus ((((a389.bump b 15).bump b 3).bump b 240).bump b 240))

def soar1 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar1On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 5
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 0x2e90edd000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 0x186a0
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 0x186a0
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 0x2540be400
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 0x56bc75e2d63100000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 50
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p83 := p82.mul p17
  have p84 := p15.scale 0x2540be400
  have p85 := p84.lift 1
  have p86 := p85.sub p83 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.scale 0x2540be400
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 3
  have p95 := p80.sub p94 (by decide +kernel)
  have p96 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p97 := p62.mul p96
  have p98 := p54.scale 2
  have p99 := p98.add p97 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p101 := p100.mul p3
  have p102 := p101.mul p15
  have p103 := p1.mul p102
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p105 := p104.mul p3
  have p106 := p103.mul p105
  have p107 := p105.mul p105
  have p108 := p0.scale 0x2540be400
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.sub p17 (by decide +kernel)
  have p112 := p27.mul p15
  have p113 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p115 := p114.mul p15
  have p116 := p113.scale 0x13880
  have p117 := p116.lift 2
  have p118 := p117.add p115 (by decide +kernel)
  have p119 := p112.mul p118
  have p120 := p111.scale 0x1e8480
  have p121 := p120.lift 0
  have p122 := p121.lift 2
  have p123 := p119.lift 1
  have p124 := p122.add p123 (by decide +kernel)
  have p125 := p107.mul p124
  have p126 := p106.scale 0x2e90edd000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p125 (by decide +kernel)
  have p131 := p130.mul p59
  have p132 := p101.mul p101
  have p133 := p132.mul p15
  have p134 := p133.mul p46
  have p135 := p131.lift 3
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p135.add p138 (by decide +kernel)
  have p140 := p99.mul p139
  have p141 := p95.scale 0x5d21dba000
  have p142 := p140.lift 0
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p145 := p144.mul p3
  have p146 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p147 := p146.scale 0x1388
  have p148 := p147.lift 3
  have p149 := p148.add p34 (by decide +kernel)
  have p150 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p151 := p150.mul p46
  have p152 := p149.scale 0x1d1a94a2000
  have p153 := p152.lift 0
  have p154 := p153.lift 2
  have p155 := p154.lift 2
  have p156 := p155.add p151 (by decide +kernel)
  have p157 := p27.mul p156
  have p158 := p145.mul p157
  have p159 := p158.mul p34
  have p160 := p143.lift 3
  have p161 := p159.scale 0x77359400
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p160.sub p164 (by decide +kernel)
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p167 := p166.mul p3
  have p168 := p54.mul p167
  have p169 := p15.lift 0
  have p170 := p27.lift 2
  have p171 := p169.add p170 (by decide +kernel)
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p173 := p30.scale 100
  have p174 := p173.add p172 (by decide +kernel)
  have p175 := p174.scale 1000
  have p176 := p175.lift 3
  have p177 := p176.add p34 (by decide +kernel)
  have p178 := p27.mul p177
  have p179 := p171.scale 0x186a0
  have p180 := p179.lift 3
  have p181 := p178.lift 2
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p1.mul p182
  have p184 := p183.mul p59
  have p185 := p178.mul p177
  have p186 := p27.mul p174
  have p187 := p186.scale 0x5f5e100
  have p188 := p187.lift 3
  have p189 := p188.lift 3
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p190.scale 20
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p46.lift 3
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := p167.mul p195
  have p197 := p184.scale 20
  have p198 := p197.lift 3
  have p199 := p196.lift 1
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p168.mul p200
  have p202 := p201.scale 0x4a817c800
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p165.add p205 (by decide +kernel)
  have p207 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p208 := p207.mul p3
  have p209 := p54.mul p208
  have p210 := p52.mul p59
  have p211 := p210.lift 4
  have p212 := p11.scale 0x2540be400
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p1.mul p216
  have p218 := p27.mul p17
  have p219 := p52.scale 0x2540be400
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.add p218 (by decide +kernel)
  have p223 := p222.mul p208
  have p224 := p217.scale 0x186a0
  have p225 := p223.lift 4
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p209.mul p226
  have p228 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p229 := p228.mul p3
  have p230 := p62.mul p229
  have p231 := p17.mul p96
  have p232 := p52.scale 0x30d40
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p231.lift 0
  have p236 := p234.sub p235 (by decide +kernel)
  have p237 := p236.lift 4
  have p238 := p11.scale 0x30d40
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 2
  have p242 := p237.sub p241 (by decide +kernel)
  have p243 := p230.mul p242
  have p244 := p243.scale 0x12a05f200
  have p245 := p227.add p244 (by decide +kernel)
  have p246 := p1.mul p54
  have p247 := p246.mul p208
  have p248 := p247.add p230 (by decide +kernel)
  have p249 := p124.lift 4
  have p250 := p11.scale 0x2e90edd000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p249.sub p254 (by decide +kernel)
  have p256 := p105.mul p255
  have p257 := p102.scale 0x2e90edd000
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.add p256 (by decide +kernel)
  have p263 := p248.mul p262
  have p264 := p245.scale 20
  have p265 := p264.lift 2
  have p266 := p265.add p263 (by decide +kernel)
  have p267 := p17.mul p266
  have p268 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p269 := p268.mul p3
  have p270 := p269.mul p11
  have p271 := p111.sub p49 (by decide +kernel)
  have p272 := p1.mul p119
  have p273 := p271.scale 0x1e8480
  have p274 := p273.lift 0
  have p275 := p274.lift 2
  have p276 := p272.lift 1
  have p277 := p275.add p276 (by decide +kernel)
  have p278 := p277.lift 4
  have p279 := p278.sub p254 (by decide +kernel)
  have p280 := p270.mul p279
  have p281 := p267.lift 4
  have p282 := p280.scale 0x38d7ea4c68000
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p281.add p284 (by decide +kernel)
  have p286 := p1.mul p17
  have p287 := p286.mul p167
  have p288 := p287.mul p54
  have p289 := p288.mul p208
  have p290 := p289.mul p182
  have p291 := p285.lift 3
  have p292 := p290.scale 0x1e8480
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p291.add p296 (by decide +kernel)
  have p298 := p206.lift 4
  have p299 := p298.lift 4
  have p300 := p297.scale 2
  have p301 := p300.lift 0
  have p302 := p301.lift 3
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p10.add p145 (by decide +kernel)
  have p305 := p304.mul p157
  have p306 := p54.mul p27
  have p307 := p1.mul p59
  have p308 := p307.lift 3
  have p309 := p34.scale 0x186a0
  have p310 := p309.lift 1
  have p311 := p310.lift 2
  have p312 := p308.add p311 (by decide +kernel)
  have p313 := p286.mul p208
  have p314 := p312.scale 0x186a0
  have p315 := p313.lift 3
  have p316 := p314.add p315 (by decide +kernel)
  have p317 := p306.mul p316
  have p318 := p305.lift 1
  have p319 := p317.scale 200
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.sub p321 (by decide +kernel)
  have p323 := p59.lift 0
  have p324 := p52.scale 0x186a0
  have p325 := p324.lift 1
  have p326 := p325.lift 2
  have p327 := p323.sub p326 (by decide +kernel)
  have p328 := p34.mul p96
  have p329 := p327.lift 3
  have p330 := p328.scale 0xc350
  have p331 := p330.lift 0
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p329.add p333 (by decide +kernel)
  have p335 := p17.mul p229
  have p336 := p334.scale 0x186a0
  have p337 := p335.lift 0
  have p338 := p337.lift 3
  have p339 := p336.add p338 (by decide +kernel)
  have p340 := p62.mul p339
  have p341 := p340.scale 0x1312d00
  have p342 := p341.lift 0
  have p343 := p342.lift 2
  have p344 := p322.sub p343 (by decide +kernel)
  have p345 := p246.mul p167
  have p346 := p345.mul p178
  have p347 := p346.scale 0x1312d00
  have p348 := p347.lift 0
  have p349 := p348.lift 1
  have p350 := p349.lift 2
  have p351 := p350.lift 2
  have p352 := p344.sub p351 (by decide +kernel)
  have p353 := p352.mul p34
  have p354 := p353.scale 0x77359400
  have p355 := p354.lift 1
  have p356 := p355.lift 2
  have p357 := p356.lift 4
  have p358 := p357.lift 4
  have p359 := p303.add p358 (by decide +kernel)
  have p360 := p25.mul p359
  have p361 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p362 := p361.mul p3
  have p363 := p6.sub p362 (by decide +kernel)
  have p364 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p365 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p366 := p365.mul p3
  have p367 := p82.mul p366
  have p368 := p364.scale 0x186a0
  have p369 := p368.add p367 (by decide +kernel)
  have p370 := p363.mul p369
  have p371 := p370.mul p25
  have p372 := p362.mul p21
  have p373 := p372.scale 0x2540be400
  have p374 := p371.add p373 (by decide +kernel)
  have p375 := p17.mul p374
  have p376 := p362.mul p10
  have p377 := p376.mul p17
  have p378 := p377.mul p157
  have p379 := p378.mul p34
  have p380 := p375.scale 200
  have p381 := p380.lift 0
  have p382 := p381.lift 0
  have p383 := p382.lift 2
  have p384 := p383.lift 3
  have p385 := p384.lift 3
  have p386 := p379.lift 1
  have p387 := p386.lift 4
  have p388 := p385.add p387 (by decide +kernel)
  have p389 := p388.scale 0xb5e620f48000
  have p390 := p389.lift 1
  have p391 := p390.lift 2
  have p392 := p391.lift 4
  have p393 := p392.lift 4
  have p394 := p360.sub p393 (by decide +kernel)
  refine p394.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar2On (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a31 := FastWord.aff b 60 A3.1 A3.2
  let a36 := FastWord.const capB
  let a58 := a29.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a31).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times (a15.times (((((a36.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a29.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a31).bump b 3)))))))
  let a61 := (FastWord.const gS).times a3
  let a63 := (FastWord.const rX).times a3
  let a85 := FastWord.const 1
  let a96 := (((((FastWord.const gM).times a3).plus a4).times a58).minus ((((((a61.times a63).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a31.bump b 3))).times (FastWord.const 0x1312d00)).bump b 1).bump b 3)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a31.times a85).bump b 1).bump b 3))).times (FastWord.const 0xe8d4a51000)).bump b 1).bump b 3)
  let a117 := (FastWord.const rP).times a3
  let a131 := ((a25.times (a96.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a61).times a63).times (a29.times (((((a36.times (FastWord.const 100)).plus (FastWord.const 9)).times (FastWord.const 1000)).bump b 60).plus a31))).times (FastWord.const 200)).bump b 1).bump b 3).bump b 3))).times (FastWord.const 0x30d40)).plus (((((a6.minus a117).times ((a85.times (FastWord.const 0x186a0)).plus (a85.times ((FastWord.const rO).times a3)))).times a25).plus ((a117.times a21).times (FastWord.const 0x30d40))).times a58)
  FastWord.pass b 960 a131

def soar2 (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  soar2On gY rJ rT gM capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 0x186a0 (soar2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p38 := p37.mul p15
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 5
  have p42 := p41.lift 3
  have p43 := p40.lift 2
  have p44 := p42.add p43 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p36.scale 0x2e90edd000
  have p47 := p46.lift 0
  have p48 := p47.lift 2
  have p49 := p48.lift 3
  have p50 := p49.add p45 (by decide +kernel)
  have p51 := p15.mul p50
  have p52 := p35.mul p51
  have p53 := p34.scale 0x1d1a94a2000
  have p54 := p53.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p56.add p52 (by decide +kernel)
  have p58 := p29.mul p57
  have p59 := p28.mul p58
  have p60 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p61 := p60.mul p3
  have p62 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p63 := p62.mul p3
  have p64 := p61.mul p63
  have p65 := p64.mul p29
  have p66 := p6.lift 2
  have p67 := p66.add p15 (by decide +kernel)
  have p68 := p1.mul p67
  have p69 := p68.lift 3
  have p70 := p31.lift 2
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p65.mul p71
  have p73 := p72.scale 0x1312d00
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p59.sub p75 (by decide +kernel)
  have p77 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p78 := p77.mul p3
  have p79 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p80 := p79.mul p3
  have p81 := p78.mul p80
  have p82 := p15.lift 0
  have p83 := p29.lift 2
  have p84 := p82.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p86 := p31.mul p85
  have p87 := p84.scale 2
  have p88 := p87.lift 3
  have p89 := p86.lift 0
  have p90 := p89.lift 2
  have p91 := p88.add p90 (by decide +kernel)
  have p92 := p81.mul p91
  have p93 := p92.scale 0xe8d4a51000
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p76.sub p95 (by decide +kernel)
  have p97 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p98 := p97.mul p3
  have p99 := p1.mul p98
  have p100 := p99.mul p61
  have p101 := p100.mul p63
  have p102 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p103 := p36.scale 100
  have p104 := p103.add p102 (by decide +kernel)
  have p105 := p104.scale 1000
  have p106 := p105.lift 3
  have p107 := p106.add p31 (by decide +kernel)
  have p108 := p29.mul p107
  have p109 := p101.mul p108
  have p110 := p109.scale 200
  have p111 := p110.lift 0
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p96.sub p113 (by decide +kernel)
  have p115 := p25.mul p114
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p117 := p116.mul p3
  have p118 := p6.sub p117 (by decide +kernel)
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p120 := p119.mul p3
  have p121 := p85.mul p120
  have p122 := p85.scale 0x186a0
  have p123 := p122.add p121 (by decide +kernel)
  have p124 := p118.mul p123
  have p125 := p124.mul p25
  have p126 := p117.mul p21
  have p127 := p126.scale 0x30d40
  have p128 := p125.add p127 (by decide +kernel)
  have p129 := p128.mul p58
  have p130 := p115.scale 0x30d40
  have p131 := p130.add p129 (by decide +kernel)
  refine p131.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar3On (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := (FastWord.const gS).times a3
  let a31 := (FastWord.const gB).times a3
  let a32 := FastWord.const 1
  let a37 := (FastWord.const gW).times a3
  let a49 := (FastWord.const rX).times a3
  let a71 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 0x77359400)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 0x3d090)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a93 := (((((((((((FastWord.const gH).times a3).times (FastWord.const 0x71afd498d0000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (a31.times a32)).times a37).times a37).times a15)).plus (((((a1.times ((FastWord.const gU).times a3)).times a29).times a49).times (FastWord.const 0x30d40)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a71.times a4).times (FastWord.const 2))).minus (((((((((a1.times a29).times a49).plus (a31.times ((FastWord.const rY).times a3))).times ((FastWord.const gV).times a3)).times (FastWord.const 0xf4240)).bump b 1).bump b 3).bump b 3).bump b 60)
  let a109 := (FastWord.const rP).times a3
  let a125 := ((a25.times (((a17.times a93).bump b 240).minus ((((((((((FastWord.const rI).times a3).times a11).times (FastWord.const 0x3635c9adc5dea00000)).bump b 1).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60))).times (FastWord.const 0x186a0)).plus (((((((a6.minus a109).times ((a32.times (FastWord.const 0x186a0)).plus (a32.times ((FastWord.const rO).times a3)))).times a25).plus ((a109.times a21).times (FastWord.const 0x30d40))).times a71).times a17).bump b 240)
  FastWord.pass b 960 a125

def soar3 (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar3On gY rJ rT gH gS gB gW gU rX rY gV rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (soar3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p49 := p48.mul p3
  have p50 := p47.mul p49
  have p51 := p50.scale 0x30d40
  have p52 := p51.lift 2
  have p53 := p43.add p52 (by decide +kernel)
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p55 := hr 0
  have p56 := p54.mul p55
  have p57 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p58 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p59 := hr 3
  have p60 := p58.mul p59
  have p61 := p57.scale 0x3d090
  have p62 := p61.lift 3
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p63.mul p15
  have p65 := p64.mul p15
  have p66 := p56.scale 0x77359400
  have p67 := p66.lift 2
  have p68 := p67.lift 2
  have p69 := p68.lift 3
  have p70 := p65.lift 0
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p71.mul p4
  have p73 := p53.scale 5
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p75.lift 3
  have p77 := p72.scale 2
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := p1.mul p29
  have p80 := p79.mul p49
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p82 := p81.mul p3
  have p83 := p31.mul p82
  have p84 := p80.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p86 := p85.mul p3
  have p87 := p84.mul p86
  have p88 := p87.scale 0xf4240
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.lift 2
  have p92 := p91.lift 3
  have p93 := p78.sub p92 (by decide +kernel)
  have p94 := p17.mul p93
  have p95 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p96 := p95.mul p3
  have p97 := p96.mul p11
  have p98 := p94.lift 4
  have p99 := p97.scale 0x3635c9adc5dea00000
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.lift 3
  have p106 := p98.sub p105 (by decide +kernel)
  have p107 := p25.mul p106
  have p108 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p109 := p108.mul p3
  have p110 := p6.sub p109 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p112 := p111.mul p3
  have p113 := p32.mul p112
  have p114 := p32.scale 0x186a0
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := p110.mul p115
  have p117 := p116.mul p25
  have p118 := p109.mul p21
  have p119 := p118.scale 0x30d40
  have p120 := p117.add p119 (by decide +kernel)
  have p121 := p120.mul p71
  have p122 := p121.mul p17
  have p123 := p107.scale 0x186a0
  have p124 := p122.lift 4
  have p125 := p123.add p124 (by decide +kernel)
  refine p125.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar4On (gY rJ rT gH gS gB gW gU rI rP : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a10 := (a6.plus (a1.times ((FastWord.const gY).times a3))).plus ((FastWord.const rJ).times a3)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a29 := (FastWord.const gS).times a3
  let a37 := (FastWord.const gW).times a3
  let a68 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 0x77359400)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 0x3d090)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a75 := ((((((((((FastWord.const gH).times a3).times (FastWord.const 0x71afd498d0000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (((FastWord.const gB).times a3).times (FastWord.const 1))).times a37).times a37).times a15)).plus ((((a1.times ((FastWord.const gU).times a3)).times a29).times (FastWord.const 0x4a817c800)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a68.times a10).times (FastWord.const 2))
  let a92 := ((((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus ((((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11))).times (a75.minus (((((((FastWord.const rI).times a3).times (FastWord.const 0x2386f26fc10000)).bump b 1).bump b 3).bump b 3).bump b 60))).minus (((((((FastWord.const rP).times a3).times a10).times a17).times a68).times (FastWord.const 0x30d40)).bump b 240)
  FastWord.pass b 960 a92

def soar4 (gY rJ rT gH gS gB gW gU rI rP : ℕ) (B : Block 5) : Bool :=
  soar4On gY rJ rT gH gS gB gW gU rI rP (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 0x186a0 (soar4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := p47.scale 0x4a817c800
  have p49 := p48.lift 2
  have p50 := p43.add p49 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p52 := hr 0
  have p53 := p51.mul p52
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p55 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p56 := hr 3
  have p57 := p55.mul p56
  have p58 := p54.scale 0x3d090
  have p59 := p58.lift 3
  have p60 := p59.sub p57 (by decide +kernel)
  have p61 := p60.mul p15
  have p62 := p61.mul p15
  have p63 := p53.scale 0x77359400
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.lift 0
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p68.mul p10
  have p70 := p50.scale 5
  have p71 := p70.lift 0
  have p72 := p71.lift 2
  have p73 := p72.lift 3
  have p74 := p69.scale 2
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2386f26fc10000
  have p79 := p78.lift 0
  have p80 := p79.lift 2
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p75.sub p82 (by decide +kernel)
  have p84 := p25.mul p83
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p86 := p85.mul p3
  have p87 := p86.mul p10
  have p88 := p87.mul p17
  have p89 := p88.mul p68
  have p90 := p89.scale 0x30d40
  have p91 := p90.lift 4
  have p92 := p84.sub p91 (by decide +kernel)
  refine p92.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar5On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 0x186a0)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))
  let a64 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a98 := FastWord.const 0x61a7
  let a111 := (((((((((FastWord.const 31).times a27).times a15).times a61).times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a98.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 60).bump b 60)
  let a112 := FastWord.const 1
  let a117 := (FastWord.const gW).times a3
  let a118 := a117.times a15
  let a121 := (FastWord.const gV).times a3
  let a127 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a135 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a140 := (((a127.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a135.bump b 15)
  let a163 := ((a111.times (FastWord.const 0x5d21dba000)).bump b 3).minus ((((a69.times (FastWord.const 2)).plus (a77.times a112)).times (((((((((((a1.times a118).times a121).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a121.times a121).times a140)).times a74).bump b 60).bump b 60).plus ((((((((a117.times a117).times a15).times a61).times (FastWord.const 0x1e8480)).bump b 15).bump b 15).bump b 3).bump b 3))).bump b 1)
  let a213 := ((((((FastWord.const gH).times a3).times ((((a61.times (FastWord.const 20)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))).bump b 60))).times (FastWord.const 0xad78ebc5ac6200000)).bump b 1).bump b 15).bump b 15
  let a218 := (FastWord.const gU).times a3
  let a225 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a226 := a27.times a225
  let a230 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a226.bump b 3)
  let a252 := (((a163.bump b 60).minus ((((((((((FastWord.const gM).times a3).times (a27.times ((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61)))).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).minus ((a213.bump b 3).bump b 60)).plus (((((((a69.times a218).times ((((a1.times a230).times a74).bump b 60).minus ((((a218.times (((a226.times a225).minus ((((a27.times a52).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 0x5d21dba000)).bump b 1).bump b 15).bump b 3).bump b 60)
  let a254 := (FastWord.const rX).times a3
  let a276 := a77.times ((FastWord.const rY).times a3)
  let a291 := ((a69.times a254).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a67.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a254).bump b 240))).plus ((a276.times ((((((a67.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a112).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a300 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a331 := ((a17.times (((a291.times (FastWord.const 20)).bump b 3).plus ((((a1.times a69).times a254).plus a276).times ((((((a118.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a121.times ((a140.bump b 240).minus a300)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a127.minus a64).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a135).bump b 15)).bump b 240).minus a300)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a353 := (FastWord.const rP).times a3
  let a378 := (a25.times (((a252.bump b 240).bump b 240).plus ((((((a331.bump b 60).plus ((((((((((a1.times a17).times a218).times a69).times a254).times a230).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60).bump b 60))).minus ((((((((((((a17.times ((((a6.minus a353).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a98.times ((FastWord.const rO).times a3)))).times a25).plus ((a353.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 0x8e1bc9bf040000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 60).bump b 240).bump b 240)
  FastWord.pass b 960 a378

def soar5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar5On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p190 := p189.mul p15
  have p191 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p192 := p191.mul p34
  have p193 := p190.scale 5
  have p194 := p193.lift 3
  have p195 := p192.lift 2
  have p196 := p194.add p195 (by decide +kernel)
  have p197 := p27.mul p196
  have p198 := p42.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 2
  have p201 := p200.lift 3
  have p202 := p201.add p197 (by decide +kernel)
  have p203 := p15.mul p202
  have p204 := p61.scale 20
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p203.lift 3
  have p208 := p206.sub p207 (by decide +kernel)
  have p209 := p188.mul p208
  have p210 := p209.scale 0xad78ebc5ac6200000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 3
  have p216 := p186.sub p215 (by decide +kernel)
  have p217 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p218 := p217.mul p3
  have p219 := p69.mul p218
  have p220 := p15.lift 0
  have p221 := p27.lift 2
  have p222 := p220.add p221 (by decide +kernel)
  have p223 := p52.scale 1000
  have p224 := p223.lift 3
  have p225 := p224.add p34 (by decide +kernel)
  have p226 := p27.mul p225
  have p227 := p222.scale 0x186a0
  have p228 := p227.lift 3
  have p229 := p226.lift 2
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p1.mul p230
  have p232 := p231.mul p74
  have p233 := p226.mul p225
  have p234 := p27.mul p52
  have p235 := p234.scale 0x5f5e100
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p233.sub p237 (by decide +kernel)
  have p239 := p238.sub p61 (by decide +kernel)
  have p240 := p218.mul p239
  have p241 := p232.lift 3
  have p242 := p240.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p241.sub p244 (by decide +kernel)
  have p246 := p219.mul p245
  have p247 := p246.scale 0x5d21dba000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p216.add p251 (by decide +kernel)
  have p253 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p254 := p253.mul p3
  have p255 := p69.mul p254
  have p256 := p67.mul p74
  have p257 := p256.lift 4
  have p258 := p11.scale 0x2540be400
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.sub p261 (by decide +kernel)
  have p263 := p1.mul p262
  have p264 := p27.mul p17
  have p265 := p67.scale 0x2540be400
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p267.add p264 (by decide +kernel)
  have p269 := p268.mul p254
  have p270 := p263.scale 0x186a0
  have p271 := p269.lift 4
  have p272 := p270.sub p271 (by decide +kernel)
  have p273 := p255.mul p272
  have p274 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p275 := p274.mul p3
  have p276 := p77.mul p275
  have p277 := p17.mul p112
  have p278 := p67.scale 0x30d40
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p277.lift 0
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p11.scale 0x30d40
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p283.sub p287 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 0x12a05f200
  have p291 := p273.add p290 (by decide +kernel)
  have p292 := p1.mul p69
  have p293 := p292.mul p254
  have p294 := p293.add p276 (by decide +kernel)
  have p295 := p140.lift 4
  have p296 := p11.scale 0x2e90edd000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p295.sub p300 (by decide +kernel)
  have p302 := p121.mul p301
  have p303 := p118.scale 0x2e90edd000
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 2
  have p307 := p306.lift 4
  have p308 := p307.add p302 (by decide +kernel)
  have p309 := p294.mul p308
  have p310 := p291.scale 20
  have p311 := p310.lift 2
  have p312 := p311.add p309 (by decide +kernel)
  have p313 := p17.mul p312
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p315 := p314.mul p3
  have p316 := p315.mul p11
  have p317 := p127.sub p64 (by decide +kernel)
  have p318 := p1.mul p135
  have p319 := p317.scale 0x1e8480
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.lift 1
  have p323 := p321.add p322 (by decide +kernel)
  have p324 := p323.lift 4
  have p325 := p324.sub p300 (by decide +kernel)
  have p326 := p316.mul p325
  have p327 := p313.lift 4
  have p328 := p326.scale 0x38d7ea4c68000
  have p329 := p328.lift 1
  have p330 := p329.lift 2
  have p331 := p327.add p330 (by decide +kernel)
  have p332 := p1.mul p17
  have p333 := p332.mul p218
  have p334 := p333.mul p69
  have p335 := p334.mul p254
  have p336 := p335.mul p230
  have p337 := p331.lift 3
  have p338 := p336.scale 0x1e8480
  have p339 := p338.lift 1
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p337.add p342 (by decide +kernel)
  have p344 := p252.lift 4
  have p345 := p344.lift 4
  have p346 := p343.scale 2
  have p347 := p346.lift 0
  have p348 := p347.lift 3
  have p349 := p348.lift 3
  have p350 := p345.add p349 (by decide +kernel)
  have p351 := p25.mul p350
  have p352 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p353 := p352.mul p3
  have p354 := p6.sub p353 (by decide +kernel)
  have p355 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p356 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p357 := p356.mul p3
  have p358 := p98.mul p357
  have p359 := p355.scale 0x186a0
  have p360 := p359.add p358 (by decide +kernel)
  have p361 := p354.mul p360
  have p362 := p361.mul p25
  have p363 := p353.mul p21
  have p364 := p363.scale 0x2540be400
  have p365 := p362.add p364 (by decide +kernel)
  have p366 := p17.mul p365
  have p367 := p366.scale 0x8e1bc9bf040000
  have p368 := p367.lift 0
  have p369 := p368.lift 0
  have p370 := p369.lift 1
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 3
  have p374 := p373.lift 3
  have p375 := p374.lift 3
  have p376 := p375.lift 4
  have p377 := p376.lift 4
  have p378 := p351.sub p377 (by decide +kernel)
  refine p378.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar6On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 0x186a0)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))
  let a64 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a98 := FastWord.const 0x61a7
  let a111 := (((((((((FastWord.const 31).times a27).times a15).times a61).times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a98.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 60).bump b 60)
  let a112 := FastWord.const 1
  let a117 := (FastWord.const gW).times a3
  let a118 := a117.times a15
  let a121 := (FastWord.const gV).times a3
  let a127 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a135 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a140 := (((a127.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a135.bump b 15)
  let a163 := ((a111.times (FastWord.const 0x5d21dba000)).bump b 3).minus ((((a69.times (FastWord.const 2)).plus (a77.times a112)).times (((((((((((a1.times a118).times a121).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a121.times a121).times a140)).times a74).bump b 60).bump b 60).plus ((((((((a117.times a117).times a15).times a61).times (FastWord.const 0x1e8480)).bump b 15).bump b 15).bump b 3).bump b 3))).bump b 1)
  let a165 := (FastWord.const gM).times a3
  let a176 := a27.times ((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61))
  let a213 := ((((((FastWord.const gH).times a3).times ((((a61.times (FastWord.const 20)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))).bump b 60))).times (FastWord.const 0xad78ebc5ac6200000)).bump b 1).bump b 15).bump b 15
  let a218 := (FastWord.const gU).times a3
  let a225 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a226 := a27.times a225
  let a230 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a226.bump b 3)
  let a252 := (((a163.bump b 60).minus ((((((((a165.times a176).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).minus ((a213.bump b 3).bump b 60)).plus (((((((a69.times a218).times ((((a1.times a230).times a74).bump b 60).minus ((((a218.times (((a226.times a225).minus ((((a27.times a52).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 0x5d21dba000)).bump b 1).bump b 15).bump b 3).bump b 60)
  let a254 := (FastWord.const rX).times a3
  let a275 := (FastWord.const rY).times a3
  let a276 := a77.times a275
  let a291 := ((a69.times a254).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a67.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a254).bump b 240))).plus ((a276.times ((((((a67.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a112).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a292 := a1.times a69
  let a300 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a331 := ((a17.times (((a291.times (FastWord.const 20)).bump b 3).plus (((a292.times a254).plus a276).times ((((((a118.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a121.times ((a140.bump b 240).minus a300)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a127.minus a64).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a135).bump b 15)).bump b 240).minus a300)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a332 := a1.times a17
  let a392 := (((((a10.plus a165).times a176).bump b 15).bump b 3).minus (((((a69.times a27).times (((((a1.times a74).bump b 60).plus (((a34.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus ((a332.times a254).bump b 60))).times (FastWord.const 10)).bump b 1).bump b 60)).minus ((((a77.times ((((((a74.bump b 1).minus (((a67.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a112).times (FastWord.const 0xc350)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus (((a17.times a275).bump b 1).bump b 60))).times (FastWord.const 0xf4240)).bump b 1).bump b 60)
  let a408 := (((a252.bump b 240).bump b 240).plus ((((((a331.bump b 60).plus (((((((((a332.times a218).times a69).times a254).times a230).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60).bump b 60)).plus ((((((((a392.minus (((((((a292.times a218).times a226).times (FastWord.const 0xf4240)).bump b 1).bump b 15).bump b 3).bump b 60)).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 3).bump b 3).bump b 240).bump b 240)
  let a411 := (FastWord.const rP).times a3
  let a439 := ((((((((a17.times ((((a6.minus a411).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a98.times ((FastWord.const rO).times a3)))).times a25).plus ((a411.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 10)).bump b 1).bump b 1).bump b 60).bump b 60).bump b 60).plus (((((((a411.times a10).times a17).times a176).times a34).bump b 15).bump b 3).bump b 240)).times (FastWord.const 0xe35fa931a0000)
  FastWord.pass b 960 ((a25.times a408).minus (((((a439.bump b 15).bump b 3).bump b 3).bump b 240).bump b 240))

def soar6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar6On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p190 := p189.mul p15
  have p191 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p192 := p191.mul p34
  have p193 := p190.scale 5
  have p194 := p193.lift 3
  have p195 := p192.lift 2
  have p196 := p194.add p195 (by decide +kernel)
  have p197 := p27.mul p196
  have p198 := p42.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 2
  have p201 := p200.lift 3
  have p202 := p201.add p197 (by decide +kernel)
  have p203 := p15.mul p202
  have p204 := p61.scale 20
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p203.lift 3
  have p208 := p206.sub p207 (by decide +kernel)
  have p209 := p188.mul p208
  have p210 := p209.scale 0xad78ebc5ac6200000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 3
  have p216 := p186.sub p215 (by decide +kernel)
  have p217 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p218 := p217.mul p3
  have p219 := p69.mul p218
  have p220 := p15.lift 0
  have p221 := p27.lift 2
  have p222 := p220.add p221 (by decide +kernel)
  have p223 := p52.scale 1000
  have p224 := p223.lift 3
  have p225 := p224.add p34 (by decide +kernel)
  have p226 := p27.mul p225
  have p227 := p222.scale 0x186a0
  have p228 := p227.lift 3
  have p229 := p226.lift 2
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p1.mul p230
  have p232 := p231.mul p74
  have p233 := p226.mul p225
  have p234 := p27.mul p52
  have p235 := p234.scale 0x5f5e100
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p233.sub p237 (by decide +kernel)
  have p239 := p238.sub p61 (by decide +kernel)
  have p240 := p218.mul p239
  have p241 := p232.lift 3
  have p242 := p240.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p241.sub p244 (by decide +kernel)
  have p246 := p219.mul p245
  have p247 := p246.scale 0x5d21dba000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p216.add p251 (by decide +kernel)
  have p253 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p254 := p253.mul p3
  have p255 := p69.mul p254
  have p256 := p67.mul p74
  have p257 := p256.lift 4
  have p258 := p11.scale 0x2540be400
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.sub p261 (by decide +kernel)
  have p263 := p1.mul p262
  have p264 := p27.mul p17
  have p265 := p67.scale 0x2540be400
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p267.add p264 (by decide +kernel)
  have p269 := p268.mul p254
  have p270 := p263.scale 0x186a0
  have p271 := p269.lift 4
  have p272 := p270.sub p271 (by decide +kernel)
  have p273 := p255.mul p272
  have p274 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p275 := p274.mul p3
  have p276 := p77.mul p275
  have p277 := p17.mul p112
  have p278 := p67.scale 0x30d40
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p277.lift 0
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p11.scale 0x30d40
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p283.sub p287 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 0x12a05f200
  have p291 := p273.add p290 (by decide +kernel)
  have p292 := p1.mul p69
  have p293 := p292.mul p254
  have p294 := p293.add p276 (by decide +kernel)
  have p295 := p140.lift 4
  have p296 := p11.scale 0x2e90edd000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p295.sub p300 (by decide +kernel)
  have p302 := p121.mul p301
  have p303 := p118.scale 0x2e90edd000
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 2
  have p307 := p306.lift 4
  have p308 := p307.add p302 (by decide +kernel)
  have p309 := p294.mul p308
  have p310 := p291.scale 20
  have p311 := p310.lift 2
  have p312 := p311.add p309 (by decide +kernel)
  have p313 := p17.mul p312
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p315 := p314.mul p3
  have p316 := p315.mul p11
  have p317 := p127.sub p64 (by decide +kernel)
  have p318 := p1.mul p135
  have p319 := p317.scale 0x1e8480
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.lift 1
  have p323 := p321.add p322 (by decide +kernel)
  have p324 := p323.lift 4
  have p325 := p324.sub p300 (by decide +kernel)
  have p326 := p316.mul p325
  have p327 := p313.lift 4
  have p328 := p326.scale 0x38d7ea4c68000
  have p329 := p328.lift 1
  have p330 := p329.lift 2
  have p331 := p327.add p330 (by decide +kernel)
  have p332 := p1.mul p17
  have p333 := p332.mul p218
  have p334 := p333.mul p69
  have p335 := p334.mul p254
  have p336 := p335.mul p230
  have p337 := p331.lift 3
  have p338 := p336.scale 0x1e8480
  have p339 := p338.lift 1
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p337.add p342 (by decide +kernel)
  have p344 := p252.lift 4
  have p345 := p344.lift 4
  have p346 := p343.scale 2
  have p347 := p346.lift 0
  have p348 := p347.lift 3
  have p349 := p348.lift 3
  have p350 := p345.add p349 (by decide +kernel)
  have p351 := p10.add p165 (by decide +kernel)
  have p352 := p351.mul p176
  have p353 := p69.mul p27
  have p354 := p1.mul p74
  have p355 := p354.lift 3
  have p356 := p34.scale 0x186a0
  have p357 := p356.lift 1
  have p358 := p357.lift 2
  have p359 := p355.add p358 (by decide +kernel)
  have p360 := p332.mul p254
  have p361 := p359.scale 0x186a0
  have p362 := p360.lift 3
  have p363 := p361.add p362 (by decide +kernel)
  have p364 := p353.mul p363
  have p365 := p352.lift 1
  have p366 := p365.lift 2
  have p367 := p364.scale 10
  have p368 := p367.lift 0
  have p369 := p368.lift 3
  have p370 := p366.sub p369 (by decide +kernel)
  have p371 := p74.lift 0
  have p372 := p67.scale 0x186a0
  have p373 := p372.lift 1
  have p374 := p373.lift 2
  have p375 := p371.sub p374 (by decide +kernel)
  have p376 := p34.mul p112
  have p377 := p375.lift 3
  have p378 := p376.scale 0xc350
  have p379 := p378.lift 0
  have p380 := p379.lift 1
  have p381 := p380.lift 2
  have p382 := p377.add p381 (by decide +kernel)
  have p383 := p17.mul p275
  have p384 := p382.scale 0x186a0
  have p385 := p383.lift 0
  have p386 := p385.lift 3
  have p387 := p384.add p386 (by decide +kernel)
  have p388 := p77.mul p387
  have p389 := p388.scale 0xf4240
  have p390 := p389.lift 0
  have p391 := p390.lift 3
  have p392 := p370.sub p391 (by decide +kernel)
  have p393 := p292.mul p218
  have p394 := p393.mul p226
  have p395 := p394.scale 0xf4240
  have p396 := p395.lift 0
  have p397 := p396.lift 1
  have p398 := p397.lift 2
  have p399 := p398.lift 3
  have p400 := p392.sub p399 (by decide +kernel)
  have p401 := p400.mul p34
  have p402 := p401.scale 0x9502f9000
  have p403 := p402.lift 1
  have p404 := p403.lift 2
  have p405 := p404.lift 2
  have p406 := p405.lift 4
  have p407 := p406.lift 4
  have p408 := p350.add p407 (by decide +kernel)
  have p409 := p25.mul p408
  have p410 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p411 := p410.mul p3
  have p412 := p6.sub p411 (by decide +kernel)
  have p413 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p414 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p415 := p414.mul p3
  have p416 := p98.mul p415
  have p417 := p413.scale 0x186a0
  have p418 := p417.add p416 (by decide +kernel)
  have p419 := p412.mul p418
  have p420 := p419.mul p25
  have p421 := p411.mul p21
  have p422 := p421.scale 0x2540be400
  have p423 := p420.add p422 (by decide +kernel)
  have p424 := p17.mul p423
  have p425 := p411.mul p10
  have p426 := p425.mul p17
  have p427 := p426.mul p176
  have p428 := p427.mul p34
  have p429 := p424.scale 10
  have p430 := p429.lift 0
  have p431 := p430.lift 0
  have p432 := p431.lift 3
  have p433 := p432.lift 3
  have p434 := p433.lift 3
  have p435 := p428.lift 1
  have p436 := p435.lift 2
  have p437 := p436.lift 4
  have p438 := p434.add p437 (by decide +kernel)
  have p439 := p438.scale 0xe35fa931a0000
  have p440 := p439.lift 1
  have p441 := p440.lift 2
  have p442 := p441.lift 2
  have p443 := p442.lift 4
  have p444 := p443.lift 4
  have p445 := p409.sub p444 (by decide +kernel)
  refine p445.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def soar7On (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := a0.times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a31 := FastWord.aff b 60 A3.1 A3.2
  let a36 := FastWord.const edgeB
  let a47 := FastWord.const capB
  let a51 := FastWord.const 9
  let a54 := (((a47.times (FastWord.const 0x186a0)).bump b 60).plus a31).plus ((a51.times (FastWord.const 1000)).bump b 60)
  let a57 := (a47.times (FastWord.const 100)).plus a51
  let a71 := (((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a31).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times (((((a36.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a31))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a36).times a29).times ((a54.times a54).minus (((a57.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))))
  let a72 := a29.times a71
  let a75 := (FastWord.const gS).times a3
  let a77 := (FastWord.const rX).times a3
  let a100 := FastWord.const 1
  let a111 := ((((((FastWord.const gM).times a3).plus a4).times a72).bump b 3).minus ((((((a75.times a77).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a31.bump b 3))).times (FastWord.const 0xf4240)).bump b 1).bump b 60)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a31.times a100).bump b 1).bump b 3))).times (FastWord.const 0xba43b7400)).bump b 1).bump b 60)
  let a129 := (FastWord.const rP).times a3
  let a144 := ((a25.times (a111.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a75).times a77).times (a29.times (((a57.times (FastWord.const 1000)).bump b 60).plus a31))).times (FastWord.const 10)).bump b 1).bump b 3).bump b 60))).times (FastWord.const 0x30d40)).plus ((((((a6.minus a129).times ((a100.times (FastWord.const 0x186a0)).plus (a100.times ((FastWord.const rO).times a3)))).times a25).plus ((a129.times a21).times (FastWord.const 0x30d40))).times a72).bump b 3)
  FastWord.pass b 960 a144

def soar7 (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  soar7On gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma soar7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 0x186a0 (soar7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p38 := p37.mul p3
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 100
  have p42 := p41.lift 3
  have p43 := p42.sub p40 (by decide +kernel)
  have p44 := p36.mul p43
  have p45 := p0.sub p36 (by decide +kernel)
  have p46 := p45.mul p29
  have p47 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p48 := p47.scale 0x186a0
  have p49 := p48.lift 3
  have p50 := p49.add p31 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p52 := p51.scale 1000
  have p53 := p52.lift 3
  have p54 := p50.add p53 (by decide +kernel)
  have p55 := p54.mul p54
  have p56 := p47.scale 100
  have p57 := p56.add p51 (by decide +kernel)
  have p58 := p57.scale 0x5f5e100
  have p59 := p58.lift 3
  have p60 := p59.lift 3
  have p61 := p55.sub p60 (by decide +kernel)
  have p62 := p46.mul p61
  have p63 := p44.scale 0x5f5e100
  have p64 := p63.lift 0
  have p65 := p64.lift 3
  have p66 := p65.add p62 (by decide +kernel)
  have p67 := p35.mul p66
  have p68 := p34.scale 0x174876e800
  have p69 := p68.lift 0
  have p70 := p69.lift 3
  have p71 := p70.add p67 (by decide +kernel)
  have p72 := p29.mul p71
  have p73 := p28.mul p72
  have p74 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p75 := p74.mul p3
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p77 := p76.mul p3
  have p78 := p75.mul p77
  have p79 := p78.mul p29
  have p80 := p6.lift 2
  have p81 := p80.add p15 (by decide +kernel)
  have p82 := p1.mul p81
  have p83 := p82.lift 3
  have p84 := p31.lift 2
  have p85 := p83.add p84 (by decide +kernel)
  have p86 := p79.mul p85
  have p87 := p73.lift 2
  have p88 := p86.scale 0xf4240
  have p89 := p88.lift 0
  have p90 := p89.lift 3
  have p91 := p87.sub p90 (by decide +kernel)
  have p92 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p93 := p92.mul p3
  have p94 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p95 := p94.mul p3
  have p96 := p93.mul p95
  have p97 := p15.lift 0
  have p98 := p29.lift 2
  have p99 := p97.add p98 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p101 := p31.mul p100
  have p102 := p99.scale 2
  have p103 := p102.lift 3
  have p104 := p101.lift 0
  have p105 := p104.lift 2
  have p106 := p103.add p105 (by decide +kernel)
  have p107 := p96.mul p106
  have p108 := p107.scale 0xba43b7400
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p91.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p113 := p112.mul p3
  have p114 := p1.mul p113
  have p115 := p114.mul p75
  have p116 := p115.mul p77
  have p117 := p57.scale 1000
  have p118 := p117.lift 3
  have p119 := p118.add p31 (by decide +kernel)
  have p120 := p29.mul p119
  have p121 := p116.mul p120
  have p122 := p121.scale 10
  have p123 := p122.lift 0
  have p124 := p123.lift 2
  have p125 := p124.lift 3
  have p126 := p111.sub p125 (by decide +kernel)
  have p127 := p25.mul p126
  have p128 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p129 := p128.mul p3
  have p130 := p6.sub p129 (by decide +kernel)
  have p131 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p132 := p131.mul p3
  have p133 := p100.mul p132
  have p134 := p100.scale 0x186a0
  have p135 := p134.add p133 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p136.mul p25
  have p138 := p129.mul p21
  have p139 := p138.scale 0x30d40
  have p140 := p137.add p139 (by decide +kernel)
  have p141 := p140.mul p72
  have p142 := p127.scale 0x30d40
  have p143 := p141.lift 2
  have p144 := p142.add p143 (by decide +kernel)
  refine p144.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  capB : ℕ
  roofB : ℕ

structure Fare where
  edgeB : ℕ
  gU : ℕ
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

def Fare.acceptOn (p : Fare) (c : Rule) (pick : ℕ → Move) (A0 A1 A2 A3 A4 : Bits.Pair) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 0x186a0 ∧ m.rO ≤ 0x186a0 ∧
    m.rX ≤ 0x186a0 ∧ m.rY ≤ 0x186a0) &&
    soar0On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar1On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar2On p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4 &&
    soar3On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar4On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP A0 A1 A2 A3 A4 &&
    soar5On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar6On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar7On p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4

def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  p.acceptOn c pick (B 0) (B 1) (B 2) (B 3) (B 4) i

def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def bottom (c : Rule) (δ z T : ℝ) : ℝ := z*(c.capB+δ*(5.25*z+2.65*T))
def price (c : Rule) (δ T : ℝ) : ℝ := δ*(c.capB+0.09+T)
def ceiling (c : Rule) (δ T : ℝ) : ℝ := price c δ T*(c.capB+0.09+T)-δ*(c.capB+0.09)
def high (c : Rule) (δ T : ℝ) : ℝ :=
  δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))
def top (c : Rule) (T : ℝ) : ℝ := c.roofB*0.00001-1.53*T
def rail (c : Rule) (r : ℕ) (δ T : ℝ) : ℝ :=
  r*top c T+(1-(r:ℝ))*δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))

def Fare.goal (p : Fare) (c : Rule) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair (cv p.gU) (price c δ T) (ceiling c δ T) δ z (z*a) (reach δ z) T
    (fee δ T (bottom c δ z T)) (fee δ T (rail c p.edgeB δ T)) (rate δ z T)
    (bottom c δ z T) (rail c p.edgeB δ T) (rail c p.edgeB δ T-bottom c δ z T) (loss δ z (bottom c δ z T)) (loss δ z (rail c p.edgeB δ T))
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (c : Rule) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 0x186a0 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, acceptOn, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,Bay.base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,
    sub_zero,half]

  · exact soar0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact soar1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact soar2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact soar3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact soar4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP y B h b4
  · exact soar5_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact soar6_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact soar7_ok p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b7

def empty1 (capB : ℕ) (B : Block 4) : Bool :=
  let b := 97
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a5 := a0.times (FastWord.const 0x186a0)
  let a6 := a5.bump b 1
  let a7 := a6.plus a4
  let a8 := FastWord.const 9
  let a9 := a8.times (FastWord.const 1000)
  let a10 := a9.bump b 1
  let a11 := a7.plus a10
  let a12 := a11.times a11
  let a13 := a0.times (FastWord.const 100)
  let a14 := a13.plus a8
  let a15 := a14.times (FastWord.const 0x5f5e100)
  let a16 := a15.bump b 1
  let a17 := a16.bump b 1
  let a18 := a12.minus a17
  let a19 := a3.times a18
  let a20 := a2.times (FastWord.const 0x2540be400)
  let a21 := a20.bump b 6
  let a22 := a21.bump b 1
  let a23 := a22.bump b 1
  let a24 := a19.bump b 3
  let a25 := a23.minus a24
  let a26 := FastWord.const 1
  let a27 := a26.times (FastWord.const 0x989680)
  let a28 := a27.bump b 6
  let a29 := a28.bump b 3
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a25.minus a31
  FastWord.pass b 12 a32

lemma empty1_ok (capB : ℕ) : Proves 4 0x186a0 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 97
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := hr 3
  have p5 := p0.scale 0x186a0
  have p6 := p5.lift 3
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p9 := p8.scale 1000
  have p10 := p9.lift 3
  have p11 := p7.add p10 (by decide +kernel)
  have p12 := p11.mul p11
  have p13 := p0.scale 100
  have p14 := p13.add p8 (by decide +kernel)
  have p15 := p14.scale 0x5f5e100
  have p16 := p15.lift 3
  have p17 := p16.lift 3
  have p18 := p12.sub p17 (by decide +kernel)
  have p19 := p3.mul p18
  have p20 := p2.scale 0x2540be400
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 3
  have p24 := p19.lift 2
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p27 := p26.scale 0x989680
  have p28 := p27.lift 0
  have p29 := p28.lift 2
  have p30 := p29.lift 3
  have p31 := p30.lift 3
  have p32 := p25.sub p31 (by decide +kernel)
  refine p32.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def empty2 (capB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 52
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const roofB
  let a4 := FastWord.const 1
  let a5 := a3.times a4
  let a6 := FastWord.const 153
  let a7 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times a7
  let a9 := a5.times (FastWord.const 100)
  let a10 := a9.bump b 1
  let a11 := a10.minus a8
  let a12 := a2.times (FastWord.const 100)
  let a13 := a12.bump b 1
  let a14 := a11.bump b 2
  let a15 := a13.minus a14
  let a16 := FastWord.const 1
  let a17 := a15.times (FastWord.const 10)
  let a18 := a16.bump b 2
  let a19 := a18.bump b 1
  let a20 := a17.minus a19
  FastWord.pass b 4 a20

lemma empty2_ok (capB roofB : ℕ) : Proves 4 0x186a0 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p7 := hr 3
  have p8 := p6.mul p7
  have p9 := p5.scale 100
  have p10 := p9.lift 3
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := p2.scale 100
  have p13 := p12.lift 3
  have p14 := p11.lift 2
  have p15 := p13.sub p14 (by decide +kernel)
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p17 := p15.scale 10
  have p18 := p16.lift 2
  have p19 := p18.lift 3
  have p20 := p17.sub p19 (by decide +kernel)
  refine p20.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5



def Ready (c : Rule) (δ a z T : ℝ) :=
  low c z ≤ high c δ T → low c z ≤ top c T →
    ∃ r : ℕ, r ≤ 1 ∧ ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      Joint t₀ (price c δ T) (ceiling c δ T) δ a z T
        (bottom c δ z T) (rail c r δ T) (rail c r δ T-bottom c δ z T)

def Page.run (p : Page) (c : Rule) (B : Block 4) :=
  decide (p.fare.edgeB ≤ 1) && p.tree.slice (p.fare.acceptOn c p.pick (B 0) (B 1) (B 2) (B 3)) 0 0x186a0

lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨r.edgeB,t.1,cv r.gU,cv_n _,cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  obtain ⟨I,i,hI,good⟩ := p.tree.point ((0x186a0:ℝ)*f)
    (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) t.2
  have d : Inside 0x186a0 ![B 0,B 1,B 2,B 3,I] ![y 0,y 1,y 2,y 3,f] := by
    intro j
    fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    exact hI
  exact r.sound c p.pick _ _ i d good

inductive Entry
| page (a : Page)
| void

def Entry.run (p : Entry) (c : Rule) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run c B
  | .void => empty1 c.capB B || empty2 c.capB c.roofB B

lemma Entry.good (p : Entry) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good c y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok c.capB y B h w
      change 0 ≤ low c (y 2)-high c (y 0) (y 3)-0.00000001 at a
      linarith only [l,a]
    · have a := empty2_ok c.capB c.roofB y B h w
      change 0 ≤ low c (y 2)-top c (y 3)-0.00000001 at a
      linarith only [u,a]

def run (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run c B) B

def Covers (c : Rule) (B : Block 4) :=
  ∀ y, Inside 0x186a0 B y → Ready c (y 0) (y 1) (y 2) (y 3)

lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun x => Ready c (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good c x b h) t h z

lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
  intro y hy
  rcases le_total ((0x186a0 : ℕ) * y i) m with e|e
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






def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      Q H₀ (loss d z Q) s b n M Y w v

lemma sufficient {c : Rule} {d a z T Q H m : ℝ} (rd : Ready c d a z T)
    (lo : H+bottom c d z T ≤ Q) (lt : low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T)
    (nd : 0 ≤ d) (nt : 0 ≤ T) (nm : 1 ≤ m) (um : m ≤ c.capB+0.09) :
    Sufficient d a z T Q H m := by
  obtain ⟨r,ur,u,nu,v⟩ := rd (lt.trans hi) (lt.trans roof)
  have l : bottom c d z T ≤ Q := by linarith only [lo,nh]
  have j : Q ≤ rail c r d T := by
    interval_cases r
    · simpa only [rail,high,Nat.cast_zero,zero_mul,zero_add,sub_zero,one_mul,pow_two] using hi
    simpa only [rail,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero] using roof
  obtain ⟨t,n,w,e⟩ := interpolate l j
  refine ⟨_,?_,u,price c d T,ceiling c d T,nu,?_,?_,v.table n w e⟩
  · unfold lerp at e
    linarith only [e,lo]
  · exact mul_le_mul_of_nonneg_left (add_le_add um le_rfl) nd
  unfold ceiling price
  have h := mul_nonneg (sub_nonneg.mpr um) (show 0 ≤ (c.capB:ℝ)+0.09+m+2*T-1 by
    linarith only [nm,nt,um])
  linarith only [mul_nonneg nd h]


def wave34LLPage0 : Entry := .page
  ⟨⟨0,0,0x6d6,0x11c65,0x1efc3,0x11f4,0x1ea8,0xd7b2,0x3512⟩,Move.read,
  (Bits.readTree 5 0x1850100000184fa000000a2b800000186a000000186a000000000780155cc58654000000c350000000c35002cf20003c80927c2cb0a40000061a800000061a8021400275b00000030c4e0000030c4e2438c000f20124f8b612500000167ef00000167ef1078e0bfab0000005e910000005e910449b0003c80249f2e12902f2b41b840000001b840146ec34030d4020814075980000007598057ee185fb1524800f490000300f490000000079000c355012a00186a501cf0030d4503190061a85046300c3505)⟩


def wave34LLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x9e44,0x474,0,0x44f,19,0x70dc,0x4c87⟩,Move.read,
  (Bits.readTree 9 0x85de01fa0885de00000071200000038a622a860000022a86000000010c0249f0b91861a80218343ef50000003ef50138803ec861a80385283cbd8000003cbd8138bc2c2c30d4022188195820000019582151060011200927cb2758c35008f9e8452e800000452e81fd78561830d4023ccc1012200000101220714816650c35008ecb83b350000003b3501780800450014992dd3430d4023b580db0c000000db0c04f30184b0c35008fbb835928000003592814268636630d40239800c5c6000000c5c603a5800114004ac4a0280004c4aa03ec004f58a06c4005572b9648c35008e8882ff90000002ff900d9c867d430d40239ca0b67c000000b67c02d62001140047b6ba850c35008e7902a008000002a00807f28004500118c2ef1a30d40239e4099240000009924012201d250c35008e7c0230100000023010018d80045001005280a00010c8afa8030d4023c3007fbe0000007fbe000001101861a8048a6c0e25c000000e25c000000022c006ddd40504007a114133c00927d66268c350094bc016ad80000016ad8000004e3b186a01368601f4d0000001f4d000000008b00124f59d1030d4027ba002d900000002d90000001399c61a80511b803e400000003e40000000022c00249d67180c3500a5eb0040900000004090000004e70186a014f10003ea00000003ea0000009db830d402a686004780000000416000001ecb186a0155290021800000000f500000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a50ec90030d4510320061a8510e500c3505)⟩

def wave34LLList : ℕ → Entry :=
  Bits.lookupD (wave34LLPage1)
    [wave34LLPage0]

def wave34LLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100280a4)

theorem wave34LL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0,0x5014)] :=
  cover _ wave34LLList wave34LLTree _ (by decide +kernel)


def wave34LRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,416,0xb030,0x13b9f,0x545d,0,0x820f,0xb690⟩,Move.read,
  (Bits.readTree 7 0x157af00000157af0000008082000000b545800000b545827100003c80927c2deb0485ec1482061a800000061a80712d824a51645113498186a000000186a01bdc10aca4611a82ab8c61084000006108470e0034fd186a00f6f50c8ee000000c8ee0a24d0ed8461a803be2826ea00000026ea01e5400022800dbb94050000f425407d80124f9619d8c35007ccb840fd00000040fd03351047fb186a00f6ff073fd00000073fd05afd0008b002dc659ad030d401e9780d070000000d0700a25a14ed461a803b8341776c000001776c121980022c009eb14050800aae56d830c3500754302920800000292081d9386837186a00de6f042c400000042c402b6e0008b001e845014200249f5be5830d1a1a70405a460000005a46009b21018861a6c4f7980565800000056580000031f08c3500ab09004cf80000004cf8000006378186a0186a000228000000016c000000008b00030d5014200061a501f9000c35502b000186a506fa0030d4509d20061a850a8700c3505)⟩

def wave34LRLList : ℕ → Entry := fun _ => wave34LRLPage0

def wave34LRLTree : Tree 4 :=
  (.leaf 0)

theorem wave34LRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x280a)] :=
  cover _ wave34LRLList wave34LRLTree _ (by decide +kernel)


def wave34LRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x9448,0x937,0,0x206b,0,0x5f6a,0x76c5⟩,Move.read,
  (Bits.readTree 12 0x2061603d7620616000001d4108d3b0000008d3b000000003100927c2d984000002387c589680000058968271002464186a00f4f90fcd1000000fcd1083000c4a461a80406dc3d580000003d5803251c3b4a186a010acd0d9bf000000d9bf0c3ba0849630d4021ef21616400000161640e490118a061a80445dc2ac84000002ac841c67024548c3500882084d4a8000004d4a82c528004580192d280a10019f0a80fc801b7728157801e84a81b280249f2cb22186a01100d0952f000000952f05475098e430d4021f3811f3c0000011f3c09e5400116006020b375061a8043bf8226ec00000226ec124fc27aa8c3500874d843e080000043e0823c304fd4186a010f020851b000000851b045b80008b002e2750142002e89501f9002f4d5a13830d4021d6c1061e000001061e087441451461a8043b24204cc00000204cc108b428ab8c350087c38400280000040028210c80045801699a80a10016b22d220186a010e5a07f740000007f74040490a4d230d4021d020fd00000000fd0007f7e001160059a2b4ae861a8043a681f3dc000001f3dc0f99c298f0c3500873f83df28000003df281eaf00045801637a80a1001650281580016812d399186a010e0c07a3b0000007a3b03b4e0a7aa30d4021cb80f1d8000000f1d80750e0011600581cb511461a80438dc1e160000001e1600e7d42a5b8c3500870603bdb0000003bdb01ca2054d1186a010e35076c100000076c10388e0008b002b9450142002bac501f9002bdd5aa2830d4021bee0ec0c000000ec0c06f40155e861a80437ac1d4c0000001d4c00db9c0022c00ad2d6af78c350086d683a0d0000003a0d01ad88566c186a010d4e0725500000072550338f0008b002ae950142002b1a502b0002b7c50643002c3f50b44002dc65ad2430d4021bf00e33a000000e33a0679215c2861a80436ec1c1d4000001c1d40c9dc0022c00aa216baa8c35008702037e000000037e001923857c4186a010dd106deb0000006deb030460008b002a2650142002a575b06230d4021ba40db18000000db18060301635061a80434ec1b380000001b3800bb8c0022c00a7116c9e0c350086870353200000035320161e800458014c9a80fc8014faad9ce186a010da3067fa00000067fa02ab30b55e30d4021b080cc18000000cc18051c2001160051a0b6d9861a80436801883c000001883c0945c0022c00a1bd407e400a4c96e808c350087170301780000030178124705e5a186a010fa405edc0000005edc025b40008b0026e85bdbe30d40226860baa0000000baa0052dc00116004c4aa03f2004f58a123e005572b874c61a80458a016b200000016b200af6032e10c35008ac802c058000002c05814918004580118c2e8ea186a0119890459e000000459e015020008b0021915d2be30d40246ec07c7a0000007c7a032201a49c61a80497a40d294000000d294034200022c006ddd40508007a1140d9c00927d74730c35009418015be00000015be00000068e2186a012ea2025a200000025a2000000008b00155c5cf0c30d4026de403aac0000003aac000000011600249eb9b7861a80514e404020000000402000000332d8c3500a3fd0044500000004450000006684186a0148da004370000000437000000cd6030d40292a60047a0000000454000001d98186a014af000077000000003f00000000890000c350140000186501f700030d502ae00061a50365000c355058a00186a5216b0030d4525b20061a85266700c3505)⟩

def wave34LRRLList : ℕ → Entry := fun _ => wave34LRRLPage0

def wave34LRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave34LRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x280a,0x5014)] :=
  cover _ wave34LRRLList wave34LRRLTree _ (by decide +kernel)

def wave34LRRRPage0 : Entry := .void
def wave34LRRRPage1 : Entry := .void

def wave34LRRRPage2 : Entry := .page
  ⟨⟨0,0x4650,0x6dcf,0x1e5c,0,0x300e,0,0x5031,0x9b39⟩,Move.read,
  (Bits.readTree 6 0xf03d005450f03d000000d40a2094a000002094a00000000c60249f0bf94101dc0944c11a4a0000011a4a065fd0cd3861a80397044ad58000004ad582712c3cf2186a010aa30f771000000f7710d794099b030d4020e5a1c392000001c3921e7d014ae461a80441c41dea0000001dea005c400022c00dbb94050800f425407e00124f96da88c35008a4b82fcf0000002fcf00366865d0186a011a7c0502a000000502a000010008b002ab95d89a30d40258b6075f200000075f2000000011600493ebae1c61a804f2bc0834000000083400000036370c35009f93007bc80000007bc8000006ef6186a01477c00c320000000658000000008b00061a50142000c35501f900186a5041e0030d4506f80061a8507ad00c3505)⟩

def wave34LRRRPage3 : Entry := .void

def wave34LRRRPage4 : Entry := .page
  ⟨⟨0,0x4650,0x4ebc,0x3129,0,0x160d,0x901,0x938c,0x8654⟩,Move.read,
  (Bits.readTree 7 0x151940000014e18000001d7c2503e0b18e1baec000001ba4e07474119f0c350054e98457380000045738474f85c6430d4020ca40a6ba000000a6ba0546a12ac861a80433580e0b8000000e0b80555c0022c00927d65390c35008aa80131b000000131b0000004a43186a01183801a5a0000001a5a000000008b00124f5936030d40234b001c280000001c28000001b288c35008dd3003aa80000003aa8000004b39186a011fdd0054000000002d7000000008b00030d5014100061a501f8000c355036600186a504d30030d4505890061a85063d00c3505)⟩

def wave34LRRRList : ℕ → Entry :=
  Bits.lookupD (wave34LRRRPage4)
    [wave34LRRRPage0,
     wave34LRRRPage1,
     wave34LRRRPage2,
     wave34LRRRPage3]

def wave34LRRRTree : Tree 4 :=
  (Bits.readTree 4 0x103080001800f4b8c00e0155d88a0000a001bc420001003c0f4)

theorem wave34LRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x280a,0x5014)] :=
  cover _ wave34LRRRList wave34LRRRTree _ (by decide +kernel)

theorem wave34LRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRRR

theorem wave34LR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRR

theorem wave34L : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LR


def wave34RLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x1247b,7,0,0x8f0,0x8f17,0x475c,0x59c9⟩,Move.read,
  (Bits.readTree 8 0x186a002d34186a000000186a0000000c350020f80c350000000c35000000078b183cf057b8184e200000184e2000000008700f4245012c0124f85fbe30d401402030d400000030d40032d219e630d401fc4e2c852000002c8521afe21ac2186a0136f80d974000000d97405e1c098e861a804e21c2c3cc000002c3cc0ee3429d5186a0139fd0a101000000a10103a1a0008a0021915b7e061a804ebc81f79c000001f79c03d3432e7186a013c8f06a520000006a52000000008a001b7750140001e84502ac00249f5d89061a80519e015340000001534000000238e8c3500a57181cea8000001cea8000000045800927aeae0186a014da301e380000001e380000008d7a186a01500b010d30000000f680000008da1186a0152650089a00000007c8000000913b186a01551e0043100000001db000000008c0001865014400030d501fc00061a502b3000c355042000186a507ad0030d4508610061a85091400c3505)⟩


def wave34RLLPage1 : Entry := .page
  ⟨⟨1,0x4a38,0xb050,980,0,0x842,0xbf5,0x7445,0x5221⟩,Move.read,
  (Bits.readTree 7 0x22f300570a22f30000001a00000000bcdc4a158000004a158000000021c0493e16b5461a80236e4474dc00000474dc1388033e030d401e3e21ca7e000001ca7e09c4011cf0c35008ac886fc40000006fc405b830004500249f2f2fc30d402438213ebc0000013ebc0d82c109f461a80487d42277c000002277c1705423da0c350092fb03faa0000003faa02d26800458013d6280a100155cacdbc186a01211f05ec20000005ec2033240a9c030d402436409d5a0000009d5a0489800116004322b763861a804852c0fd68000000fd68063480022c007a11407e400927d6f848c350094910144180000014418000005edc186a01344d01bf10000001bf1000000008b00124f5bfbe30d4027e44025b200000025b20000017f7c61a80515d0032900000003290000000022c00249d6fbf0c3500a45f8045b00000003d280000060b4186a014c160060800000002bd000000008b00030d5014200061a502b0000c355041e00186a508670030d4509d20061a850a8600c3505)⟩

def wave34RLLList : ℕ → Entry :=
  Bits.lookupD (wave34RLLPage1)
    [wave34RLLPage0]

def wave34RLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)

theorem wave34RLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0x781e)] :=
  cover _ wave34RLLList wave34RLLTree _ (by decide +kernel)


def wave34RLRPage0 : Entry := .page
  ⟨⟨1,0,0x11490,0x1e2d,1,0x1f98,0x7159,0x9474,0x2a96⟩,Move.read,
  (Bits.readTree 8 0x3918819978c350000000c35000000066b874c98217e0c350000000c350000000004400927c2d5804ae805d1c0bfc6000000bfc60271007db8a68306aa888c4b8000008bd2800068597061a803d9dc5e1f4000005e1f43228c002240124f9729430d402371c188e800000188e8081e012578c35008d0d0452c000000452c007b40595a30d40235640df0e000000df0e0000000114003d08a028000493eb9470c350091a082c110000002c11000000712430d4025edc07b7a0000007b7a000000011400249ebbd60c35009ecc810fc80000010fc800000707430d4028d36020a200000020a2000001c108c3500a4238057080000004e080000053e4186a014d2a000020000000000000000008b0001865014100030d501f700061a502ad000c355041900186a5063a0030d4507a30061a85085700c3505)⟩


def wave34RLRPage1 : Entry := .page
  ⟨⟨1,0,0x10506,0x1bdf,0,0x5068,0x6737,0x796b,0x501e⟩,Move.read,
  (Bits.readTree 6 0x172500f7ac61a800000061a80000003b1ec1874061a800000061a8000000001e00493e17b4c1b254166d030d400000030d4009c401af18c35006a580aac4000000aac402f118688230d402012e2a320000002a32022db80011400927cb1a4461a80453343fd74000003fd742985c27420c35008c59066b600000066b603c390004580155cadca4186a01179407f0b0000007f0b017700d2d230d402399e0c304000000c3040037800116003d08a028400493eb9b4c61a804c1e80f7a8000000f7a80000033e28c3500a31480e8f8000000e8f8000006a06186a014f6e013fa0000000b02000000008b00061a50142000c35501f900186a504d50030d4506410061a8506f600c3505)⟩

def wave34RLRList : ℕ → Entry :=
  Bits.lookupD (wave34RLRPage1)
    [wave34RLRPage0]

def wave34RLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)

theorem wave34RLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x781e,0xa028)] :=
  cover _ wave34RLRList wave34RLRTree _ (by decide +kernel)

theorem wave34RL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RLR

def wave34RRLLLPage0 : Entry := .void

def wave34RRLLLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0x92da,0xf97,16,0xc67,20,0x6d90,0x5fd4⟩,Move.read,
  (Bits.readTree 7 0x3f32405dd43f3240000020e9087d380000087d3800000003180927c2ec1027100554f88d0b8000008d0b82ee00700061a803bde0399d000000399d01388025cd186a0115250f7ef000000f7ef095b10b8b861a80468e02c930000002c9301edc40022800f425405000124f97ac2186a011f9107742000000774202efb0859430d40247260b9a8000000b9a803ade00116005572b3a3c61a804863c10d980000010d98003f82d1e8c350095d881ae10000001ae10000000045800f42280a100124fada1e186a013825029700000002970000000b41030d4027850038ae00000038ae000000011600249eb66c861a804fec003b980000003b98000002d258c3500a03d8038b800000038b8000005beb186a0143f30061a00000002ef000000008b00030d5014200061a501f9000c355036700186a506420030d4508630061a85091700c3505)⟩


def wave34RRLLLPage2 : Entry := .page
  ⟨⟨0,0x4650,0x8575,0x1412,0,0x20d8,0,0x54fe,0x7e63⟩,Move.read,
  (Bits.readTree 8 0x7d2f0073587d2f0000004efc11125000001112500000000630124f85b58027ed8513f8a52d800000a52d84538049e030d401e6aa2182000000218200f66c177a0c350085f907ad30000007ad306513873ca30d4021f0a1e3ac000001e3ac2073a10ab061a8043858365c000000365c0389a822e88c3500891b847d900000047d901c78800458019f0a80a1001b77280fc001e84a815700249f2c9e3186a0113b2083fb00000083fb02f0e0971c30d4022a6c0f146000000f146049ba00116005e9ab361c61a80458dc1b740000001b74006a8c28008c35008b43032bb80000032bb809930004580161fa80a10016e32d14c186a011a0505c050000005c0500ec30ada630d40237f20a384000000a38400e7200116004f58a0284005572b6ac461a8048d38111a800000111a80000033170c3500983001b5b0000001b5b0000000045800f42280a100124fae608186a013f2602a470000002a47000000cb3030d40286da03bbe0000003bbe000000011600249eb950861a8051c2803ee40000003ee40000032de8c3500a428803cb80000003cb800000680f186a014c1d006400000000320000000008b00030d5014200061a501f9000c355036700186a5091f0030d450caf0061a850d6400c3505)⟩


def wave34RRLLLPage3 : Entry := .page
  ⟨⟨0,0x4a38,0x74b4,0x403b,18,0x177e,0x65b0,0x7c68,0x8b27⟩,Move.read,
  (Bits.readTree 5 0x8b190000008b190000005e99401c4436dac0000036d7000000001e40493e170083632033f484318c000004318c13880370c61a6c32d4c2ed48000002ed480df1827d830d402283e0cca2000000cca20a6d414de0c35008ec7016b700000016b700000049b4186a012bef01de8000000101e000000008b000c355014100186a501f60030d4502aa0061a85035e00c3505)⟩

def wave34RRLLLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLLLPage3)
    [wave34RRLLLPage0,
     wave34RRLLLPage1,
     wave34RRLLLPage2]

def wave34RRLLLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a006d466006e0aaec440001000de21)

theorem wave34RRLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x6419)] :=
  cover _ wave34RRLLLList wave34RRLLLTree _ (by decide +kernel)


def wave34RRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x89ed,0xa9e,5,0x2cdf,90,0x6c27,0x84e2⟩,Move.read,
  (Bits.readTree 5 0x2008005c202008000000186a0040720cf83000000cf7f00000000790124f85de880000061cb88a960000008a960271005cc230d4021c781461e000001461e08fe41743861a8047eec1275c000001275c0613838d28c350098a801026000000102600000074ff186a014591018030000000c18000000008b000c355014200186a501f90030d4502af0061a85036400c3505)⟩

def wave34RRLLRLList : ℕ → Entry := fun _ => wave34RRLLRLPage0

def wave34RRLLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave34RRLLRLList wave34RRLLRLTree _ (by decide +kernel)


def wave34RRLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0x9667,0xbc8,0,0x1090,0,0x685a,0x6448⟩,Move.read,
  (Bits.readTree 7 0x40390097c840390000003e28112b400000112b400000000620124f85f6f000000923e15876000001587609c400f578c35007ce5075430000007543027c08565030d40202502279a000002279a1891819fd8c35008af58694c800000694c846a08737230d402345618450000001845014c3400114006ddca0280007a12a03ec00927cb07c861a804751825c540000025c54125f0230e8c35008d8903c298000003c29815c7000458016e32cab6186a011cc7067aa00000067aa01eb80a05230d4023a900ab90000000ab9001c0000116004f58a0284005572b57d061a804834c11cbc0000011cbc019702cc98c3500993e01a240000001a240000000045800f42280a100124fadef9186a0137b402a3f0000002a3f000000bd7430d402868a03aa80000003aa8000000011600249eb79b061a80528d803d840000003d840000024638c3500a6280036c000000036c00000060a3186a014ef900679000000032a000000008b00030d5014200061a501f9000c355036700186a507b10030d450a880061a850b3c00c3505)⟩

def wave34RRLLRRLLList : ℕ → Entry := fun _ => wave34RRLLRRLLPage0

def wave34RRLLRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x36a3),(0x6419,0x781e)] :=
  cover _ wave34RRLLRRLLList wave34RRLLRRLLTree _ (by decide +kernel)


def wave34RRLLRRLRLLPage0 : Entry := .page
  ⟨⟨0,0,0x7834,0x2734,28,0x5539,12,0x657b,0x8088⟩,Move.read,
  (Bits.readTree 5 0x2120e064e62120e000001d164477a400000477a4000000018c0493e16b930b3df0a7be14310000001431007ce008de830d401ed741305e000001305e067321a1c061a8049e3c1270c000001270c0429034278c3500a4ac8116380000011638000006af3186a0158d90184d0000000d03000000008b000c355014200186a501f90030d4502b00061a85036600c3505)⟩

def wave34RRLLRRLRLLList : ℕ → Entry := fun _ => wave34RRLLRRLRLLPage0

def wave34RRLLRRLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLLList wave34RRLLRRLRLLTree _ (by decide +kernel)


def wave34RRLLRRLRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x8b93,0x13ca,48,0x1795,125,0x6207,0x7063⟩,Move.read,
  (Bits.readTree 7 0x1f9c002cdc1f9c00000012f80447b800000447b8000000018c0493e166b80000016f582a174000002a1741248012e30c35007165093488000009348850428619030d40219d01e15a000001e15a143ac1e408c3500864087e4b0000007e4b08474042d8186a0116b90a669000000a6690621b0008b0036ee50141003d09501f700493e595f230d40232d410e460000010e4607fde13b7c61a80471a01c4e8000001c4e80b1cc0022c00b71969810c3500908f02f908000002f9080df60598c186a0120d80544100000054410141e0008b0027ac50142002ab95bd6430d4024e58081680000008168000001932461a804eb040d248000000d248000000022c007a114050800927d72620c3500a0d381410000000141000000064b0186a01442701b5f0000001b5f000000008b00124f5c86630d4028ffc01d080000001d0800000192fc61a805233401be00000001be0000003e70186a014dbe007470000000383000000008a00030d5014100061a501f8000c355036600186a507b00030d450a890061a850b3e00c3505)⟩


def wave34RRLLRRLRLRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x82c5,0x17f1,0,0x2335,2,0x52db,0x812e⟩,Move.read,
  (Bits.readTree 8 0xf98b00baf0f98b000000adec221c200000221c200000000c60249f0b8f20a9000992d146780000014678085030a4ec61a803c45c410e400000410e41f61033b4186a010dc30f5ad000000f5ad0d471081f830d4021da81ebec000001ebec20fda129b861a80437f436f4c0000036f4c3951426da0c350088fa84a948000004a9482461000458019f0a80a1001b77280fc801e84a815780249f2d253186a01133f0894a000000894a03ecb0a8aa30d40228b00fb9e000000fb9e0694400116005e9ab59ac61a80456c41cd4c000001cd4c0acec2c300c35008bd1833ee80000033ee80fc08004580161fa80a10016e32da12186a011a3e05b670000005b67016560be6830d4023c9e09c1e0000009c1e00fe400116004f58a0284005572b901461a80492a0102f000000102f00000035038c35009ec701a4e8000001a4e8000000045800f42280a100124fae9e1186a0142af028950000002895000000d38230d4028a64037a000000037a0000000011600249eba5ac61a805225403a440000003a440000035070c3500a48e00379800000037980000061c1186a014d6b007ec00000003d1000000008b00030d5014200061a501f9000c355036700186a5091f0030d450cb00061a850d6500c3505)⟩

def wave34RRLLRRLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLLRRLRLRLPage1)
    [wave34RRLLRRLRLRLPage0]

def wave34RRLLRRLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010038463)

theorem wave34RRLLRRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x493e0,0x4f5a1),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLRLList wave34RRLLRRLRLRLTree _ (by decide +kernel)


def wave34RRLLRRLRLRRPage0 : Entry := .page
  ⟨⟨0,0,0x7fd3,0x4888,11,0x4aa6,0x4543,0x5dc8,0x880c⟩,Move.read,
  (Bits.readTree 7 0x130bd00000130bd000000932c082c813363000001336000000000780124f8593903b61c2a5985754c000005754c1b5803c4030aa41c6aa1a330000001a3300000e11ff46159035b7c5262c000005262c608bc0022c0124f968d18c35007fb4073f780000073f78b60e859e7186a0107650884300000088430329e0008b002ab95c1cc30d4021d140c540000000c5400002619ee461a804615013e440000013e44000000022c007a114050800927d740c8c350093ea01db10000001db100000067ac186a01380e029680000002968000000008b00124f5ce1c30d402906802bf00000002bf00000019e5861a805368002acc0000002acc000003ddd186a0158440092900000004e8000000008a00030d5014100061a501f8000c355036600186a506420030d4507ae0061a85086400c3505)⟩

def wave34RRLLRRLRLRRList : ℕ → Entry := fun _ => wave34RRLLRRLRLRRPage0

def wave34RRLLRRLRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x4f5a1,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLRRList wave34RRLLRRLRLRRTree _ (by decide +kernel)

theorem wave34RRLLRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x4f5a1 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 1 0x4f5a1 = ![(0xf14,0x1047),(0x493e0,0x4f5a1),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 1 0x4f5a1 = ![(0xf14,0x1047),(0x4f5a1,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLRR

theorem wave34RRLLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLR


def wave34RRLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x7d21,0x2457,14,0x5f1f,6,0x5bed,0x8516⟩,Move.read,
  (Bits.readTree 5 0x2190a06f1c2190a0000019dcc491fc00000491fc000000018c0493e1673b0ba5e0b75313c3b0000013c3b06cfa09db230d401fa1c13d120000013d12075161c9d461a804a33c13470000001347007b4038f18c3500a14081147000000114700000074b3186a015b33018a20000000d0a000000008b000c355014200186a501f90030d4502b00061a85036600c3505)⟩

def wave34RRLLRRLRRList : ℕ → Entry := fun _ => wave34RRLLRRLRRPage0

def wave34RRLLRRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6e1b,0x781e)] :=
  cover _ wave34RRLLRRLRRList wave34RRLLRRLRRTree _ (by decide +kernel)

theorem wave34RRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRR

theorem wave34RRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLR


def wave34RRLLRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x7b69,0x3e47,0,0x18d1,0x7135,0x833d,0x8a34⟩,Move.read,
  (Bits.readTree 6 0x46b640000046b6400000250c41bf1c49cd00000049cd000000001e00493e177103b2fc3155844b7c0000044b7c138802bca30d40197661a4e6000001a4e609c40196e186a0119af06aca0000006aca0674f0e50461a80475800c73c000000c73c0742432f30c3500945f80b1f0000000b1f000000689e186a01429b00f870000000855000000008b00061a50142000c35501f800186a502ad0030d4503620061a85041600c3505)⟩

def wave34RRLLRRRList : ℕ → Entry := fun _ => wave34RRLLRRRPage0

def wave34RRLLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x55762,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave34RRLLRRRList wave34RRLLRRRTree _ (by decide +kernel)

theorem wave34RRLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 1 0x55762 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 1 0x55762 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 1 0x55762 = ![(0xde2,0x1047),(0x55762,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRR

theorem wave34RRLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRR

theorem wave34RRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLR

def wave34RRLRLPage0 : Entry := .void

def wave34RRLRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0x6a03,0x23c4,0,0x37fb,0,0x721a,0x94f9⟩,Move.read,
  (Bits.readTree 7 0x1f300026f61f300000001fd80428200000042820000000018c0493e1608a0d8a10b248120590000012059069f80df5061a80368f0414c800000414c8218e03cfa186a010ae20f552000000f5520da0d09bc230d402101e1518a000001518a0aafc15bbc61a80425f8227f800000227f80762c2d1e0c3500863783a4d0000003a4d00553800458019f0a80a1001b77280fc801e84a815780249f2dab5186a0115460603c000000603c000000c5da30d4023bb40a6c4000000a6c40000000116005572b931061a804cdd011ac00000011ac000000325e8c3500a0d001ce28000001ce28000000045800f42280a100124fae4ba186a0145c602c3a0000002c3a000000c94830d4028de003ca00000003ca0000000011600249eb90f061a80524a00402000000040200000026ed8c3448a6e5803a480000003a4800000666d186a01500f0054f00000002d7000000008b00030d5014200061a501f9000c355036700186a506430030d4509d40061a850a8a00c3505)⟩

def wave34RRLRLPage2 : Entry := .void

def wave34RRLRLPage3 : Entry := .page
  ⟨⟨0,0x4650,0x4658,0x2ea8,0,0xceb,11,0x9619,0x8643⟩,Move.read,
  (Bits.readTree 8 0x2a5200000027fcc0000027143a68c1d8a436488000003630c0e38023302fef216ad20ebc6000000ebc60bfc01c78186a00ea3c0814a000000814a10c3108b3461a8040a44112900000011290116742a2b186a0105d9033f800000033f80008a0b65461a804253c0b67c000000b67c0000000228006ddd40500007a11407d800927d7157186a010d9f027a000000027a0000000db7861a804437c08950000000895000000002280055717cff186a0114ce018940000001894000000008a00124f5f51461a804648c048a400000048a4000003d2c186a0119b400c540000000c54000000008a0009275f54861a8046b7c024a400000024a4000003d43186a011af70062c000000062c000000008a0004935f47061a8046e4000c8c0000000c8c000003daf186a011e260025a0000000144000000008a0001865014000030d502ac00061a50418000c355063a00186a509110030d4509c60061a850a7a00c3505)⟩

def wave34RRLRLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLRLPage3)
    [wave34RRLRLPage0,
     wave34RRLRLPage1,
     wave34RRLRLPage2]

def wave34RRLRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a007a5c6006e0aaec440001000de21)

theorem wave34RRLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x6419)] :=
  cover _ wave34RRLRLList wave34RRLRLTree _ (by decide +kernel)

def wave34RRLRRPage0 : Entry := .void

def wave34RRLRRPage1 : Entry := .page
  ⟨⟨1,0,0x7794,0x2872,0,0x5d99,0,0x54f5,0x907f⟩,Move.read,
  (Bits.readTree 6 0x10982022b910982000000854111f1d0000011f1d00000000640124f85bbd830bdc2a2dc55c800000055c802260c31060c3500613589aa58000009aa58550106d0f186a00efc111c660000011c6611adf0e84c30d40213801042200000104220730000116007a12a028400927cbd32061a8046c5c1a850000001a8500c4b03a240c35008f3302cf40000002cf4012fe8004580155caf3bf186a01251e041ff00000041ff008cc0e6e430d40260620678000000067800000000116003d08a028400493ebc22c61a804f23c08a040000008a040000038940c35009f49008520000000852000000741b186a01497300ce200000006cb000000008b00061a50142000c35501f900186a504d50030d4506fa0061a8507b000c3505)⟩

def wave34RRLRRPage2 : Entry := .void

def wave34RRLRRPage3 : Entry := .page
  ⟨⟨0,0x4650,0x499d,0x2b1a,0,0x1102,0,0x8ee1,0x8c3b⟩,Move.read,
  (Bits.readTree 9 0x94f40000009092000000be9d006ff09878000000954300000000780124f859ef12694064ae0bd20000000bd20030a00b588c16f059b503dc50000003dc5038ee845e630d401e6920f568000000f5681de2816b80c350080fa82362800000236282a5806d4830d4020b3e0665000000066500005e1dab0c35008475816e200000016e20000200045000dbba80a0000f42280fb00124fac20d186a01094f023420000002342000000847230d4023a6a03a5e0000003a5e00000108d461a804766005e5c0000005e5c000000022c003d094050800493d61160c35008eef808f380000008f38000004218186a011e3e00c210000000c21000000008b000927583c030d4023ee000c7e0000000c7e000001085061a8047ea000c4c0000000c4c0000021180c35008fdd800c300000000c3000000429f186a0120ef0013d00000000a9000000008b0000c350142000186501f900030d502b000061a5041e000c355064300186a5091b0030d4509d00061a850a8400c3505)⟩

def wave34RRLRRList : ℕ → Entry :=
  Bits.lookupD (wave34RRLRRPage3)
    [wave34RRLRRPage0,
     wave34RRLRRPage1,
     wave34RRLRRPage2]

def wave34RRLRRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a007a5c6006e0aaec440001000de21)

theorem wave34RRLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x6419,0x781e)] :=
  cover _ wave34RRLRRList wave34RRLRRTree _ (by decide +kernel)

theorem wave34RRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLRR

theorem wave34RRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLR


def wave34RRRPage0 : Entry := .page
  ⟨⟨1,0,0x76e1,0x18b4,0,0x668d,0,0x5213,0x9b22⟩,Move.read,
  (Bits.readTree 5 0x107440336f10744000000c4fa2354e000002354e00000000c60249f0b387842bb8609f09af18000009af1837c8051721869f0d8ed0a5e3000000a5e3000a50b62a30d402223611cfc0000011cfc073d00011600927cbd51c61a804927c129d000000129d00516038d40c34c8a383012e980000012e98000007735186a015bf3016f50000000cbf000000008b000c355014200186a501f90030d4503670061a85041d00c3505)⟩

def wave34RRRPage1 : Entry := .void
def wave34RRRList : ℕ → Entry :=
  Bits.lookupD (wave34RRRPage1)
    [wave34RRRPage0]

def wave34RRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)

theorem wave34RRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x781e,0xa028)] :=
  cover _ wave34RRRList wave34RRRTree _ (by decide +kernel)

theorem wave34RR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRR

theorem wave34R : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RR

theorem wave34 : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] := by
  refine Covers.join 3 0x5014 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34R

end Gale.Soar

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

namespace Glacier
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN)

def quad (δ : ℝ) := 0.545+5.29*δ
def tilt (δ : ℝ) : ℝ := 1.606-0.38*δ
def pitch (δ : ℝ) := 2+1.04*δ
def spend (δ z T : ℝ) := (0.34*z*z+1.15*δ*z-1.1*δ*δ*(14*z-49*z*z)+0.41*δ*T*T)+(0.41-0.475*T-0.32*z)*Fold.ask δ z T*T
def spentN (δ z T : ℝ) :=
  den δ z*(0.34*z*z+1.15*δ*z-1.1*δ*δ*(14*z-49*z*z)+0.41*δ*T*T)+(0.41-0.475*T-0.32*z)*δ*askN z T*T
def phi (δ Q T : ℝ) := Q*(1.06+quad δ*Q)+T*(pitch δ+tilt δ*Q+T)
def psi (δ T : ℝ) := T*(pitch δ+T)

def floor (δ z T : ℝ) := z*z+δ*(1-2.23*T)*z
def spare (δ z T : ℝ) := δ*(1.012-1.53*T)-floor δ z T
def base (δ z T p : ℝ) := p*3*z*δ+(1-p)*floor δ z T
def factor (δ z T : ℝ) := 2.08*δ+(2.5-1.8*T)*z*z

def angle (δ z T D F G e ρ C V : ℝ) :=
  let y := z*(D-F)-δ*G*e
  let u := (z+ρ*z*z)*(D*D)+y*D-C*y*y
  let v := e*D-y
  u*(δ*1.06*(D*D)+quad δ*(2*V*(D*D)-δ*u)+δ*tilt δ*(T*D-v)*D) +
    v*(D*D)*(δ*pitch δ*D+tilt δ*V*D+δ*(2*T*D-v))+(y-z*D)*(D*D*D)

def finalTerm (δ z T e : ℝ) :=
  let D := den δ z
  let y := z*(D-spentN δ z T)-δ*askN z T*e
  let U := (T-e)*D+y
  δ*phi δ (2*z) T*(D*D)-δ*U*(pitch δ*D+U)+(y-z*D)*D

def rebate (δ z T p : ℝ) :=
  let n := factor δ z T
  (2-n)*(δ*1.06+quad δ*(2*base δ z T p-δ*(2*z+2*z*z)))+
    δ*n*(2-1.9*z)-n

def case0 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) 0 0.84 2.9 (base δ z T p)
def case1 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) T 0.84 2.9 (base δ z T p)
def case2 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) 0 1 3.5 (base δ z T p)
def case3 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) T 1 3.5 (base δ z T p)
def check (b : ℕ → ℕ → Block 3 → Bool) (B : Block 3) (i : ℕ) :=
  decide (i%0x186a1 ≤ 0x186a0) && b (i%0x186a1) (i/0x186a1) B

lemma verify (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c : ℕ, Proves 3 0x186a0 (b a c)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (cv a) - cv c * spare (u 0) (u 1) (u 2)))
    {B : Block 3} (t : Tree 3) (ok : t.run (check b) B = true)
    {δ z T : ℝ} (ix : Inside 0x186a0 B ![δ,z,T]) (pos : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j δ z T p := by
  refine Tree.good (P:=fun u => 0 ≤ spare (u 0) (u 1) (u 2) →
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j (u 0) (u 1) (u 2) p) ?_ t ix ok pos
  intro u B i h q g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨_,cv_n _,cv_u q.1,(mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ h q.2))⟩






def cell2 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 330
  let a0 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 2
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 18 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 0x186a0)
  let a8 := a7.bump b 18
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 0x7a120)
  let a13 := a12.bump b 2
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := a18.times a15
  let a20 := a19.times (IntWord.const 0x186a0)
  let a21 := a20.bump b 2
  let a22 := a17.plus a21
  let a23 := IntWord.const 7
  let a24 := a23.times a18
  let a25 := a24.times a18
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.minus a25
  let a28 := IntWord.const 53
  let a29 := a6.times a28
  let a30 := a29.times a16
  let a31 := IntWord.const 109
  let a32 := IntWord.const 529
  let a33 := a32.times a6
  let a34 := a31.times (IntWord.const 0xc350)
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
  let a46 := IntWord.const 223
  let a47 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a48 := a46.times a47
  let a49 := a5.times (IntWord.const 0x989680)
  let a50 := a49.bump b 1
  let a51 := a50.minus a48
  let a52 := a6.times a51
  let a53 := a52.times a0
  let a54 := a1.times (IntWord.const 0x989680)
  let a55 := a54.bump b 18
  let a56 := a55.bump b 1
  let a57 := a53.bump b 2
  let a58 := a56.plus a57
  let a59 := a45.times a58
  let a60 := a44.times (IntWord.const 0x989680)
  let a61 := a60.bump b 2
  let a62 := a61.bump b 1
  let a63 := a62.plus a59
  let a64 := a37.times a63
  let a65 := a64.times a16
  let a66 := a6.times a27
  let a67 := a66.times (IntWord.const 0x4c4b40)
  let a68 := a67.bump b 1
  let a69 := a65.minus a68
  let a70 := a36.times a69
  let a71 := a30.times (IntWord.const 0x43c33c1937564800000)
  let a72 := a71.bump b 18
  let a73 := a72.bump b 2
  let a74 := a73.bump b 2
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 803
  let a78 := IntWord.const 19
  let a79 := a78.times a6
  let a80 := a77.times (IntWord.const 0x2710)
  let a81 := a80.bump b 18
  let a82 := a81.minus a79
  let a83 := a6.times a82
  let a84 := a47.times a15
  let a85 := IntWord.const 0
  let a86 := a85.times (IntWord.const 0x11c37937e08000)
  let a87 := a86.bump b 18
  let a88 := a87.bump b 2
  let a89 := a88.bump b 2
  let a90 := a89.minus a18
  let a91 := a84.bump b 2
  let a92 := a90.bump b 1
  let a93 := a91.minus a92
  let a94 := a83.times a93
  let a95 := a94.times a15
  let a96 := a95.times (IntWord.const 0x1d1a94a2000)
  let a97 := a96.bump b 2
  let a98 := a76.plus a97
  let a99 := a27.times a98
  let a100 := a90.times a16
  let a101 := IntWord.const 26
  let a102 := a101.times a6
  let a103 := a37.times (IntWord.const 0x2625a0)
  let a104 := a103.bump b 18
  let a105 := a104.plus a102
  let a106 := a6.times a105
  let a107 := a106.times a15
  let a108 := a82.times a63
  let a109 := a108.times a15
  let a110 := a107.times (IntWord.const 0x2c68af0bb140000)
  let a111 := a110.bump b 2
  let a112 := a111.bump b 2
  let a113 := a112.bump b 1
  let a114 := a113.plus a109
  let a115 := a37.times a47
  let a116 := a115.times a15
  let a117 := a116.bump b 2
  let a118 := a117.minus a92
  let a119 := a6.times a118
  let a120 := a119.times (IntWord.const 0x4563918244f40000)
  let a121 := a120.bump b 18
  let a122 := a121.bump b 2
  let a123 := a114.plus a122
  let a124 := a100.times a123
  let a125 := a124.times (IntWord.const 0x61a80)
  let a126 := a125.bump b 2
  let a127 := a99.plus a126
  let a128 := IntWord.const levy
  let a129 := a128.times a39
  let a130 := IntWord.const 253
  let a131 := IntWord.const 153
  let a132 := a131.times a47
  let a133 := a130.times (IntWord.const 0x9c40)
  let a134 := a133.bump b 1
  let a135 := a134.minus a132
  let a136 := a6.times a135
  let a137 := a136.times (IntWord.const 0x186a0)
  let a138 := a137.bump b 2
  let a139 := a138.bump b 2
  let a140 := a139.minus a58
  let a141 := a129.times a140
  let a142 := a141.times (IntWord.const 0xc722f0ef9d80aad6424d3ad2b7b97ef50f5400000000000000)
  let a143 := a142.bump b 18
  let a144 := a143.bump b 18
  let a145 := a144.bump b 18
  let a146 := a145.bump b 18
  let a147 := a146.bump b 18
  let a148 := a147.bump b 2
  let a149 := a148.bump b 2
  let a150 := a149.bump b 2
  let a151 := a150.bump b 2
  let a152 := a151.bump b 2
  let a153 := a152.bump b 2
  let a154 := a127.minus a153
  IntWord.pass b 126 a154

lemma cell2_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell2 percent levy) (fun u => 0 ≤ case2 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case2,angle,sub_self,add_zero,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![18,2,1]
  let b := 330
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 0x186a0
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 0x7a120
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := p18.mul p15
  have p20 := p19.scale 0x186a0
  have p21 := p20.lift 1
  have p22 := p17.add p21 (by decide +kernel)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p24 := p23.mul p18
  have p25 := p24.mul p18
  have p26 := p22.scale 2
  have p27 := p26.sub p25 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p29 := p6.mul p28
  have p30 := p29.mul p16
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p33 := p32.mul p6
  have p34 := p31.scale 0xc350
  have p35 := p34.lift 0
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p40 := p38.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p42 := p40.mul p41
  have p43 := p42.mul p0
  have p44 := p43.mul p6
  have p45 := p7.sub p40 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p47 := hr 2
  have p48 := p46.mul p47
  have p49 := p5.scale 0x989680
  have p50 := p49.lift 2
  have p51 := p50.sub p48 (by decide +kernel)
  have p52 := p6.mul p51
  have p53 := p52.mul p0
  have p54 := p1.scale 0x989680
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.lift 1
  have p58 := p56.add p57 (by decide +kernel)
  have p59 := p45.mul p58
  have p60 := p44.scale 0x989680
  have p61 := p60.lift 1
  have p62 := p61.lift 2
  have p63 := p62.add p59 (by decide +kernel)
  have p64 := p37.mul p63
  have p65 := p64.mul p16
  have p66 := p6.mul p27
  have p67 := p66.scale 0x4c4b40
  have p68 := p67.lift 2
  have p69 := p65.sub p68 (by decide +kernel)
  have p70 := p36.mul p69
  have p71 := p30.scale 0x43c33c1937564800000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p79 := p78.mul p6
  have p80 := p77.scale 0x2710
  have p81 := p80.lift 0
  have p82 := p81.sub p79 (by decide +kernel)
  have p83 := p6.mul p82
  have p84 := p47.mul p15
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p86 := p85.scale 0x11c37937e08000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 1
  have p90 := p89.sub p18 (by decide +kernel)
  have p91 := p84.lift 1
  have p92 := p90.lift 2
  have p93 := p91.sub p92 (by decide +kernel)
  have p94 := p83.mul p93
  have p95 := p94.mul p15
  have p96 := p95.scale 0x1d1a94a2000
  have p97 := p96.lift 1
  have p98 := p76.add p97 (by decide +kernel)
  have p99 := p27.mul p98
  have p100 := p90.mul p16
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p102 := p101.mul p6
  have p103 := p37.scale 0x2625a0
  have p104 := p103.lift 0
  have p105 := p104.add p102 (by decide +kernel)
  have p106 := p6.mul p105
  have p107 := p106.mul p15
  have p108 := p82.mul p63
  have p109 := p108.mul p15
  have p110 := p107.scale 0x2c68af0bb140000
  have p111 := p110.lift 1
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.add p109 (by decide +kernel)
  have p115 := p37.mul p47
  have p116 := p115.mul p15
  have p117 := p116.lift 1
  have p118 := p117.sub p92 (by decide +kernel)
  have p119 := p6.mul p118
  have p120 := p119.scale 0x4563918244f40000
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p114.add p122 (by decide +kernel)
  have p124 := p100.mul p123
  have p125 := p124.scale 0x61a80
  have p126 := p125.lift 1
  have p127 := p99.add p126 (by decide +kernel)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p129 := p128.mul p39
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p132 := p131.mul p47
  have p133 := p130.scale 0x9c40
  have p134 := p133.lift 2
  have p135 := p134.sub p132 (by decide +kernel)
  have p136 := p6.mul p135
  have p137 := p136.scale 0x186a0
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.sub p58 (by decide +kernel)
  have p141 := p129.mul p140
  have p142 := p141.scale 0xc722f0ef9d80aad6424d3ad2b7b97ef50f5400000000000000
  have p143 := p142.lift 0
  have p144 := p143.lift 0
  have p145 := p144.lift 0
  have p146 := p145.lift 0
  have p147 := p146.lift 0
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 1
  have p153 := p152.lift 1
  have p154 := p127.sub p153 (by decide +kernel)
  refine p154.yes (m:=126) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree2 : Tree 3 :=
  (.leaf 0)

theorem pass2 : tree2.run (check cell2) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result2 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case2 δ z T p :=
  verify cell2 case2 cell2_ok _ pass2 hx sp


def cell3 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 383
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 81 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 0x186a0)
  let a8 := a7.bump b 81
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 0x7a120)
  let a13 := a12.bump b 9
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := IntWord.const 2
  let a20 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times (IntWord.const 0x186a0)
  let a22 := a21.bump b 1
  let a23 := a22.plus a20
  let a24 := a7.bump b 9
  let a25 := a24.plus a0
  let a26 := a23.times a25
  let a27 := a6.times a26
  let a28 := a27.times a20
  let a29 := a18.times (IntWord.const 0x4e20)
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
  let a43 := a39.times (IntWord.const 0x2faf0800)
  let a44 := a43.bump b 1
  let a45 := a44.bump b 1
  let a46 := a45.minus a42
  let a47 := IntWord.const 53
  let a48 := a6.times a47
  let a49 := a48.times a16
  let a50 := IntWord.const 109
  let a51 := IntWord.const 529
  let a52 := a51.times a6
  let a53 := a50.times (IntWord.const 0xc350)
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
  let a64 := IntWord.const 223
  let a65 := a64.times a20
  let a66 := a5.times (IntWord.const 0x989680)
  let a67 := a66.bump b 1
  let a68 := a67.minus a65
  let a69 := a6.times a68
  let a70 := a69.times a0
  let a71 := a1.times (IntWord.const 0x989680)
  let a72 := a71.bump b 81
  let a73 := a72.bump b 1
  let a74 := a70.bump b 9
  let a75 := a73.plus a74
  let a76 := a63.times a75
  let a77 := a62.times (IntWord.const 0x989680)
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
  let a90 := a49.times (IntWord.const 0x152d02c7e14af68000000)
  let a91 := a90.bump b 81
  let a92 := a91.bump b 9
  let a93 := a92.bump b 9
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.bump b 1
  let a97 := a96.bump b 1
  let a98 := a97.plus a89
  let a99 := IntWord.const 803
  let a100 := IntWord.const 19
  let a101 := a100.times a6
  let a102 := a99.times (IntWord.const 0x2710)
  let a103 := a102.bump b 81
  let a104 := a103.minus a101
  let a105 := a6.times a104
  let a106 := a20.times a15
  let a107 := a106.times (IntWord.const 0x4e20)
  let a108 := a107.bump b 9
  let a109 := a108.bump b 1
  let a110 := a109.minus a33
  let a111 := a109.minus a110
  let a112 := a105.times a111
  let a113 := a112.times a15
  let a114 := a113.times (IntWord.const 0x1dcd65000)
  let a115 := a114.bump b 9
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a98.plus a117
  let a119 := a46.times a118
  let a120 := a110.times a16
  let a121 := IntWord.const 26
  let a122 := a121.times a6
  let a123 := a19.times (IntWord.const 0x2625a0)
  let a124 := a123.bump b 81
  let a125 := a124.plus a122
  let a126 := a6.times a125
  let a127 := a126.times a15
  let a128 := a104.times a80
  let a129 := a128.times a15
  let a130 := a127.times (IntWord.const 0x2c68af0bb140000)
  let a131 := a130.bump b 9
  let a132 := a131.bump b 9
  let a133 := a132.bump b 1
  let a134 := a133.plus a129
  let a135 := a19.times a20
  let a136 := a135.times a15
  let a137 := a136.times (IntWord.const 0x4e20)
  let a138 := a137.bump b 9
  let a139 := a138.bump b 1
  let a140 := a139.minus a110
  let a141 := a6.times a140
  let a142 := a134.bump b 1
  let a143 := a141.times (IntWord.const 0xe35fa931a000)
  let a144 := a143.bump b 81
  let a145 := a144.bump b 9
  let a146 := a142.plus a145
  let a147 := a120.times a146
  let a148 := a147.times (IntWord.const 0x9502f90000)
  let a149 := a148.bump b 9
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.bump b 1
  let a153 := a152.bump b 1
  let a154 := a119.plus a153
  let a155 := a33.minus a31
  let a156 := a16.times a15
  let a157 := a155.times a156
  let a158 := a157.times (IntWord.const 0x5e0a1fd2712875988becaad00000000000)
  let a159 := a158.bump b 81
  let a160 := a159.bump b 81
  let a161 := a160.bump b 9
  let a162 := a161.bump b 9
  let a163 := a162.bump b 9
  let a164 := a163.bump b 1
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a154.plus a169
  let a171 := IntWord.const levy
  let a172 := a171.times a57
  let a173 := IntWord.const 253
  let a174 := IntWord.const 153
  let a175 := a174.times a20
  let a176 := a173.times (IntWord.const 0x9c40)
  let a177 := a176.bump b 1
  let a178 := a177.minus a175
  let a179 := a6.times a178
  let a180 := a179.times (IntWord.const 0x186a0)
  let a181 := a180.bump b 9
  let a182 := a181.bump b 9
  let a183 := a182.minus a75
  let a184 := a172.times a183
  let a185 := a184.times (IntWord.const 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000)
  let a186 := a185.bump b 81
  let a187 := a186.bump b 81
  let a188 := a187.bump b 81
  let a189 := a188.bump b 81
  let a190 := a189.bump b 81
  let a191 := a190.bump b 9
  let a192 := a191.bump b 9
  let a193 := a192.bump b 9
  let a194 := a193.bump b 9
  let a195 := a194.bump b 9
  let a196 := a195.bump b 9
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a200.bump b 1
  let a202 := a201.bump b 1
  let a203 := a202.bump b 1
  let a204 := a170.minus a203
  IntWord.pass b 567 a204

lemma cell3_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell3 percent levy) (fun u => 0 ≤ case3 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case3,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![81,9,1]
  let b := 383
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 0x186a0
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 0x7a120
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p20 := hr 2
  have p21 := p19.scale 0x186a0
  have p22 := p21.lift 2
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := p7.lift 1
  have p25 := p24.add p0 (by decide +kernel)
  have p26 := p23.mul p25
  have p27 := p6.mul p26
  have p28 := p27.mul p20
  have p29 := p18.scale 0x4e20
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
  have p43 := p39.scale 0x2faf0800
  have p44 := p43.lift 2
  have p45 := p44.lift 2
  have p46 := p45.sub p42 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p48 := p6.mul p47
  have p49 := p48.mul p16
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p52 := p51.mul p6
  have p53 := p50.scale 0xc350
  have p54 := p53.lift 0
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p58 := p56.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p60 := p58.mul p59
  have p61 := p60.mul p0
  have p62 := p61.mul p6
  have p63 := p7.sub p58 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p65 := p64.mul p20
  have p66 := p5.scale 0x989680
  have p67 := p66.lift 2
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p6.mul p68
  have p70 := p69.mul p0
  have p71 := p1.scale 0x989680
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p70.lift 1
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p62.scale 0x989680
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
  have p90 := p49.scale 0x152d02c7e14af68000000
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.add p89 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p101 := p100.mul p6
  have p102 := p99.scale 0x2710
  have p103 := p102.lift 0
  have p104 := p103.sub p101 (by decide +kernel)
  have p105 := p6.mul p104
  have p106 := p20.mul p15
  have p107 := p106.scale 0x4e20
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p109.sub p33 (by decide +kernel)
  have p111 := p109.sub p110 (by decide +kernel)
  have p112 := p105.mul p111
  have p113 := p112.mul p15
  have p114 := p113.scale 0x1dcd65000
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p98.add p117 (by decide +kernel)
  have p119 := p46.mul p118
  have p120 := p110.mul p16
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p122 := p121.mul p6
  have p123 := p19.scale 0x2625a0
  have p124 := p123.lift 0
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p6.mul p125
  have p127 := p126.mul p15
  have p128 := p104.mul p80
  have p129 := p128.mul p15
  have p130 := p127.scale 0x2c68af0bb140000
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p132.lift 2
  have p134 := p133.add p129 (by decide +kernel)
  have p135 := p19.mul p20
  have p136 := p135.mul p15
  have p137 := p136.scale 0x4e20
  have p138 := p137.lift 1
  have p139 := p138.lift 2
  have p140 := p139.sub p110 (by decide +kernel)
  have p141 := p6.mul p140
  have p142 := p134.lift 2
  have p143 := p141.scale 0xe35fa931a000
  have p144 := p143.lift 0
  have p145 := p144.lift 1
  have p146 := p142.add p145 (by decide +kernel)
  have p147 := p120.mul p146
  have p148 := p147.scale 0x9502f90000
  have p149 := p148.lift 1
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p119.add p153 (by decide +kernel)
  have p155 := p33.sub p31 (by decide +kernel)
  have p156 := p16.mul p15
  have p157 := p155.mul p156
  have p158 := p157.scale 0x5e0a1fd2712875988becaad00000000000
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p154.add p169 (by decide +kernel)
  have p171 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p172 := p171.mul p57
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p175 := p174.mul p20
  have p176 := p173.scale 0x9c40
  have p177 := p176.lift 2
  have p178 := p177.sub p175 (by decide +kernel)
  have p179 := p6.mul p178
  have p180 := p179.scale 0x186a0
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.sub p75 (by decide +kernel)
  have p184 := p172.mul p183
  have p185 := p184.scale 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 0
  have p190 := p189.lift 0
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 1
  have p196 := p195.lift 1
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p200.lift 2
  have p202 := p201.lift 2
  have p203 := p202.lift 2
  have p204 := p170.sub p203 (by decide +kernel)
  refine p204.yes (m:=567) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=81) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree3 : Tree 3 :=
  (.leaf 0x186a0)

theorem pass3 : tree3.run (check cell3) ![(0xb7d,0x1047),(0,0xfa0),(0,0x105b8)] = true := by
  decide +kernel

theorem result3 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0xfa0),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case3 δ z T p :=
  verify cell3 case3 cell3_ok _ pass3 hx sp


def cell8 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 184
  let a0 := IntWord.const 2
  let a1 := IntWord.const 52
  let a2 := IntWord.aff b 15 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := IntWord.const 5
  let a5 := IntWord.const 9
  let a6 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times a6
  let a8 := a4.times (IntWord.const 0x3d090)
  let a9 := a8.bump b 1
  let a10 := a9.minus a7
  let a11 := IntWord.aff b 3 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a12.times a11
  let a14 := a3.times (IntWord.const 0x77359400)
  let a15 := a14.bump b 3
  let a16 := a15.bump b 3
  let a17 := a16.bump b 1
  let a18 := a13.bump b 15
  let a19 := a17.plus a18
  let a20 := a0.times (IntWord.const 0x11c37937e08000)
  let a21 := a20.bump b 15
  let a22 := a21.bump b 3
  let a23 := a22.bump b 3
  let a24 := a23.bump b 1
  let a25 := a24.minus a19
  let a26 := IntWord.const 53
  let a27 := a2.times a26
  let a28 := IntWord.const 109
  let a29 := IntWord.const 529
  let a30 := a29.times a2
  let a31 := a28.times (IntWord.const 0xc350)
  let a32 := a31.bump b 15
  let a33 := a32.plus a30
  let a34 := IntWord.const percent
  let a35 := IntWord.const 1
  let a36 := a34.times a35
  let a37 := IntWord.const 3
  let a38 := a36.times a37
  let a39 := a38.times a11
  let a40 := a39.times a2
  let a41 := IntWord.const 1
  let a42 := a41.times (IntWord.const 0x186a0)
  let a43 := a42.minus a36
  let a44 := a11.times a11
  let a45 := IntWord.const 223
  let a46 := a45.times a6
  let a47 := a41.times (IntWord.const 0x989680)
  let a48 := a47.bump b 1
  let a49 := a48.minus a46
  let a50 := a2.times a49
  let a51 := a50.times a11
  let a52 := a44.times (IntWord.const 0x989680)
  let a53 := a52.bump b 15
  let a54 := a53.bump b 1
  let a55 := a51.bump b 3
  let a56 := a54.plus a55
  let a57 := a43.times a56
  let a58 := a40.times (IntWord.const 0x989680)
  let a59 := a58.bump b 3
  let a60 := a59.bump b 1
  let a61 := a60.plus a57
  let a62 := a0.times a61
  let a63 := a0.times a11
  let a64 := a63.times a11
  let a65 := a63.times (IntWord.const 0x186a0)
  let a66 := a65.bump b 3
  let a67 := a66.plus a64
  let a68 := a2.times a67
  let a69 := a68.times (IntWord.const 0x989680)
  let a70 := a69.bump b 1
  let a71 := a62.minus a70
  let a72 := a33.times a71
  let a73 := a27.times (IntWord.const 0x43c33c1937564800000)
  let a74 := a73.bump b 15
  let a75 := a74.bump b 3
  let a76 := a75.bump b 3
  let a77 := a76.bump b 1
  let a78 := a77.plus a72
  let a79 := a25.times a78
  let a80 := a2.times a19
  let a81 := IntWord.const 19
  let a82 := a81.times a11
  let a83 := a0.times (IntWord.const 0xf4240)
  let a84 := a83.bump b 3
  let a85 := a84.minus a82
  let a86 := a80.times a85
  let a87 := a86.times (IntWord.const 0xde0b6b3a7640000)
  let a88 := a87.bump b 15
  let a89 := a88.bump b 3
  let a90 := a89.bump b 1
  let a91 := a79.plus a90
  let a92 := a19.times (IntWord.const 0x1431e0fae6d7217caa0000000)
  let a93 := a92.bump b 15
  let a94 := a93.bump b 15
  let a95 := a94.bump b 3
  let a96 := a95.bump b 3
  let a97 := a96.bump b 1
  let a98 := a91.minus a97
  let a99 := IntWord.const levy
  let a100 := a99.times a35
  let a101 := IntWord.const 253
  let a102 := IntWord.const 153
  let a103 := a102.times a6
  let a104 := a101.times (IntWord.const 0x9c40)
  let a105 := a104.bump b 1
  let a106 := a105.minus a103
  let a107 := a2.times a106
  let a108 := a107.times (IntWord.const 0x186a0)
  let a109 := a108.bump b 3
  let a110 := a109.bump b 3
  let a111 := a110.minus a56
  let a112 := a100.times a111
  let a113 := a112.times (IntWord.const 0xa968163f0a57b400000)
  let a114 := a113.bump b 15
  let a115 := a114.bump b 15
  let a116 := a115.bump b 3
  let a117 := a116.bump b 3
  let a118 := a117.bump b 1
  let a119 := a98.minus a118
  IntWord.pass b 60 a119

lemma cell8_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell8 percent levy) (fun u => 0 ≤ rebate (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 184
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p6 := hr 2
  have p7 := p5.mul p6
  have p8 := p4.scale 0x3d090
  have p9 := p8.lift 2
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p12.mul p11
  have p14 := p3.scale 0x77359400
  have p15 := p14.lift 1
  have p16 := p15.lift 1
  have p17 := p16.lift 2
  have p18 := p13.lift 0
  have p19 := p17.add p18 (by decide +kernel)
  have p20 := p0.scale 0x11c37937e08000
  have p21 := p20.lift 0
  have p22 := p21.lift 1
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.sub p19 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p27 := p2.mul p26
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p28.scale 0xc350
  have p32 := p31.lift 0
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p36 := p34.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p38 := p36.mul p37
  have p39 := p38.mul p11
  have p40 := p39.mul p2
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p42 := p41.scale 0x186a0
  have p43 := p42.sub p36 (by decide +kernel)
  have p44 := p11.mul p11
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p46 := p45.mul p6
  have p47 := p41.scale 0x989680
  have p48 := p47.lift 2
  have p49 := p48.sub p46 (by decide +kernel)
  have p50 := p2.mul p49
  have p51 := p50.mul p11
  have p52 := p44.scale 0x989680
  have p53 := p52.lift 0
  have p54 := p53.lift 2
  have p55 := p51.lift 1
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p43.mul p56
  have p58 := p40.scale 0x989680
  have p59 := p58.lift 1
  have p60 := p59.lift 2
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p0.mul p61
  have p63 := p0.mul p11
  have p64 := p63.mul p11
  have p65 := p63.scale 0x186a0
  have p66 := p65.lift 1
  have p67 := p66.add p64 (by decide +kernel)
  have p68 := p2.mul p67
  have p69 := p68.scale 0x989680
  have p70 := p69.lift 2
  have p71 := p62.sub p70 (by decide +kernel)
  have p72 := p33.mul p71
  have p73 := p27.scale 0x43c33c1937564800000
  have p74 := p73.lift 0
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.lift 2
  have p78 := p77.add p72 (by decide +kernel)
  have p79 := p25.mul p78
  have p80 := p2.mul p19
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p82 := p81.mul p11
  have p83 := p0.scale 0xf4240
  have p84 := p83.lift 1
  have p85 := p84.sub p82 (by decide +kernel)
  have p86 := p80.mul p85
  have p87 := p86.scale 0xde0b6b3a7640000
  have p88 := p87.lift 0
  have p89 := p88.lift 1
  have p90 := p89.lift 2
  have p91 := p79.add p90 (by decide +kernel)
  have p92 := p19.scale 0x1431e0fae6d7217caa0000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p100 := p99.mul p35
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p102 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p103 := p102.mul p6
  have p104 := p101.scale 0x9c40
  have p105 := p104.lift 2
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p2.mul p106
  have p108 := p107.scale 0x186a0
  have p109 := p108.lift 1
  have p110 := p109.lift 1
  have p111 := p110.sub p56 (by decide +kernel)
  have p112 := p100.mul p111
  have p113 := p112.scale 0xa968163f0a57b400000
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p98.sub p118 (by decide +kernel)
  refine p119.yes (m:=60) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree8 : Tree 3 :=
  (Bits.readTree 1 0x393a411d0002200251c2)

theorem pass8 : tree8.run (check cell8) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result8 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ rebate δ z T p :=
  verify cell8 rebate cell8_ok _ pass8 hx sp


def cell0 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 674
  let a0 := IntWord.aff b 13 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 0x2625a0)
  let a5 := a4.bump b 13
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 221 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 0x186a0)
  let a10 := a9.bump b 221
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 0x7a120)
  let a15 := a14.bump b 13
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 17
  let a21 := a20.times a0
  let a22 := a21.times a0
  let a23 := IntWord.const 23
  let a24 := a23.times a8
  let a25 := a24.times a0
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.bump b 221
  let a28 := a25.times (IntWord.const 5)
  let a29 := a28.bump b 13
  let a30 := a27.plus a29
  let a31 := IntWord.const 11
  let a32 := a31.times a8
  let a33 := a32.times a8
  let a34 := IntWord.const 14
  let a35 := a34.times a0
  let a36 := IntWord.const 49
  let a37 := a36.times a0
  let a38 := a37.times a0
  let a39 := a35.times (IntWord.const 0x186a0)
  let a40 := a39.bump b 13
  let a41 := a40.minus a38
  let a42 := a33.times a41
  let a43 := a30.times (IntWord.const 0x3b9aca00)
  let a44 := a43.bump b 221
  let a45 := a44.minus a42
  let a46 := IntWord.const 41
  let a47 := a46.times a8
  let a48 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.bump b 1
  let a52 := a51.bump b 1
  let a53 := a50.times (IntWord.const 0x2710)
  let a54 := a53.bump b 221
  let a55 := a54.bump b 13
  let a56 := a55.bump b 13
  let a57 := a52.plus a56
  let a58 := a17.times a57
  let a59 := IntWord.const 19
  let a60 := a59.times a48
  let a61 := a46.times (IntWord.const 0x9c40)
  let a62 := a61.bump b 1
  let a63 := a62.minus a60
  let a64 := IntWord.const 8
  let a65 := a64.times a0
  let a66 := a63.times (IntWord.const 5)
  let a67 := a66.bump b 13
  let a68 := a65.times (IntWord.const 8)
  let a69 := a68.bump b 1
  let a70 := a67.minus a69
  let a71 := a70.times a8
  let a72 := IntWord.const 2
  let a73 := a72.times (IntWord.const 0x186a0)
  let a74 := a73.bump b 1
  let a75 := a74.plus a48
  let a76 := a9.bump b 13
  let a77 := a76.plus a0
  let a78 := a75.times a77
  let a79 := a71.times a78
  let a80 := a79.times a48
  let a81 := a58.bump b 1
  let a82 := a80.times (IntWord.const 0x61a8)
  let a83 := a82.bump b 221
  let a84 := a83.bump b 221
  let a85 := a84.bump b 13
  let a86 := a81.plus a85
  let a87 := a17.times (IntWord.const 0x3635c9adc5dea00000)
  let a88 := a87.bump b 221
  let a89 := a88.bump b 221
  let a90 := a89.bump b 13
  let a91 := a90.bump b 13
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.minus a86
  let a96 := a0.times a95
  let a97 := a96.times a17
  let a98 := a19.times (IntWord.const 0x16bcc41e90000)
  let a99 := a98.bump b 221
  let a100 := a99.bump b 221
  let a101 := a100.bump b 13
  let a102 := a101.bump b 1
  let a103 := a102.bump b 1
  let a104 := a103.bump b 1
  let a105 := a104.plus a97
  let a106 := IntWord.const 29
  let a107 := a106.times a96
  let a108 := a107.times a96
  let a109 := a105.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a110 := a109.bump b 221
  let a111 := a110.bump b 221
  let a112 := a111.bump b 13
  let a113 := a112.bump b 13
  let a114 := a113.bump b 13
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.minus a108
  let a119 := IntWord.const 53
  let a120 := a8.times a119
  let a121 := a120.times a18
  let a122 := IntWord.const 109
  let a123 := IntWord.const 529
  let a124 := a123.times a8
  let a125 := a122.times (IntWord.const 0xc350)
  let a126 := a125.bump b 221
  let a127 := a126.plus a124
  let a128 := IntWord.const percent
  let a129 := IntWord.const 1
  let a130 := a128.times a129
  let a131 := IntWord.const 3
  let a132 := a130.times a131
  let a133 := a132.times a0
  let a134 := a133.times a8
  let a135 := a9.minus a130
  let a136 := a0.times a0
  let a137 := IntWord.const 223
  let a138 := a137.times a48
  let a139 := a7.times (IntWord.const 0x989680)
  let a140 := a139.bump b 1
  let a141 := a140.minus a138
  let a142 := a8.times a141
  let a143 := a142.times a0
  let a144 := a136.times (IntWord.const 0x989680)
  let a145 := a144.bump b 221
  let a146 := a145.bump b 1
  let a147 := a143.bump b 13
  let a148 := a146.plus a147
  let a149 := a135.times a148
  let a150 := a134.times (IntWord.const 0x989680)
  let a151 := a150.bump b 13
  let a152 := a151.bump b 1
  let a153 := a152.plus a149
  let a154 := a72.times a153
  let a155 := a154.times a18
  let a156 := a8.times a118
  let a157 := a155.times (IntWord.const 0xc097ce7bc90715b34b9f1000000000)
  let a158 := a157.bump b 221
  let a159 := a158.bump b 221
  let a160 := a159.bump b 221
  let a161 := a160.bump b 221
  let a162 := a161.bump b 13
  let a163 := a162.bump b 13
  let a164 := a163.bump b 13
  let a165 := a164.bump b 13
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.minus a156
  let a172 := a127.times a171
  let a173 := a121.times (IntWord.const 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000)
  let a174 := a173.bump b 221
  let a175 := a174.bump b 221
  let a176 := a175.bump b 221
  let a177 := a176.bump b 221
  let a178 := a177.bump b 221
  let a179 := a178.bump b 13
  let a180 := a179.bump b 13
  let a181 := a180.bump b 13
  let a182 := a181.bump b 13
  let a183 := a182.bump b 13
  let a184 := a183.bump b 13
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.bump b 1
  let a188 := a187.bump b 1
  let a189 := a188.bump b 1
  let a190 := a189.bump b 1
  let a191 := a190.plus a172
  let a192 := IntWord.const 803
  let a193 := IntWord.const 19
  let a194 := a193.times a8
  let a195 := a192.times (IntWord.const 0x2710)
  let a196 := a195.bump b 221
  let a197 := a196.minus a194
  let a198 := a8.times a197
  let a199 := a48.times a17
  let a200 := IntWord.const 0
  let a201 := a200.times (IntWord.const 0x3c2f7086aed236c807a1b5000000000)
  let a202 := a201.bump b 221
  let a203 := a202.bump b 221
  let a204 := a203.bump b 221
  let a205 := a204.bump b 13
  let a206 := a205.bump b 13
  let a207 := a206.bump b 13
  let a208 := a207.bump b 13
  let a209 := a208.bump b 1
  let a210 := a209.bump b 1
  let a211 := a210.bump b 1
  let a212 := a211.minus a96
  let a213 := a199.times (IntWord.const 0x3635c9adc5dea00000)
  let a214 := a213.bump b 221
  let a215 := a214.bump b 221
  let a216 := a215.bump b 13
  let a217 := a216.bump b 13
  let a218 := a217.bump b 13
  let a219 := a218.bump b 1
  let a220 := a219.bump b 1
  let a221 := a220.minus a212
  let a222 := a198.times a221
  let a223 := a222.times a17
  let a224 := a223.times (IntWord.const 0x6765c793fa10079d0000000)
  let a225 := a224.bump b 221
  let a226 := a225.bump b 221
  let a227 := a226.bump b 13
  let a228 := a227.bump b 13
  let a229 := a228.bump b 13
  let a230 := a229.bump b 1
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a191.plus a232
  let a234 := a118.times a233
  let a235 := a212.times a18
  let a236 := IntWord.const 26
  let a237 := a236.times a8
  let a238 := a72.times (IntWord.const 0x2625a0)
  let a239 := a238.bump b 221
  let a240 := a239.plus a237
  let a241 := a8.times a240
  let a242 := a241.times a17
  let a243 := a197.times a153
  let a244 := a243.times a17
  let a245 := a242.times (IntWord.const 0x2c68af0bb140000)
  let a246 := a245.bump b 13
  let a247 := a246.bump b 13
  let a248 := a247.bump b 1
  let a249 := a248.plus a244
  let a250 := a72.times a48
  let a251 := a250.times a17
  let a252 := a251.times (IntWord.const 0x3635c9adc5dea00000)
  let a253 := a252.bump b 221
  let a254 := a253.bump b 221
  let a255 := a254.bump b 13
  let a256 := a255.bump b 13
  let a257 := a256.bump b 13
  let a258 := a257.bump b 1
  let a259 := a258.bump b 1
  let a260 := a259.minus a212
  let a261 := a8.times a260
  let a262 := a249.times (IntWord.const 200)
  let a263 := a262.bump b 221
  let a264 := a263.bump b 13
  let a265 := a264.bump b 1
  let a266 := a265.bump b 1
  let a267 := a266.plus a261
  let a268 := a235.times a267
  let a269 := a268.times (IntWord.const 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000)
  let a270 := a269.bump b 221
  let a271 := a270.bump b 221
  let a272 := a271.bump b 221
  let a273 := a272.bump b 221
  let a274 := a273.bump b 221
  let a275 := a274.bump b 13
  let a276 := a275.bump b 13
  let a277 := a276.bump b 13
  let a278 := a277.bump b 13
  let a279 := a278.bump b 13
  let a280 := a279.bump b 13
  let a281 := a280.bump b 1
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a283.bump b 1
  let a285 := a284.bump b 1
  let a286 := a285.bump b 1
  let a287 := a234.plus a286
  let a288 := a0.times a17
  let a289 := a288.times (IntWord.const 0x3635c9adc5dea00000)
  let a290 := a289.bump b 221
  let a291 := a290.bump b 221
  let a292 := a291.bump b 13
  let a293 := a292.bump b 13
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a96.minus a296
  let a298 := a18.times a17
  let a299 := a297.times a298
  let a300 := a299.times (IntWord.const 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000)
  let a301 := a300.bump b 221
  let a302 := a301.bump b 221
  let a303 := a302.bump b 221
  let a304 := a303.bump b 221
  let a305 := a304.bump b 221
  let a306 := a305.bump b 221
  let a307 := a306.bump b 221
  let a308 := a307.bump b 221
  let a309 := a308.bump b 13
  let a310 := a309.bump b 13
  let a311 := a310.bump b 13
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
  let a327 := a287.plus a326
  let a328 := IntWord.const levy
  let a329 := a328.times a129
  let a330 := IntWord.const 253
  let a331 := IntWord.const 153
  let a332 := a331.times a48
  let a333 := a330.times (IntWord.const 0x9c40)
  let a334 := a333.bump b 1
  let a335 := a334.minus a332
  let a336 := a8.times a335
  let a337 := a336.times (IntWord.const 0x186a0)
  let a338 := a337.bump b 13
  let a339 := a338.bump b 13
  let a340 := a339.minus a148
  let a341 := a329.times a340
  let a342 := a341.times (IntWord.const 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000)
  let a343 := a342.bump b 221
  let a344 := a343.bump b 221
  let a345 := a344.bump b 221
  let a346 := a345.bump b 221
  let a347 := a346.bump b 221
  let a348 := a347.bump b 221
  let a349 := a348.bump b 221
  let a350 := a349.bump b 221
  let a351 := a350.bump b 221
  let a352 := a351.bump b 221
  let a353 := a352.bump b 221
  let a354 := a353.bump b 221
  let a355 := a354.bump b 221
  let a356 := a355.bump b 13
  let a357 := a356.bump b 13
  let a358 := a357.bump b 13
  let a359 := a358.bump b 13
  let a360 := a359.bump b 13
  let a361 := a360.bump b 13
  let a362 := a361.bump b 13
  let a363 := a362.bump b 13
  let a364 := a363.bump b 13
  let a365 := a364.bump b 13
  let a366 := a365.bump b 13
  let a367 := a366.bump b 13
  let a368 := a367.bump b 13
  let a369 := a368.bump b 13
  let a370 := a369.bump b 1
  let a371 := a370.bump b 1
  let a372 := a371.bump b 1
  let a373 := a372.bump b 1
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a375.bump b 1
  let a377 := a376.bump b 1
  let a378 := a377.bump b 1
  let a379 := a378.bump b 1
  let a380 := a379.bump b 1
  let a381 := a327.minus a380
  IntWord.pass b 0xcf3 a381

lemma cell0_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell0 percent levy) (fun u => 0 ≤ case0 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case0,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![221,13,1]
  let b := 674
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 0x2625a0
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 0x186a0
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 0x7a120
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p21.mul p0
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p24 := p23.mul p8
  have p25 := p24.mul p0
  have p26 := p22.scale 2
  have p27 := p26.lift 0
  have p28 := p25.scale 5
  have p29 := p28.lift 1
  have p30 := p27.add p29 (by decide +kernel)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p32 := p31.mul p8
  have p33 := p32.mul p8
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p35 := p34.mul p0
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p37 := p36.mul p0
  have p38 := p37.mul p0
  have p39 := p35.scale 0x186a0
  have p40 := p39.lift 1
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p33.mul p41
  have p43 := p30.scale 0x3b9aca00
  have p44 := p43.lift 0
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p8
  have p48 := hr 2
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.lift 2
  have p52 := p51.lift 2
  have p53 := p50.scale 0x2710
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.lift 1
  have p57 := p52.add p56 (by decide +kernel)
  have p58 := p17.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p60 := p59.mul p48
  have p61 := p46.scale 0x9c40
  have p62 := p61.lift 2
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p65 := p64.mul p0
  have p66 := p63.scale 5
  have p67 := p66.lift 1
  have p68 := p65.scale 8
  have p69 := p68.lift 2
  have p70 := p67.sub p69 (by decide +kernel)
  have p71 := p70.mul p8
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p73 := p72.scale 0x186a0
  have p74 := p73.lift 2
  have p75 := p74.add p48 (by decide +kernel)
  have p76 := p9.lift 1
  have p77 := p76.add p0 (by decide +kernel)
  have p78 := p75.mul p77
  have p79 := p71.mul p78
  have p80 := p79.mul p48
  have p81 := p58.lift 2
  have p82 := p80.scale 0x61a8
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p81.add p85 (by decide +kernel)
  have p87 := p17.scale 0x3635c9adc5dea00000
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.sub p86 (by decide +kernel)
  have p96 := p0.mul p95
  have p97 := p96.mul p17
  have p98 := p19.scale 0x16bcc41e90000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.add p97 (by decide +kernel)
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p107 := p106.mul p96
  have p108 := p107.mul p96
  have p109 := p105.scale 0x33b2e3c9fd0803ce8000000
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 1
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p117.sub p108 (by decide +kernel)
  have p119 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p120 := p8.mul p119
  have p121 := p120.mul p18
  have p122 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p123 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p124 := p123.mul p8
  have p125 := p122.scale 0xc350
  have p126 := p125.lift 0
  have p127 := p126.add p124 (by decide +kernel)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p130 := p128.mul p129
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p132 := p130.mul p131
  have p133 := p132.mul p0
  have p134 := p133.mul p8
  have p135 := p9.sub p130 (by decide +kernel)
  have p136 := p0.mul p0
  have p137 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p138 := p137.mul p48
  have p139 := p7.scale 0x989680
  have p140 := p139.lift 2
  have p141 := p140.sub p138 (by decide +kernel)
  have p142 := p8.mul p141
  have p143 := p142.mul p0
  have p144 := p136.scale 0x989680
  have p145 := p144.lift 0
  have p146 := p145.lift 2
  have p147 := p143.lift 1
  have p148 := p146.add p147 (by decide +kernel)
  have p149 := p135.mul p148
  have p150 := p134.scale 0x989680
  have p151 := p150.lift 1
  have p152 := p151.lift 2
  have p153 := p152.add p149 (by decide +kernel)
  have p154 := p72.mul p153
  have p155 := p154.mul p18
  have p156 := p8.mul p118
  have p157 := p155.scale 0xc097ce7bc90715b34b9f1000000000
  have p158 := p157.lift 0
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 0
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.sub p156 (by decide +kernel)
  have p172 := p127.mul p171
  have p173 := p121.scale 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 1
  have p180 := p179.lift 1
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 2
  have p191 := p190.add p172 (by decide +kernel)
  have p192 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p193 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p194 := p193.mul p8
  have p195 := p192.scale 0x2710
  have p196 := p195.lift 0
  have p197 := p196.sub p194 (by decide +kernel)
  have p198 := p8.mul p197
  have p199 := p48.mul p17
  have p200 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p201 := p200.scale 0x3c2f7086aed236c807a1b5000000000
  have p202 := p201.lift 0
  have p203 := p202.lift 0
  have p204 := p203.lift 0
  have p205 := p204.lift 1
  have p206 := p205.lift 1
  have p207 := p206.lift 1
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p209.lift 2
  have p211 := p210.lift 2
  have p212 := p211.sub p96 (by decide +kernel)
  have p213 := p199.scale 0x3635c9adc5dea00000
  have p214 := p213.lift 0
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p220.sub p212 (by decide +kernel)
  have p222 := p198.mul p221
  have p223 := p222.mul p17
  have p224 := p223.scale 0x6765c793fa10079d0000000
  have p225 := p224.lift 0
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.lift 2
  have p232 := p231.lift 2
  have p233 := p191.add p232 (by decide +kernel)
  have p234 := p118.mul p233
  have p235 := p212.mul p18
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p237 := p236.mul p8
  have p238 := p72.scale 0x2625a0
  have p239 := p238.lift 0
  have p240 := p239.add p237 (by decide +kernel)
  have p241 := p8.mul p240
  have p242 := p241.mul p17
  have p243 := p197.mul p153
  have p244 := p243.mul p17
  have p245 := p242.scale 0x2c68af0bb140000
  have p246 := p245.lift 1
  have p247 := p246.lift 1
  have p248 := p247.lift 2
  have p249 := p248.add p244 (by decide +kernel)
  have p250 := p72.mul p48
  have p251 := p250.mul p17
  have p252 := p251.scale 0x3635c9adc5dea00000
  have p253 := p252.lift 0
  have p254 := p253.lift 0
  have p255 := p254.lift 1
  have p256 := p255.lift 1
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p259.sub p212 (by decide +kernel)
  have p261 := p8.mul p260
  have p262 := p249.scale 200
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 2
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p235.mul p267
  have p269 := p268.scale 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000
  have p270 := p269.lift 0
  have p271 := p270.lift 0
  have p272 := p271.lift 0
  have p273 := p272.lift 0
  have p274 := p273.lift 0
  have p275 := p274.lift 1
  have p276 := p275.lift 1
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 1
  have p280 := p279.lift 1
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p284.lift 2
  have p286 := p285.lift 2
  have p287 := p234.add p286 (by decide +kernel)
  have p288 := p0.mul p17
  have p289 := p288.scale 0x3635c9adc5dea00000
  have p290 := p289.lift 0
  have p291 := p290.lift 0
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p96.sub p296 (by decide +kernel)
  have p298 := p18.mul p17
  have p299 := p297.mul p298
  have p300 := p299.scale 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000
  have p301 := p300.lift 0
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 0
  have p306 := p305.lift 0
  have p307 := p306.lift 0
  have p308 := p307.lift 0
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 1
  have p313 := p312.lift 1
  have p314 := p313.lift 1
  have p315 := p314.lift 1
  have p316 := p315.lift 1
  have p317 := p316.lift 1
  have p318 := p317.lift 2
  have p319 := p318.lift 2
  have p320 := p319.lift 2
  have p321 := p320.lift 2
  have p322 := p321.lift 2
  have p323 := p322.lift 2
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 2
  have p327 := p287.add p326 (by decide +kernel)
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p329 := p328.mul p129
  have p330 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p332 := p331.mul p48
  have p333 := p330.scale 0x9c40
  have p334 := p333.lift 2
  have p335 := p334.sub p332 (by decide +kernel)
  have p336 := p8.mul p335
  have p337 := p336.scale 0x186a0
  have p338 := p337.lift 1
  have p339 := p338.lift 1
  have p340 := p339.sub p148 (by decide +kernel)
  have p341 := p329.mul p340
  have p342 := p341.scale 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000
  have p343 := p342.lift 0
  have p344 := p343.lift 0
  have p345 := p344.lift 0
  have p346 := p345.lift 0
  have p347 := p346.lift 0
  have p348 := p347.lift 0
  have p349 := p348.lift 0
  have p350 := p349.lift 0
  have p351 := p350.lift 0
  have p352 := p351.lift 0
  have p353 := p352.lift 0
  have p354 := p353.lift 0
  have p355 := p354.lift 0
  have p356 := p355.lift 1
  have p357 := p356.lift 1
  have p358 := p357.lift 1
  have p359 := p358.lift 1
  have p360 := p359.lift 1
  have p361 := p360.lift 1
  have p362 := p361.lift 1
  have p363 := p362.lift 1
  have p364 := p363.lift 1
  have p365 := p364.lift 1
  have p366 := p365.lift 1
  have p367 := p366.lift 1
  have p368 := p367.lift 1
  have p369 := p368.lift 1
  have p370 := p369.lift 2
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 2
  have p376 := p375.lift 2
  have p377 := p376.lift 2
  have p378 := p377.lift 2
  have p379 := p378.lift 2
  have p380 := p379.lift 2
  have p381 := p327.sub p380 (by decide +kernel)
  refine p381.yes (m:=0xcf3) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=221) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree0 : Tree 3 :=
  (Bits.readTree 5 0x12a06b55006f4b7ef0daf73f825c410c0000f8006f1080348020789005a00416e1e4b58201e84940000380105b8600cc006f544000100251c2)

theorem pass0 : tree0.run (check cell0) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result0 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case0 δ z T p :=
  verify cell0 case0 cell0_ok _ pass0 hx sp


def cell1 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 674
  let a0 := IntWord.aff b 13 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 0x2625a0)
  let a5 := a4.bump b 13
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 221 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 0x186a0)
  let a10 := a9.bump b 221
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 0x7a120)
  let a15 := a14.bump b 13
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 17
  let a21 := a20.times a0
  let a22 := a21.times a0
  let a23 := IntWord.const 23
  let a24 := a23.times a8
  let a25 := a24.times a0
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.bump b 221
  let a28 := a25.times (IntWord.const 5)
  let a29 := a28.bump b 13
  let a30 := a27.plus a29
  let a31 := IntWord.const 11
  let a32 := a31.times a8
  let a33 := a32.times a8
  let a34 := IntWord.const 14
  let a35 := a34.times a0
  let a36 := IntWord.const 49
  let a37 := a36.times a0
  let a38 := a37.times a0
  let a39 := a35.times (IntWord.const 0x186a0)
  let a40 := a39.bump b 13
  let a41 := a40.minus a38
  let a42 := a33.times a41
  let a43 := a30.times (IntWord.const 0x3b9aca00)
  let a44 := a43.bump b 221
  let a45 := a44.minus a42
  let a46 := IntWord.const 41
  let a47 := a46.times a8
  let a48 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.bump b 1
  let a52 := a51.bump b 1
  let a53 := a50.times (IntWord.const 0x2710)
  let a54 := a53.bump b 221
  let a55 := a54.bump b 13
  let a56 := a55.bump b 13
  let a57 := a52.plus a56
  let a58 := a17.times a57
  let a59 := IntWord.const 19
  let a60 := a59.times a48
  let a61 := a46.times (IntWord.const 0x9c40)
  let a62 := a61.bump b 1
  let a63 := a62.minus a60
  let a64 := IntWord.const 8
  let a65 := a64.times a0
  let a66 := a63.times (IntWord.const 5)
  let a67 := a66.bump b 13
  let a68 := a65.times (IntWord.const 8)
  let a69 := a68.bump b 1
  let a70 := a67.minus a69
  let a71 := a70.times a8
  let a72 := IntWord.const 2
  let a73 := a72.times (IntWord.const 0x186a0)
  let a74 := a73.bump b 1
  let a75 := a74.plus a48
  let a76 := a9.bump b 13
  let a77 := a76.plus a0
  let a78 := a75.times a77
  let a79 := a71.times a78
  let a80 := a79.times a48
  let a81 := a58.bump b 1
  let a82 := a80.times (IntWord.const 0x61a8)
  let a83 := a82.bump b 221
  let a84 := a83.bump b 221
  let a85 := a84.bump b 13
  let a86 := a81.plus a85
  let a87 := a17.times (IntWord.const 0x3635c9adc5dea00000)
  let a88 := a87.bump b 221
  let a89 := a88.bump b 221
  let a90 := a89.bump b 13
  let a91 := a90.bump b 13
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.minus a86
  let a96 := a0.times a95
  let a97 := a8.times a78
  let a98 := a97.times a48
  let a99 := a98.times (IntWord.const 0xb1a2bc2ec50000)
  let a100 := a99.bump b 221
  let a101 := a100.bump b 221
  let a102 := a101.bump b 13
  let a103 := a102.bump b 13
  let a104 := a103.bump b 13
  let a105 := a104.bump b 1
  let a106 := a96.minus a105
  let a107 := a106.times a17
  let a108 := a19.times (IntWord.const 0x16bcc41e90000)
  let a109 := a108.bump b 221
  let a110 := a109.bump b 221
  let a111 := a110.bump b 13
  let a112 := a111.bump b 1
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.plus a107
  let a116 := IntWord.const 29
  let a117 := a116.times a106
  let a118 := a117.times a106
  let a119 := a115.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a120 := a119.bump b 221
  let a121 := a120.bump b 221
  let a122 := a121.bump b 13
  let a123 := a122.bump b 13
  let a124 := a123.bump b 13
  let a125 := a124.bump b 1
  let a126 := a125.bump b 1
  let a127 := a126.bump b 1
  let a128 := a127.minus a118
  let a129 := IntWord.const 53
  let a130 := a8.times a129
  let a131 := a130.times a18
  let a132 := IntWord.const 109
  let a133 := IntWord.const 529
  let a134 := a133.times a8
  let a135 := a132.times (IntWord.const 0xc350)
  let a136 := a135.bump b 221
  let a137 := a136.plus a134
  let a138 := IntWord.const percent
  let a139 := IntWord.const 1
  let a140 := a138.times a139
  let a141 := IntWord.const 3
  let a142 := a140.times a141
  let a143 := a142.times a0
  let a144 := a143.times a8
  let a145 := a9.minus a140
  let a146 := a0.times a0
  let a147 := IntWord.const 223
  let a148 := a147.times a48
  let a149 := a7.times (IntWord.const 0x989680)
  let a150 := a149.bump b 1
  let a151 := a150.minus a148
  let a152 := a8.times a151
  let a153 := a152.times a0
  let a154 := a146.times (IntWord.const 0x989680)
  let a155 := a154.bump b 221
  let a156 := a155.bump b 1
  let a157 := a153.bump b 13
  let a158 := a156.plus a157
  let a159 := a145.times a158
  let a160 := a144.times (IntWord.const 0x989680)
  let a161 := a160.bump b 13
  let a162 := a161.bump b 1
  let a163 := a162.plus a159
  let a164 := a72.times a163
  let a165 := a164.times a18
  let a166 := a8.times a128
  let a167 := a165.times (IntWord.const 0xc097ce7bc90715b34b9f1000000000)
  let a168 := a167.bump b 221
  let a169 := a168.bump b 221
  let a170 := a169.bump b 221
  let a171 := a170.bump b 221
  let a172 := a171.bump b 13
  let a173 := a172.bump b 13
  let a174 := a173.bump b 13
  let a175 := a174.bump b 13
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a177.bump b 1
  let a179 := a178.bump b 1
  let a180 := a179.bump b 1
  let a181 := a180.minus a166
  let a182 := a137.times a181
  let a183 := a131.times (IntWord.const 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000)
  let a184 := a183.bump b 221
  let a185 := a184.bump b 221
  let a186 := a185.bump b 221
  let a187 := a186.bump b 221
  let a188 := a187.bump b 221
  let a189 := a188.bump b 13
  let a190 := a189.bump b 13
  let a191 := a190.bump b 13
  let a192 := a191.bump b 13
  let a193 := a192.bump b 13
  let a194 := a193.bump b 13
  let a195 := a194.bump b 1
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a200.plus a182
  let a202 := IntWord.const 803
  let a203 := IntWord.const 19
  let a204 := a203.times a8
  let a205 := a202.times (IntWord.const 0x2710)
  let a206 := a205.bump b 221
  let a207 := a206.minus a204
  let a208 := a8.times a207
  let a209 := a48.times a17
  let a210 := a209.times (IntWord.const 0x3635c9adc5dea00000)
  let a211 := a210.bump b 221
  let a212 := a211.bump b 221
  let a213 := a212.bump b 13
  let a214 := a213.bump b 13
  let a215 := a214.bump b 13
  let a216 := a215.bump b 1
  let a217 := a216.bump b 1
  let a218 := a217.minus a106
  let a219 := a217.minus a218
  let a220 := a208.times a219
  let a221 := a220.times a17
  let a222 := a221.times (IntWord.const 0x6765c793fa10079d0000000)
  let a223 := a222.bump b 221
  let a224 := a223.bump b 221
  let a225 := a224.bump b 13
  let a226 := a225.bump b 13
  let a227 := a226.bump b 13
  let a228 := a227.bump b 1
  let a229 := a228.bump b 1
  let a230 := a229.bump b 1
  let a231 := a201.plus a230
  let a232 := a128.times a231
  let a233 := a218.times a18
  let a234 := IntWord.const 26
  let a235 := a234.times a8
  let a236 := a72.times (IntWord.const 0x2625a0)
  let a237 := a236.bump b 221
  let a238 := a237.plus a235
  let a239 := a8.times a238
  let a240 := a239.times a17
  let a241 := a207.times a163
  let a242 := a241.times a17
  let a243 := a240.times (IntWord.const 0x2c68af0bb140000)
  let a244 := a243.bump b 13
  let a245 := a244.bump b 13
  let a246 := a245.bump b 1
  let a247 := a246.plus a242
  let a248 := a72.times a48
  let a249 := a248.times a17
  let a250 := a249.times (IntWord.const 0x3635c9adc5dea00000)
  let a251 := a250.bump b 221
  let a252 := a251.bump b 221
  let a253 := a252.bump b 13
  let a254 := a253.bump b 13
  let a255 := a254.bump b 13
  let a256 := a255.bump b 1
  let a257 := a256.bump b 1
  let a258 := a257.minus a218
  let a259 := a8.times a258
  let a260 := a247.times (IntWord.const 200)
  let a261 := a260.bump b 221
  let a262 := a261.bump b 13
  let a263 := a262.bump b 1
  let a264 := a263.bump b 1
  let a265 := a264.plus a259
  let a266 := a233.times a265
  let a267 := a266.times (IntWord.const 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000)
  let a268 := a267.bump b 221
  let a269 := a268.bump b 221
  let a270 := a269.bump b 221
  let a271 := a270.bump b 221
  let a272 := a271.bump b 221
  let a273 := a272.bump b 13
  let a274 := a273.bump b 13
  let a275 := a274.bump b 13
  let a276 := a275.bump b 13
  let a277 := a276.bump b 13
  let a278 := a277.bump b 13
  let a279 := a278.bump b 1
  let a280 := a279.bump b 1
  let a281 := a280.bump b 1
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a283.bump b 1
  let a285 := a232.plus a284
  let a286 := a0.times a17
  let a287 := a286.times (IntWord.const 0x3635c9adc5dea00000)
  let a288 := a287.bump b 221
  let a289 := a288.bump b 221
  let a290 := a289.bump b 13
  let a291 := a290.bump b 13
  let a292 := a291.bump b 1
  let a293 := a292.bump b 1
  let a294 := a293.bump b 1
  let a295 := a106.minus a294
  let a296 := a18.times a17
  let a297 := a295.times a296
  let a298 := a297.times (IntWord.const 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000)
  let a299 := a298.bump b 221
  let a300 := a299.bump b 221
  let a301 := a300.bump b 221
  let a302 := a301.bump b 221
  let a303 := a302.bump b 221
  let a304 := a303.bump b 221
  let a305 := a304.bump b 221
  let a306 := a305.bump b 221
  let a307 := a306.bump b 13
  let a308 := a307.bump b 13
  let a309 := a308.bump b 13
  let a310 := a309.bump b 13
  let a311 := a310.bump b 13
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 1
  let a317 := a316.bump b 1
  let a318 := a317.bump b 1
  let a319 := a318.bump b 1
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a321.bump b 1
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a285.plus a324
  let a326 := IntWord.const levy
  let a327 := a326.times a139
  let a328 := IntWord.const 253
  let a329 := IntWord.const 153
  let a330 := a329.times a48
  let a331 := a328.times (IntWord.const 0x9c40)
  let a332 := a331.bump b 1
  let a333 := a332.minus a330
  let a334 := a8.times a333
  let a335 := a334.times (IntWord.const 0x186a0)
  let a336 := a335.bump b 13
  let a337 := a336.bump b 13
  let a338 := a337.minus a158
  let a339 := a327.times a338
  let a340 := a339.times (IntWord.const 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000)
  let a341 := a340.bump b 221
  let a342 := a341.bump b 221
  let a343 := a342.bump b 221
  let a344 := a343.bump b 221
  let a345 := a344.bump b 221
  let a346 := a345.bump b 221
  let a347 := a346.bump b 221
  let a348 := a347.bump b 221
  let a349 := a348.bump b 221
  let a350 := a349.bump b 221
  let a351 := a350.bump b 221
  let a352 := a351.bump b 221
  let a353 := a352.bump b 221
  let a354 := a353.bump b 13
  let a355 := a354.bump b 13
  let a356 := a355.bump b 13
  let a357 := a356.bump b 13
  let a358 := a357.bump b 13
  let a359 := a358.bump b 13
  let a360 := a359.bump b 13
  let a361 := a360.bump b 13
  let a362 := a361.bump b 13
  let a363 := a362.bump b 13
  let a364 := a363.bump b 13
  let a365 := a364.bump b 13
  let a366 := a365.bump b 13
  let a367 := a366.bump b 13
  let a368 := a367.bump b 1
  let a369 := a368.bump b 1
  let a370 := a369.bump b 1
  let a371 := a370.bump b 1
  let a372 := a371.bump b 1
  let a373 := a372.bump b 1
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a375.bump b 1
  let a377 := a376.bump b 1
  let a378 := a377.bump b 1
  let a379 := a325.minus a378
  IntWord.pass b 0xcf3 a379

lemma cell1_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell1 percent levy) (fun u => 0 ≤ case1 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case1,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![221,13,1]
  let b := 674
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 0x2625a0
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 0x186a0
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 0x7a120
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p21.mul p0
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p24 := p23.mul p8
  have p25 := p24.mul p0
  have p26 := p22.scale 2
  have p27 := p26.lift 0
  have p28 := p25.scale 5
  have p29 := p28.lift 1
  have p30 := p27.add p29 (by decide +kernel)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p32 := p31.mul p8
  have p33 := p32.mul p8
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p35 := p34.mul p0
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p37 := p36.mul p0
  have p38 := p37.mul p0
  have p39 := p35.scale 0x186a0
  have p40 := p39.lift 1
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p33.mul p41
  have p43 := p30.scale 0x3b9aca00
  have p44 := p43.lift 0
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p8
  have p48 := hr 2
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.lift 2
  have p52 := p51.lift 2
  have p53 := p50.scale 0x2710
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.lift 1
  have p57 := p52.add p56 (by decide +kernel)
  have p58 := p17.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p60 := p59.mul p48
  have p61 := p46.scale 0x9c40
  have p62 := p61.lift 2
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p65 := p64.mul p0
  have p66 := p63.scale 5
  have p67 := p66.lift 1
  have p68 := p65.scale 8
  have p69 := p68.lift 2
  have p70 := p67.sub p69 (by decide +kernel)
  have p71 := p70.mul p8
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p73 := p72.scale 0x186a0
  have p74 := p73.lift 2
  have p75 := p74.add p48 (by decide +kernel)
  have p76 := p9.lift 1
  have p77 := p76.add p0 (by decide +kernel)
  have p78 := p75.mul p77
  have p79 := p71.mul p78
  have p80 := p79.mul p48
  have p81 := p58.lift 2
  have p82 := p80.scale 0x61a8
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p81.add p85 (by decide +kernel)
  have p87 := p17.scale 0x3635c9adc5dea00000
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.sub p86 (by decide +kernel)
  have p96 := p0.mul p95
  have p97 := p8.mul p78
  have p98 := p97.mul p48
  have p99 := p98.scale 0xb1a2bc2ec50000
  have p100 := p99.lift 0
  have p101 := p100.lift 0
  have p102 := p101.lift 1
  have p103 := p102.lift 1
  have p104 := p103.lift 1
  have p105 := p104.lift 2
  have p106 := p96.sub p105 (by decide +kernel)
  have p107 := p106.mul p17
  have p108 := p19.scale 0x16bcc41e90000
  have p109 := p108.lift 0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 2
  have p115 := p114.add p107 (by decide +kernel)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p117 := p116.mul p106
  have p118 := p117.mul p106
  have p119 := p115.scale 0x33b2e3c9fd0803ce8000000
  have p120 := p119.lift 0
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p125.lift 2
  have p127 := p126.lift 2
  have p128 := p127.sub p118 (by decide +kernel)
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p130 := p8.mul p129
  have p131 := p130.mul p18
  have p132 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p133 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p134 := p133.mul p8
  have p135 := p132.scale 0xc350
  have p136 := p135.lift 0
  have p137 := p136.add p134 (by decide +kernel)
  have p138 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p139 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p140 := p138.mul p139
  have p141 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p142 := p140.mul p141
  have p143 := p142.mul p0
  have p144 := p143.mul p8
  have p145 := p9.sub p140 (by decide +kernel)
  have p146 := p0.mul p0
  have p147 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p148 := p147.mul p48
  have p149 := p7.scale 0x989680
  have p150 := p149.lift 2
  have p151 := p150.sub p148 (by decide +kernel)
  have p152 := p8.mul p151
  have p153 := p152.mul p0
  have p154 := p146.scale 0x989680
  have p155 := p154.lift 0
  have p156 := p155.lift 2
  have p157 := p153.lift 1
  have p158 := p156.add p157 (by decide +kernel)
  have p159 := p145.mul p158
  have p160 := p144.scale 0x989680
  have p161 := p160.lift 1
  have p162 := p161.lift 2
  have p163 := p162.add p159 (by decide +kernel)
  have p164 := p72.mul p163
  have p165 := p164.mul p18
  have p166 := p8.mul p128
  have p167 := p165.scale 0xc097ce7bc90715b34b9f1000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 0
  have p170 := p169.lift 0
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 1
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p177.lift 2
  have p179 := p178.lift 2
  have p180 := p179.lift 2
  have p181 := p180.sub p166 (by decide +kernel)
  have p182 := p137.mul p181
  have p183 := p131.scale 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000
  have p184 := p183.lift 0
  have p185 := p184.lift 0
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 1
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p200.add p182 (by decide +kernel)
  have p202 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p203 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p204 := p203.mul p8
  have p205 := p202.scale 0x2710
  have p206 := p205.lift 0
  have p207 := p206.sub p204 (by decide +kernel)
  have p208 := p8.mul p207
  have p209 := p48.mul p17
  have p210 := p209.scale 0x3635c9adc5dea00000
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 2
  have p217 := p216.lift 2
  have p218 := p217.sub p106 (by decide +kernel)
  have p219 := p217.sub p218 (by decide +kernel)
  have p220 := p208.mul p219
  have p221 := p220.mul p17
  have p222 := p221.scale 0x6765c793fa10079d0000000
  have p223 := p222.lift 0
  have p224 := p223.lift 0
  have p225 := p224.lift 1
  have p226 := p225.lift 1
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 2
  have p230 := p229.lift 2
  have p231 := p201.add p230 (by decide +kernel)
  have p232 := p128.mul p231
  have p233 := p218.mul p18
  have p234 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p235 := p234.mul p8
  have p236 := p72.scale 0x2625a0
  have p237 := p236.lift 0
  have p238 := p237.add p235 (by decide +kernel)
  have p239 := p8.mul p238
  have p240 := p239.mul p17
  have p241 := p207.mul p163
  have p242 := p241.mul p17
  have p243 := p240.scale 0x2c68af0bb140000
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p246.add p242 (by decide +kernel)
  have p248 := p72.mul p48
  have p249 := p248.mul p17
  have p250 := p249.scale 0x3635c9adc5dea00000
  have p251 := p250.lift 0
  have p252 := p251.lift 0
  have p253 := p252.lift 1
  have p254 := p253.lift 1
  have p255 := p254.lift 1
  have p256 := p255.lift 2
  have p257 := p256.lift 2
  have p258 := p257.sub p218 (by decide +kernel)
  have p259 := p8.mul p258
  have p260 := p247.scale 200
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.add p259 (by decide +kernel)
  have p266 := p233.mul p265
  have p267 := p266.scale 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000
  have p268 := p267.lift 0
  have p269 := p268.lift 0
  have p270 := p269.lift 0
  have p271 := p270.lift 0
  have p272 := p271.lift 0
  have p273 := p272.lift 1
  have p274 := p273.lift 1
  have p275 := p274.lift 1
  have p276 := p275.lift 1
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 2
  have p280 := p279.lift 2
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p232.add p284 (by decide +kernel)
  have p286 := p0.mul p17
  have p287 := p286.scale 0x3635c9adc5dea00000
  have p288 := p287.lift 0
  have p289 := p288.lift 0
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 2
  have p293 := p292.lift 2
  have p294 := p293.lift 2
  have p295 := p106.sub p294 (by decide +kernel)
  have p296 := p18.mul p17
  have p297 := p295.mul p296
  have p298 := p297.scale 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000
  have p299 := p298.lift 0
  have p300 := p299.lift 0
  have p301 := p300.lift 0
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 0
  have p306 := p305.lift 0
  have p307 := p306.lift 1
  have p308 := p307.lift 1
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 1
  have p313 := p312.lift 1
  have p314 := p313.lift 1
  have p315 := p314.lift 1
  have p316 := p315.lift 2
  have p317 := p316.lift 2
  have p318 := p317.lift 2
  have p319 := p318.lift 2
  have p320 := p319.lift 2
  have p321 := p320.lift 2
  have p322 := p321.lift 2
  have p323 := p322.lift 2
  have p324 := p323.lift 2
  have p325 := p285.add p324 (by decide +kernel)
  have p326 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p327 := p326.mul p139
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p330 := p329.mul p48
  have p331 := p328.scale 0x9c40
  have p332 := p331.lift 2
  have p333 := p332.sub p330 (by decide +kernel)
  have p334 := p8.mul p333
  have p335 := p334.scale 0x186a0
  have p336 := p335.lift 1
  have p337 := p336.lift 1
  have p338 := p337.sub p158 (by decide +kernel)
  have p339 := p327.mul p338
  have p340 := p339.scale 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000
  have p341 := p340.lift 0
  have p342 := p341.lift 0
  have p343 := p342.lift 0
  have p344 := p343.lift 0
  have p345 := p344.lift 0
  have p346 := p345.lift 0
  have p347 := p346.lift 0
  have p348 := p347.lift 0
  have p349 := p348.lift 0
  have p350 := p349.lift 0
  have p351 := p350.lift 0
  have p352 := p351.lift 0
  have p353 := p352.lift 0
  have p354 := p353.lift 1
  have p355 := p354.lift 1
  have p356 := p355.lift 1
  have p357 := p356.lift 1
  have p358 := p357.lift 1
  have p359 := p358.lift 1
  have p360 := p359.lift 1
  have p361 := p360.lift 1
  have p362 := p361.lift 1
  have p363 := p362.lift 1
  have p364 := p363.lift 1
  have p365 := p364.lift 1
  have p366 := p365.lift 1
  have p367 := p366.lift 1
  have p368 := p367.lift 2
  have p369 := p368.lift 2
  have p370 := p369.lift 2
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 2
  have p376 := p375.lift 2
  have p377 := p376.lift 2
  have p378 := p377.lift 2
  have p379 := p325.sub p378 (by decide +kernel)
  refine p379.yes (m:=0xcf3) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=221) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree1 : Tree 3 :=
  (Bits.readTree 3 0x1005c09e5c186a00001500128e2005400251c200800082dc3)

theorem pass1 : tree1.run (check cell1) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result1 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case1 δ z T p :=
  verify cell1 case1 cell1_ok _ pass1 hx sp


def cell6 (B : Block 3) : Bool :=
  let b := 487
  let a0 := IntWord.aff b 63 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 7 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 53
  let a6 := IntWord.const 109
  let a7 := IntWord.const 529
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 0xc350)
  let a10 := a9.bump b 63
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 0x71afd498d0000)
  let a14 := a13.bump b 63
  let a15 := a14.bump b 63
  let a16 := a15.bump b 7
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 26
  let a21 := a20.times a0
  let a22 := a1.times (IntWord.const 0x2625a0)
  let a23 := a22.bump b 63
  let a24 := a23.plus a21
  let a25 := IntWord.const 803
  let a26 := IntWord.const 19
  let a27 := a26.times a0
  let a28 := a25.times (IntWord.const 0x2710)
  let a29 := a28.bump b 63
  let a30 := a29.minus a27
  let a31 := a30.times a4
  let a32 := a24.times (IntWord.const 0x4a817c800)
  let a33 := a32.bump b 63
  let a34 := a33.bump b 7
  let a35 := a34.plus a31
  let a36 := a35.bump b 1
  let a37 := a19.times (IntWord.const 0x746a528800)
  let a38 := a37.bump b 63
  let a39 := a38.bump b 63
  let a40 := a39.bump b 7
  let a41 := a36.plus a40
  let a42 := a19.times a41
  let a43 := a18.bump b 1
  let a44 := a43.bump b 1
  let a45 := a42.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 63
  let a47 := a46.bump b 7
  let a48 := a44.plus a47
  let a49 := a0.times a48
  let a50 := IntWord.const 1
  let a51 := a50.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 63
  let a53 := a52.minus a0
  let a54 := IntWord.const 2
  let a55 := a54.times a3
  let a56 := a50.times (IntWord.const 0xba43b7400)
  let a57 := a56.bump b 63
  let a58 := a57.bump b 7
  let a59 := a58.minus a55
  let a60 := a53.times a59
  let a61 := a60.times a60
  let a62 := a49.times a61
  let a63 := a19.times a60
  let a64 := IntWord.const 17
  let a65 := a64.times a3
  let a66 := a65.times a3
  let a67 := IntWord.const 23
  let a68 := a67.times a0
  let a69 := a68.times a3
  let a70 := a69.times (IntWord.const 0x3d090)
  let a71 := a70.bump b 7
  let a72 := a66.plus a71
  let a73 := IntWord.const 11
  let a74 := a73.times a0
  let a75 := a74.times a0
  let a76 := IntWord.const 14
  let a77 := a76.times a3
  let a78 := IntWord.const 49
  let a79 := a78.times a3
  let a80 := a79.times a3
  let a81 := a77.times (IntWord.const 0x2540be400)
  let a82 := a81.bump b 63
  let a83 := a82.bump b 7
  let a84 := a83.minus a80
  let a85 := a75.times a84
  let a86 := a72.times (IntWord.const 0x77359400)
  let a87 := a86.bump b 63
  let a88 := a87.bump b 63
  let a89 := a88.minus a85
  let a90 := IntWord.const 41
  let a91 := a90.times a0
  let a92 := a91.times a19
  let a93 := a92.times a19
  let a94 := a89.bump b 1
  let a95 := a94.bump b 1
  let a96 := a93.times (IntWord.const 0x5af3107a4000)
  let a97 := a96.bump b 63
  let a98 := a97.bump b 63
  let a99 := a98.bump b 63
  let a100 := a99.bump b 7
  let a101 := a100.bump b 7
  let a102 := a95.plus a101
  let a103 := a60.times a102
  let a104 := IntWord.const 19
  let a105 := a104.times a19
  let a106 := a90.times (IntWord.const 0x9c40)
  let a107 := a106.bump b 1
  let a108 := a107.minus a105
  let a109 := IntWord.const 8
  let a110 := a109.times a3
  let a111 := a108.times (IntWord.const 0xf424)
  let a112 := a111.bump b 63
  let a113 := a112.bump b 7
  let a114 := a110.bump b 1
  let a115 := a113.minus a114
  let a116 := a115.times a0
  let a117 := a1.times (IntWord.const 0x186a0)
  let a118 := a117.bump b 1
  let a119 := a118.plus a19
  let a120 := a50.times (IntWord.const 0x2540be400)
  let a121 := a120.bump b 63
  let a122 := a121.bump b 7
  let a123 := a122.plus a3
  let a124 := a119.times a123
  let a125 := a116.times a124
  let a126 := a125.times a19
  let a127 := a103.bump b 1
  let a128 := a126.times (IntWord.const 0x4a817c800)
  let a129 := a128.bump b 63
  let a130 := a129.bump b 63
  let a131 := a130.bump b 63
  let a132 := a131.bump b 7
  let a133 := a127.plus a132
  let a134 := a60.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a135 := a134.bump b 63
  let a136 := a135.bump b 63
  let a137 := a136.bump b 63
  let a138 := a137.bump b 63
  let a139 := a138.bump b 7
  let a140 := a139.bump b 7
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a143.minus a133
  let a145 := a3.times a144
  let a146 := a63.times (IntWord.const 0xc097ce7bc90715b34b9f1000000000)
  let a147 := a146.bump b 63
  let a148 := a147.bump b 63
  let a149 := a148.bump b 63
  let a150 := a149.bump b 63
  let a151 := a150.bump b 63
  let a152 := a151.bump b 7
  let a153 := a152.bump b 7
  let a154 := a153.bump b 7
  let a155 := a154.bump b 1
  let a156 := a155.bump b 1
  let a157 := a156.plus a145
  let a158 := a0.times a157
  let a159 := a24.times a60
  let a160 := a159.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a161 := a160.bump b 63
  let a162 := a161.bump b 63
  let a163 := a162.bump b 63
  let a164 := a163.bump b 63
  let a165 := a164.bump b 7
  let a166 := a165.bump b 7
  let a167 := a166.bump b 7
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.plus a157
  let a172 := a158.times a171
  let a173 := a62.times (IntWord.const 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000)
  let a174 := a173.bump b 63
  let a175 := a174.bump b 63
  let a176 := a175.bump b 63
  let a177 := a176.bump b 63
  let a178 := a177.bump b 63
  let a179 := a178.bump b 63
  let a180 := a179.bump b 63
  let a181 := a180.bump b 7
  let a182 := a181.bump b 7
  let a183 := a182.bump b 7
  let a184 := a183.bump b 7
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.bump b 1
  let a188 := a187.bump b 1
  let a189 := a188.minus a172
  let a190 := a3.times a60
  let a191 := a190.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a192 := a191.bump b 63
  let a193 := a192.bump b 63
  let a194 := a193.bump b 63
  let a195 := a194.bump b 63
  let a196 := a195.bump b 7
  let a197 := a196.bump b 7
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a145.minus a200
  let a202 := a201.times a60
  let a203 := a202.times (IntWord.const 0x1c06a5ec5433c60ddaa16406f5a400000000000)
  let a204 := a203.bump b 63
  let a205 := a204.bump b 63
  let a206 := a205.bump b 63
  let a207 := a206.bump b 63
  let a208 := a207.bump b 63
  let a209 := a208.bump b 63
  let a210 := a209.bump b 7
  let a211 := a210.bump b 7
  let a212 := a211.bump b 7
  let a213 := a212.bump b 1
  let a214 := a213.bump b 1
  let a215 := a214.bump b 1
  let a216 := a189.plus a215
  IntWord.pass b 0x3f0 a216

lemma cell6_ok : Proves 3 0x186a0 cell6 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) 0) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![63,7,1]
  let b := 487
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 0xc350
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 0x71afd498d0000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p1.scale 0x2625a0
  have p23 := p22.lift 0
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p27 := p26.mul p0
  have p28 := p25.scale 0x2710
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p4
  have p32 := p24.scale 0x4a817c800
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p34.add p31 (by decide +kernel)
  have p36 := p35.lift 2
  have p37 := p19.scale 0x746a528800
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p36.add p40 (by decide +kernel)
  have p42 := p19.mul p41
  have p43 := p18.lift 2
  have p44 := p43.lift 2
  have p45 := p42.scale 0x30d40
  have p46 := p45.lift 0
  have p47 := p46.lift 1
  have p48 := p44.add p47 (by decide +kernel)
  have p49 := p0.mul p48
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p51 := p50.scale 0x186a0
  have p52 := p51.lift 0
  have p53 := p52.sub p0 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p55 := p54.mul p3
  have p56 := p50.scale 0xba43b7400
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.sub p55 (by decide +kernel)
  have p60 := p53.mul p59
  have p61 := p60.mul p60
  have p62 := p49.mul p61
  have p63 := p19.mul p60
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p65 := p64.mul p3
  have p66 := p65.mul p3
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p68 := p67.mul p0
  have p69 := p68.mul p3
  have p70 := p69.scale 0x3d090
  have p71 := p70.lift 1
  have p72 := p66.add p71 (by decide +kernel)
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p74 := p73.mul p0
  have p75 := p74.mul p0
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p77 := p76.mul p3
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p79 := p78.mul p3
  have p80 := p79.mul p3
  have p81 := p77.scale 0x2540be400
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.sub p80 (by decide +kernel)
  have p85 := p75.mul p84
  have p86 := p72.scale 0x77359400
  have p87 := p86.lift 0
  have p88 := p87.lift 0
  have p89 := p88.sub p85 (by decide +kernel)
  have p90 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p91 := p90.mul p0
  have p92 := p91.mul p19
  have p93 := p92.mul p19
  have p94 := p89.lift 2
  have p95 := p94.lift 2
  have p96 := p93.scale 0x5af3107a4000
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p98.lift 0
  have p100 := p99.lift 1
  have p101 := p100.lift 1
  have p102 := p95.add p101 (by decide +kernel)
  have p103 := p60.mul p102
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p105 := p104.mul p19
  have p106 := p90.scale 0x9c40
  have p107 := p106.lift 2
  have p108 := p107.sub p105 (by decide +kernel)
  have p109 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p110 := p109.mul p3
  have p111 := p108.scale 0xf424
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p110.lift 2
  have p115 := p113.sub p114 (by decide +kernel)
  have p116 := p115.mul p0
  have p117 := p1.scale 0x186a0
  have p118 := p117.lift 2
  have p119 := p118.add p19 (by decide +kernel)
  have p120 := p50.scale 0x2540be400
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p122.add p3 (by decide +kernel)
  have p124 := p119.mul p123
  have p125 := p116.mul p124
  have p126 := p125.mul p19
  have p127 := p103.lift 2
  have p128 := p126.scale 0x4a817c800
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p127.add p132 (by decide +kernel)
  have p134 := p60.scale 0x7e37be2022c0914b2680000000
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 0
  have p138 := p137.lift 0
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 2
  have p144 := p143.sub p133 (by decide +kernel)
  have p145 := p3.mul p144
  have p146 := p63.scale 0xc097ce7bc90715b34b9f1000000000
  have p147 := p146.lift 0
  have p148 := p147.lift 0
  have p149 := p148.lift 0
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 1
  have p153 := p152.lift 1
  have p154 := p153.lift 1
  have p155 := p154.lift 2
  have p156 := p155.lift 2
  have p157 := p156.add p145 (by decide +kernel)
  have p158 := p0.mul p157
  have p159 := p24.mul p60
  have p160 := p159.scale 0x7b426fab61f00de36399000000000
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 1
  have p167 := p166.lift 1
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.add p157 (by decide +kernel)
  have p172 := p158.mul p171
  have p173 := p62.scale 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 0
  have p180 := p179.lift 0
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.sub p172 (by decide +kernel)
  have p190 := p3.mul p60
  have p191 := p190.scale 0x7e37be2022c0914b2680000000
  have p192 := p191.lift 0
  have p193 := p192.lift 0
  have p194 := p193.lift 0
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p145.sub p200 (by decide +kernel)
  have p202 := p201.mul p60
  have p203 := p202.scale 0x1c06a5ec5433c60ddaa16406f5a400000000000
  have p204 := p203.lift 0
  have p205 := p204.lift 0
  have p206 := p205.lift 0
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 2
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p189.add p215 (by decide +kernel)
  refine p216.yes (m:=0x3f0) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=63) rfl ?_
  refine Grid.next (n:=7) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass6 : cell6 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] = true := by decide +kernel

theorem result6 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T 0 :=
  cell6_ok _ _ hx pass6


def cell7 (B : Block 3) : Bool :=
  let b := 487
  let a0 := IntWord.aff b 63 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 7 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 53
  let a6 := IntWord.const 109
  let a7 := IntWord.const 529
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 0xc350)
  let a10 := a9.bump b 63
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 0x71afd498d0000)
  let a14 := a13.bump b 63
  let a15 := a14.bump b 63
  let a16 := a15.bump b 7
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 26
  let a21 := a20.times a0
  let a22 := a1.times (IntWord.const 0x2625a0)
  let a23 := a22.bump b 63
  let a24 := a23.plus a21
  let a25 := IntWord.const 803
  let a26 := IntWord.const 19
  let a27 := a26.times a0
  let a28 := a25.times (IntWord.const 0x2710)
  let a29 := a28.bump b 63
  let a30 := a29.minus a27
  let a31 := a30.times a4
  let a32 := a24.times (IntWord.const 0x4a817c800)
  let a33 := a32.bump b 63
  let a34 := a33.bump b 7
  let a35 := a34.plus a31
  let a36 := a35.bump b 1
  let a37 := a19.times (IntWord.const 0x746a528800)
  let a38 := a37.bump b 63
  let a39 := a38.bump b 63
  let a40 := a39.bump b 7
  let a41 := a36.plus a40
  let a42 := a19.times a41
  let a43 := a18.bump b 1
  let a44 := a43.bump b 1
  let a45 := a42.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 63
  let a47 := a46.bump b 7
  let a48 := a44.plus a47
  let a49 := a0.times a48
  let a50 := IntWord.const 1
  let a51 := a50.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 63
  let a53 := a52.minus a0
  let a54 := IntWord.const 2
  let a55 := a54.times a3
  let a56 := a50.times (IntWord.const 0xba43b7400)
  let a57 := a56.bump b 63
  let a58 := a57.bump b 7
  let a59 := a58.minus a55
  let a60 := a53.times a59
  let a61 := a60.times a60
  let a62 := a49.times a61
  let a63 := IntWord.const 17
  let a64 := a63.times a3
  let a65 := a64.times a3
  let a66 := IntWord.const 23
  let a67 := a66.times a0
  let a68 := a67.times a3
  let a69 := a68.times (IntWord.const 0x3d090)
  let a70 := a69.bump b 7
  let a71 := a65.plus a70
  let a72 := IntWord.const 11
  let a73 := a72.times a0
  let a74 := a73.times a0
  let a75 := IntWord.const 14
  let a76 := a75.times a3
  let a77 := IntWord.const 49
  let a78 := a77.times a3
  let a79 := a78.times a3
  let a80 := a76.times (IntWord.const 0x2540be400)
  let a81 := a80.bump b 63
  let a82 := a81.bump b 7
  let a83 := a82.minus a79
  let a84 := a74.times a83
  let a85 := a71.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 63
  let a87 := a86.bump b 63
  let a88 := a87.minus a84
  let a89 := IntWord.const 41
  let a90 := a89.times a0
  let a91 := a90.times a19
  let a92 := a91.times a19
  let a93 := a88.bump b 1
  let a94 := a93.bump b 1
  let a95 := a92.times (IntWord.const 0x5af3107a4000)
  let a96 := a95.bump b 63
  let a97 := a96.bump b 63
  let a98 := a97.bump b 63
  let a99 := a98.bump b 7
  let a100 := a99.bump b 7
  let a101 := a94.plus a100
  let a102 := a60.times a101
  let a103 := IntWord.const 19
  let a104 := a103.times a19
  let a105 := a89.times (IntWord.const 0x9c40)
  let a106 := a105.bump b 1
  let a107 := a106.minus a104
  let a108 := IntWord.const 8
  let a109 := a108.times a3
  let a110 := a107.times (IntWord.const 0xf424)
  let a111 := a110.bump b 63
  let a112 := a111.bump b 7
  let a113 := a109.bump b 1
  let a114 := a112.minus a113
  let a115 := a114.times a0
  let a116 := a1.times (IntWord.const 0x186a0)
  let a117 := a116.bump b 1
  let a118 := a117.plus a19
  let a119 := a50.times (IntWord.const 0x2540be400)
  let a120 := a119.bump b 63
  let a121 := a120.bump b 7
  let a122 := a121.plus a3
  let a123 := a118.times a122
  let a124 := a115.times a123
  let a125 := a124.times a19
  let a126 := a102.bump b 1
  let a127 := a125.times (IntWord.const 0x4a817c800)
  let a128 := a127.bump b 63
  let a129 := a128.bump b 63
  let a130 := a129.bump b 63
  let a131 := a130.bump b 7
  let a132 := a126.plus a131
  let a133 := a60.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a134 := a133.bump b 63
  let a135 := a134.bump b 63
  let a136 := a135.bump b 63
  let a137 := a136.bump b 63
  let a138 := a137.bump b 7
  let a139 := a138.bump b 7
  let a140 := a139.bump b 1
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.minus a132
  let a144 := a3.times a143
  let a145 := a0.times a123
  let a146 := a145.times a19
  let a147 := a146.times (IntWord.const 0x27716b6a0adc2d677c080000000)
  let a148 := a147.bump b 63
  let a149 := a148.bump b 63
  let a150 := a149.bump b 63
  let a151 := a150.bump b 63
  let a152 := a151.bump b 63
  let a153 := a152.bump b 7
  let a154 := a153.bump b 7
  let a155 := a154.bump b 7
  let a156 := a155.bump b 1
  let a157 := a144.minus a156
  let a158 := a0.times a157
  let a159 := a24.times a60
  let a160 := a159.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a161 := a160.bump b 63
  let a162 := a161.bump b 63
  let a163 := a162.bump b 63
  let a164 := a163.bump b 63
  let a165 := a164.bump b 7
  let a166 := a165.bump b 7
  let a167 := a166.bump b 7
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.plus a157
  let a172 := a158.times a171
  let a173 := a62.times (IntWord.const 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000)
  let a174 := a173.bump b 63
  let a175 := a174.bump b 63
  let a176 := a175.bump b 63
  let a177 := a176.bump b 63
  let a178 := a177.bump b 63
  let a179 := a178.bump b 63
  let a180 := a179.bump b 63
  let a181 := a180.bump b 7
  let a182 := a181.bump b 7
  let a183 := a182.bump b 7
  let a184 := a183.bump b 7
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.bump b 1
  let a188 := a187.bump b 1
  let a189 := a188.minus a172
  let a190 := a3.times a60
  let a191 := a190.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a192 := a191.bump b 63
  let a193 := a192.bump b 63
  let a194 := a193.bump b 63
  let a195 := a194.bump b 63
  let a196 := a195.bump b 7
  let a197 := a196.bump b 7
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a157.minus a200
  let a202 := a201.times a60
  let a203 := a202.times (IntWord.const 0x1c06a5ec5433c60ddaa16406f5a400000000000)
  let a204 := a203.bump b 63
  let a205 := a204.bump b 63
  let a206 := a205.bump b 63
  let a207 := a206.bump b 63
  let a208 := a207.bump b 63
  let a209 := a208.bump b 63
  let a210 := a209.bump b 7
  let a211 := a210.bump b 7
  let a212 := a211.bump b 7
  let a213 := a212.bump b 1
  let a214 := a213.bump b 1
  let a215 := a214.bump b 1
  let a216 := a189.plus a215
  IntWord.pass b 0x3f0 a216

lemma cell7_ok : Proves 3 0x186a0 cell7 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) (u 2)) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![63,7,1]
  let b := 487
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 0xc350
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 0x71afd498d0000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p1.scale 0x2625a0
  have p23 := p22.lift 0
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p27 := p26.mul p0
  have p28 := p25.scale 0x2710
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p4
  have p32 := p24.scale 0x4a817c800
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p34.add p31 (by decide +kernel)
  have p36 := p35.lift 2
  have p37 := p19.scale 0x746a528800
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p36.add p40 (by decide +kernel)
  have p42 := p19.mul p41
  have p43 := p18.lift 2
  have p44 := p43.lift 2
  have p45 := p42.scale 0x30d40
  have p46 := p45.lift 0
  have p47 := p46.lift 1
  have p48 := p44.add p47 (by decide +kernel)
  have p49 := p0.mul p48
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p51 := p50.scale 0x186a0
  have p52 := p51.lift 0
  have p53 := p52.sub p0 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p55 := p54.mul p3
  have p56 := p50.scale 0xba43b7400
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.sub p55 (by decide +kernel)
  have p60 := p53.mul p59
  have p61 := p60.mul p60
  have p62 := p49.mul p61
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p64 := p63.mul p3
  have p65 := p64.mul p3
  have p66 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p67 := p66.mul p0
  have p68 := p67.mul p3
  have p69 := p68.scale 0x3d090
  have p70 := p69.lift 1
  have p71 := p65.add p70 (by decide +kernel)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p73 := p72.mul p0
  have p74 := p73.mul p0
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p76 := p75.mul p3
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p78 := p77.mul p3
  have p79 := p78.mul p3
  have p80 := p76.scale 0x2540be400
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p82.sub p79 (by decide +kernel)
  have p84 := p74.mul p83
  have p85 := p71.scale 0x77359400
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.sub p84 (by decide +kernel)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p90 := p89.mul p0
  have p91 := p90.mul p19
  have p92 := p91.mul p19
  have p93 := p88.lift 2
  have p94 := p93.lift 2
  have p95 := p92.scale 0x5af3107a4000
  have p96 := p95.lift 0
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p98.lift 1
  have p100 := p99.lift 1
  have p101 := p94.add p100 (by decide +kernel)
  have p102 := p60.mul p101
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p104 := p103.mul p19
  have p105 := p89.scale 0x9c40
  have p106 := p105.lift 2
  have p107 := p106.sub p104 (by decide +kernel)
  have p108 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p109 := p108.mul p3
  have p110 := p107.scale 0xf424
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p109.lift 2
  have p114 := p112.sub p113 (by decide +kernel)
  have p115 := p114.mul p0
  have p116 := p1.scale 0x186a0
  have p117 := p116.lift 2
  have p118 := p117.add p19 (by decide +kernel)
  have p119 := p50.scale 0x2540be400
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.add p3 (by decide +kernel)
  have p123 := p118.mul p122
  have p124 := p115.mul p123
  have p125 := p124.mul p19
  have p126 := p102.lift 2
  have p127 := p125.scale 0x4a817c800
  have p128 := p127.lift 0
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 1
  have p132 := p126.add p131 (by decide +kernel)
  have p133 := p60.scale 0x7e37be2022c0914b2680000000
  have p134 := p133.lift 0
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 0
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.lift 2
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.sub p132 (by decide +kernel)
  have p144 := p3.mul p143
  have p145 := p0.mul p123
  have p146 := p145.mul p19
  have p147 := p146.scale 0x27716b6a0adc2d677c080000000
  have p148 := p147.lift 0
  have p149 := p148.lift 0
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 1
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p144.sub p156 (by decide +kernel)
  have p158 := p0.mul p157
  have p159 := p24.mul p60
  have p160 := p159.scale 0x7b426fab61f00de36399000000000
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 1
  have p167 := p166.lift 1
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.add p157 (by decide +kernel)
  have p172 := p158.mul p171
  have p173 := p62.scale 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 0
  have p180 := p179.lift 0
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.sub p172 (by decide +kernel)
  have p190 := p3.mul p60
  have p191 := p190.scale 0x7e37be2022c0914b2680000000
  have p192 := p191.lift 0
  have p193 := p192.lift 0
  have p194 := p193.lift 0
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p157.sub p200 (by decide +kernel)
  have p202 := p201.mul p60
  have p203 := p202.scale 0x1c06a5ec5433c60ddaa16406f5a400000000000
  have p204 := p203.lift 0
  have p205 := p204.lift 0
  have p206 := p205.lift 0
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 2
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p189.add p215 (by decide +kernel)
  refine p216.yes (m:=0x3f0) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=63) rfl ?_
  refine Grid.next (n:=7) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass7 : cell7 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] = true := by decide +kernel

theorem result7 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T T :=
  cell7_ok _ _ hx pass7

def mount (δ z T Q E : ℝ) :=
  let y := z-δ*(2.05+T+1.9*Q)*E-0.31*δ*z*Q
  let R := Q-((z+z*z)+y-3.5*y*y)
  δ*(phi δ Q T-phi δ R (T+y-E))-(z-y)

def checkTop (b : ℕ → ℕ → ℕ → Block 4 → Bool) (B : Block 4) (i : ℕ) :=
  b (i%0x186a1) ((i/0x186a1)%0x186a1) (i/0x186a1/0x186a1) B

lemma peak (b : ℕ → ℕ → ℕ → Block 4 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c f : ℕ, Proves 4 0x186a0 (b a c f)
      (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (j (u 0) (u 1) (u 2) (u 3))-cv a*(u 3-3*u 1)
        -cv c*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv f*(1.012-1.53*u 2-u 3)))
    {B : Block 4} (t : Tree 4) (ok : t.run (checkTop b) B = true)
    {δ z T Q : ℝ} (ix : Inside 0x186a0 B ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.53*T ≤ 1.012) :
    0 ≤ mount δ z T Q (j δ z T Q) := by
  refine Tree.good (P:=fun u => 3*u 1 ≤ u 3 → floor (u 0) (u 1) (u 2) ≤ u 0*u 3 →
    u 3+1.53*u 2 ≤ 1.012 → 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (j (u 0) (u 1) (u 2) (u 3)))
    ?_ t ix ok l m h
  intro u B i hy g s₁ s₂ s₃
  have x := r (i%0x186a1) ((i/0x186a1)%0x186a1) (i/0x186a1/0x186a1) u B hy g
  linarith only [x,mul_nonneg (cv_n (i%0x186a1)) (sub_nonneg.mpr s₁),
    mul_nonneg (cv_n ((i/0x186a1)%0x186a1)) (sub_nonneg.mpr s₂),
    mul_nonneg (cv_n (i/0x186a1/0x186a1)) (by linarith only [s₃] : 0 ≤ 1.012-1.53*u 2-u 3)]



def cell4 (ca cb cc : ℕ) (B : Block 4) : Bool :=
  let b := 327
  let a0 := IntWord.aff b 75 (B 0).1 (B 0).2
  let a1 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a2 := IntWord.const 53
  let a3 := IntWord.const 109
  let a4 := IntWord.const 529
  let a5 := a4.times a0
  let a6 := a3.times (IntWord.const 0xc350)
  let a7 := a6.bump b 75
  let a8 := a7.plus a5
  let a9 := a8.times a1
  let a10 := a2.times (IntWord.const 0x4a817c800)
  let a11 := a10.bump b 75
  let a12 := a11.bump b 1
  let a13 := a12.plus a9
  let a14 := a1.times a13
  let a15 := IntWord.aff b 5 (B 2).1 (B 2).2
  let a16 := IntWord.const 2
  let a17 := IntWord.const 26
  let a18 := a17.times a0
  let a19 := a16.times (IntWord.const 0x2625a0)
  let a20 := a19.bump b 75
  let a21 := a20.plus a18
  let a22 := IntWord.const 803
  let a23 := IntWord.const 19
  let a24 := a23.times a0
  let a25 := a22.times (IntWord.const 0x2710)
  let a26 := a25.bump b 75
  let a27 := a26.minus a24
  let a28 := a27.times a1
  let a29 := a21.times (IntWord.const 0x30d40)
  let a30 := a29.bump b 1
  let a31 := a30.plus a28
  let a32 := a31.bump b 5
  let a33 := a15.times (IntWord.const 0x4c4b40)
  let a34 := a33.bump b 75
  let a35 := a34.bump b 1
  let a36 := a32.plus a35
  let a37 := a15.times a36
  let a38 := a14.bump b 5
  let a39 := a38.bump b 5
  let a40 := a37.times (IntWord.const 2)
  let a41 := a40.bump b 1
  let a42 := a39.plus a41
  let a43 := IntWord.aff b 15 (B 1).1 (B 1).2
  let a44 := a43.times a43
  let a45 := a43.times (IntWord.const 0x186a0)
  let a46 := a45.bump b 15
  let a47 := a46.plus a44
  let a48 := IntWord.const 31
  let a49 := a48.times a0
  let a50 := a49.times a43
  let a51 := a50.times a1
  let a52 := a43.times (IntWord.const 0xe8d4a51000)
  let a53 := a52.bump b 75
  let a54 := a53.bump b 1
  let a55 := a54.minus a51
  let a56 := a47.times (IntWord.const 0x989680)
  let a57 := a56.bump b 75
  let a58 := a57.bump b 1
  let a59 := a55.bump b 15
  let a60 := a58.plus a59
  let a61 := IntWord.const 7
  let a62 := a61.times a55
  let a63 := a62.times a55
  let a64 := a60.times (IntWord.const 0x2c68af0bb140000)
  let a65 := a64.bump b 75
  let a66 := a65.bump b 1
  let a67 := a66.minus a63
  let a68 := a1.times (IntWord.const 0x2863c1f5cdae42f9540000000)
  let a69 := a68.bump b 75
  let a70 := a69.bump b 75
  let a71 := a70.bump b 15
  let a72 := a71.bump b 15
  let a73 := a72.bump b 1
  let a74 := a73.minus a67
  let a75 := a8.times a74
  let a76 := a2.times (IntWord.const 0xbc143fa4e250eb3117d955a0000000000)
  let a77 := a76.bump b 75
  let a78 := a77.bump b 75
  let a79 := a78.bump b 75
  let a80 := a79.bump b 15
  let a81 := a80.bump b 15
  let a82 := a81.bump b 1
  let a83 := a82.bump b 1
  let a84 := a83.plus a75
  let a85 := a74.times a84
  let a86 := a15.times (IntWord.const 0xe8d4a51000)
  let a87 := a86.bump b 75
  let a88 := a87.bump b 15
  let a89 := a88.bump b 1
  let a90 := a55.bump b 5
  let a91 := a89.plus a90
  let a92 := a27.times a74
  let a93 := a21.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a94 := a93.bump b 75
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.plus a92
  let a101 := a100.bump b 5
  let a102 := a91.times (IntWord.const 0xd3c21bcecceda1000000)
  let a103 := a102.bump b 75
  let a104 := a103.bump b 75
  let a105 := a104.bump b 15
  let a106 := a105.bump b 1
  let a107 := a101.plus a106
  let a108 := a91.times a107
  let a109 := a85.bump b 5
  let a110 := a109.bump b 5
  let a111 := a108.times (IntWord.const 0x58d15e176280000)
  let a112 := a111.bump b 75
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a110.plus a114
  let a116 := a42.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a117 := a116.bump b 75
  let a118 := a117.bump b 75
  let a119 := a118.bump b 75
  let a120 := a119.bump b 75
  let a121 := a120.bump b 15
  let a122 := a121.bump b 15
  let a123 := a122.bump b 15
  let a124 := a123.bump b 15
  let a125 := a124.bump b 1
  let a126 := a125.bump b 1
  let a127 := a126.minus a115
  let a128 := a0.times a127
  let a129 := a54.minus a55
  let a130 := a129.times (IntWord.const 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000)
  let a131 := a130.bump b 75
  let a132 := a131.bump b 75
  let a133 := a132.bump b 75
  let a134 := a133.bump b 75
  let a135 := a134.bump b 75
  let a136 := a135.bump b 15
  let a137 := a136.bump b 15
  let a138 := a137.bump b 15
  let a139 := a138.bump b 5
  let a140 := a139.bump b 5
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a128.minus a143
  let a145 := IntWord.const ca
  let a146 := IntWord.const 1
  let a147 := a145.times a146
  let a148 := IntWord.const 3
  let a149 := a148.times a43
  let a150 := a1.bump b 15
  let a151 := a149.bump b 1
  let a152 := a150.minus a151
  let a153 := a147.times a152
  let a154 := a153.times (IntWord.const 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000)
  let a155 := a154.bump b 75
  let a156 := a155.bump b 75
  let a157 := a156.bump b 75
  let a158 := a157.bump b 75
  let a159 := a158.bump b 75
  let a160 := a159.bump b 75
  let a161 := a160.bump b 15
  let a162 := a161.bump b 15
  let a163 := a162.bump b 15
  let a164 := a163.bump b 5
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a144.minus a168
  let a170 := IntWord.const cb
  let a171 := a170.times a146
  let a172 := a0.times a1
  let a173 := IntWord.const 1
  let a174 := IntWord.const 223
  let a175 := a174.times a15
  let a176 := a173.times (IntWord.const 0x989680)
  let a177 := a176.bump b 5
  let a178 := a177.minus a175
  let a179 := a0.times a178
  let a180 := a179.times a43
  let a181 := a44.times (IntWord.const 0x989680)
  let a182 := a181.bump b 75
  let a183 := a182.bump b 5
  let a184 := a180.bump b 15
  let a185 := a183.plus a184
  let a186 := a172.times (IntWord.const 0x989680)
  let a187 := a186.bump b 15
  let a188 := a187.bump b 15
  let a189 := a188.bump b 5
  let a190 := a185.bump b 1
  let a191 := a189.minus a190
  let a192 := a171.times a191
  let a193 := a192.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a194 := a193.bump b 75
  let a195 := a194.bump b 75
  let a196 := a195.bump b 75
  let a197 := a196.bump b 75
  let a198 := a197.bump b 75
  let a199 := a198.bump b 15
  let a200 := a199.bump b 15
  let a201 := a200.bump b 5
  let a202 := a201.bump b 1
  let a203 := a202.bump b 1
  let a204 := a203.bump b 1
  let a205 := a169.minus a204
  let a206 := IntWord.const cc
  let a207 := a206.times a146
  let a208 := IntWord.const 253
  let a209 := IntWord.const 153
  let a210 := a209.times a15
  let a211 := a208.times (IntWord.const 0x9c40)
  let a212 := a211.bump b 5
  let a213 := a212.minus a210
  let a214 := a213.bump b 1
  let a215 := a1.times (IntWord.const 100)
  let a216 := a215.bump b 5
  let a217 := a214.minus a216
  let a218 := a207.times a217
  let a219 := a218.times (IntWord.const 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000)
  let a220 := a219.bump b 75
  let a221 := a220.bump b 75
  let a222 := a221.bump b 75
  let a223 := a222.bump b 75
  let a224 := a223.bump b 75
  let a225 := a224.bump b 75
  let a226 := a225.bump b 15
  let a227 := a226.bump b 15
  let a228 := a227.bump b 15
  let a229 := a228.bump b 15
  let a230 := a229.bump b 5
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a232.bump b 1
  let a234 := a205.minus a233
  IntWord.pass b 525 a234

lemma cell4_ok (ca cb cc : ℕ) : Proves 4 0x186a0 (cell4 ca cb cc) (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) 0 - cv ca*(u 3-3*u 1)
       - cv cb*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv cc*(1.012-1.53*u 2-u 3)) := by
  intro u B hx hc
  simp only [mount,mul_zero,sub_zero,mul_one,one_mul]
  let s : Fin 4 → ℕ := ![75,15,5,1]
  let b := 327
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p5 := p4.mul p0
  have p6 := p3.scale 0xc350
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := p8.mul p1
  have p10 := p2.scale 0x4a817c800
  have p11 := p10.lift 0
  have p12 := p11.lift 3
  have p13 := p12.add p9 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := hr 2
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p18 := p17.mul p0
  have p19 := p16.scale 0x2625a0
  have p20 := p19.lift 0
  have p21 := p20.add p18 (by decide +kernel)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p24 := p23.mul p0
  have p25 := p22.scale 0x2710
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p27.mul p1
  have p29 := p21.scale 0x30d40
  have p30 := p29.lift 3
  have p31 := p30.add p28 (by decide +kernel)
  have p32 := p31.lift 2
  have p33 := p15.scale 0x4c4b40
  have p34 := p33.lift 0
  have p35 := p34.lift 3
  have p36 := p32.add p35 (by decide +kernel)
  have p37 := p15.mul p36
  have p38 := p14.lift 2
  have p39 := p38.lift 2
  have p40 := p37.scale 2
  have p41 := p40.lift 3
  have p42 := p39.add p41 (by decide +kernel)
  have p43 := hr 1
  have p44 := p43.mul p43
  have p45 := p43.scale 0x186a0
  have p46 := p45.lift 1
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p49 := p48.mul p0
  have p50 := p49.mul p43
  have p51 := p50.mul p1
  have p52 := p43.scale 0xe8d4a51000
  have p53 := p52.lift 0
  have p54 := p53.lift 3
  have p55 := p54.sub p51 (by decide +kernel)
  have p56 := p47.scale 0x989680
  have p57 := p56.lift 0
  have p58 := p57.lift 3
  have p59 := p55.lift 1
  have p60 := p58.add p59 (by decide +kernel)
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p62 := p61.mul p55
  have p63 := p62.mul p55
  have p64 := p60.scale 0x2c68af0bb140000
  have p65 := p64.lift 0
  have p66 := p65.lift 3
  have p67 := p66.sub p63 (by decide +kernel)
  have p68 := p1.scale 0x2863c1f5cdae42f9540000000
  have p69 := p68.lift 0
  have p70 := p69.lift 0
  have p71 := p70.lift 1
  have p72 := p71.lift 1
  have p73 := p72.lift 3
  have p74 := p73.sub p67 (by decide +kernel)
  have p75 := p8.mul p74
  have p76 := p2.scale 0xbc143fa4e250eb3117d955a0000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 0
  have p79 := p78.lift 0
  have p80 := p79.lift 1
  have p81 := p80.lift 1
  have p82 := p81.lift 3
  have p83 := p82.lift 3
  have p84 := p83.add p75 (by decide +kernel)
  have p85 := p74.mul p84
  have p86 := p15.scale 0xe8d4a51000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 3
  have p90 := p55.lift 2
  have p91 := p89.add p90 (by decide +kernel)
  have p92 := p27.mul p74
  have p93 := p21.scale 0x7b426fab61f00de36399000000000
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 1
  have p98 := p97.lift 3
  have p99 := p98.lift 3
  have p100 := p99.add p92 (by decide +kernel)
  have p101 := p100.lift 2
  have p102 := p91.scale 0xd3c21bcecceda1000000
  have p103 := p102.lift 0
  have p104 := p103.lift 0
  have p105 := p104.lift 1
  have p106 := p105.lift 3
  have p107 := p101.add p106 (by decide +kernel)
  have p108 := p91.mul p107
  have p109 := p85.lift 2
  have p110 := p109.lift 2
  have p111 := p108.scale 0x58d15e176280000
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 3
  have p115 := p110.add p114 (by decide +kernel)
  have p116 := p42.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p117 := p116.lift 0
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 3
  have p126 := p125.lift 3
  have p127 := p126.sub p115 (by decide +kernel)
  have p128 := p0.mul p127
  have p129 := p54.sub p55 (by decide +kernel)
  have p130 := p129.scale 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 0
  have p134 := p133.lift 0
  have p135 := p134.lift 0
  have p136 := p135.lift 1
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p138.lift 2
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p141.lift 3
  have p143 := p142.lift 3
  have p144 := p128.sub p143 (by decide +kernel)
  have p145 := QR.atom (x:=t) (s:=s) (b:=b) ca 1 (↑ca) (by simp)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p147 := p145.mul p146
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p149 := p148.mul p43
  have p150 := p1.lift 1
  have p151 := p149.lift 3
  have p152 := p150.sub p151 (by decide +kernel)
  have p153 := p147.mul p152
  have p154 := p153.scale 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 0
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 3
  have p167 := p166.lift 3
  have p168 := p167.lift 3
  have p169 := p144.sub p168 (by decide +kernel)
  have p170 := QR.atom (x:=t) (s:=s) (b:=b) cb 1 (↑cb) (by simp)
  have p171 := p170.mul p146
  have p172 := p0.mul p1
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p175 := p174.mul p15
  have p176 := p173.scale 0x989680
  have p177 := p176.lift 2
  have p178 := p177.sub p175 (by decide +kernel)
  have p179 := p0.mul p178
  have p180 := p179.mul p43
  have p181 := p44.scale 0x989680
  have p182 := p181.lift 0
  have p183 := p182.lift 2
  have p184 := p180.lift 1
  have p185 := p183.add p184 (by decide +kernel)
  have p186 := p172.scale 0x989680
  have p187 := p186.lift 1
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p185.lift 3
  have p191 := p189.sub p190 (by decide +kernel)
  have p192 := p171.mul p191
  have p193 := p192.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p194 := p193.lift 0
  have p195 := p194.lift 0
  have p196 := p195.lift 0
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.lift 3
  have p203 := p202.lift 3
  have p204 := p203.lift 3
  have p205 := p169.sub p204 (by decide +kernel)
  have p206 := QR.atom (x:=t) (s:=s) (b:=b) cc 1 (↑cc) (by simp)
  have p207 := p206.mul p146
  have p208 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p209 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p210 := p209.mul p15
  have p211 := p208.scale 0x9c40
  have p212 := p211.lift 2
  have p213 := p212.sub p210 (by decide +kernel)
  have p214 := p213.lift 3
  have p215 := p1.scale 100
  have p216 := p215.lift 2
  have p217 := p214.sub p216 (by decide +kernel)
  have p218 := p207.mul p217
  have p219 := p218.scale 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000
  have p220 := p219.lift 0
  have p221 := p220.lift 0
  have p222 := p221.lift 0
  have p223 := p222.lift 0
  have p224 := p223.lift 0
  have p225 := p224.lift 0
  have p226 := p225.lift 1
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.lift 3
  have p232 := p231.lift 3
  have p233 := p232.lift 3
  have p234 := p205.sub p233 (by decide +kernel)
  refine p234.yes (m:=525) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree4 : Tree 4 :=
  (Bits.readTree 5 0x5ed1665ca8455b4df41697e6f980011006e8c20038001dc916c0d68d02a0eb5a3000220085fc4006f00dd184d40f1483220001080078a0e8cf52b0000840037886b0000a0016f3200dc001e46201a3002cec2)

theorem pass4 : tree4.run (checkTop cell4) ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] = true := by
  decide +kernel

theorem result4 {δ z T Q : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.53*T ≤ 1.012) :
    0 ≤ mount δ z T Q 0 :=
  peak cell4 (fun _ _ T _ => 0) cell4_ok _ pass4 hx l m h

def cell5 (ca cb cc : ℕ) (B : Block 4) : Bool :=
  let b := 346
  let a0 := IntWord.aff b 225 (B 0).1 (B 0).2
  let a1 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a2 := IntWord.const 53
  let a3 := IntWord.const 109
  let a4 := IntWord.const 529
  let a5 := a4.times a0
  let a6 := a3.times (IntWord.const 0xc350)
  let a7 := a6.bump b 225
  let a8 := a7.plus a5
  let a9 := a8.times a1
  let a10 := a2.times (IntWord.const 0x4a817c800)
  let a11 := a10.bump b 225
  let a12 := a11.bump b 1
  let a13 := a12.plus a9
  let a14 := a1.times a13
  let a15 := IntWord.aff b 5 (B 2).1 (B 2).2
  let a16 := IntWord.const 2
  let a17 := IntWord.const 26
  let a18 := a17.times a0
  let a19 := a16.times (IntWord.const 0x2625a0)
  let a20 := a19.bump b 225
  let a21 := a20.plus a18
  let a22 := IntWord.const 803
  let a23 := IntWord.const 19
  let a24 := a23.times a0
  let a25 := a22.times (IntWord.const 0x2710)
  let a26 := a25.bump b 225
  let a27 := a26.minus a24
  let a28 := a27.times a1
  let a29 := a21.times (IntWord.const 0x30d40)
  let a30 := a29.bump b 1
  let a31 := a30.plus a28
  let a32 := a31.bump b 5
  let a33 := a15.times (IntWord.const 0x4c4b40)
  let a34 := a33.bump b 225
  let a35 := a34.bump b 1
  let a36 := a32.plus a35
  let a37 := a15.times a36
  let a38 := a14.bump b 5
  let a39 := a38.bump b 5
  let a40 := a37.times (IntWord.const 2)
  let a41 := a40.bump b 1
  let a42 := a39.plus a41
  let a43 := IntWord.aff b 45 (B 1).1 (B 1).2
  let a44 := a43.times a43
  let a45 := a43.times (IntWord.const 0x186a0)
  let a46 := a45.bump b 45
  let a47 := a46.plus a44
  let a48 := IntWord.const 41
  let a49 := a48.times (IntWord.const 0x1388)
  let a50 := a49.bump b 5
  let a51 := a50.plus a15
  let a52 := IntWord.const 19
  let a53 := a52.times a1
  let a54 := a51.times (IntWord.const 10)
  let a55 := a54.bump b 1
  let a56 := a53.bump b 5
  let a57 := a55.plus a56
  let a58 := a0.times a57
  let a59 := a58.times a15
  let a60 := a43.times (IntWord.const 0x174876e800)
  let a61 := a60.bump b 225
  let a62 := a61.bump b 5
  let a63 := a62.bump b 5
  let a64 := a63.bump b 1
  let a65 := a59.bump b 45
  let a66 := a64.minus a65
  let a67 := IntWord.const 31
  let a68 := a67.times a0
  let a69 := a68.times a43
  let a70 := a69.times a1
  let a71 := a66.times (IntWord.const 10)
  let a72 := a70.bump b 5
  let a73 := a72.bump b 5
  let a74 := a71.minus a73
  let a75 := a47.times (IntWord.const 0x989680)
  let a76 := a75.bump b 225
  let a77 := a76.bump b 5
  let a78 := a77.bump b 5
  let a79 := a78.bump b 1
  let a80 := a74.bump b 45
  let a81 := a79.plus a80
  let a82 := IntWord.const 7
  let a83 := a82.times a74
  let a84 := a83.times a74
  let a85 := a81.times (IntWord.const 0x2c68af0bb140000)
  let a86 := a85.bump b 225
  let a87 := a86.bump b 5
  let a88 := a87.bump b 5
  let a89 := a88.bump b 1
  let a90 := a89.minus a84
  let a91 := a1.times (IntWord.const 0x2863c1f5cdae42f9540000000)
  let a92 := a91.bump b 225
  let a93 := a92.bump b 225
  let a94 := a93.bump b 45
  let a95 := a94.bump b 45
  let a96 := a95.bump b 5
  let a97 := a96.bump b 5
  let a98 := a97.bump b 5
  let a99 := a98.bump b 5
  let a100 := a99.bump b 1
  let a101 := a100.minus a90
  let a102 := a8.times a101
  let a103 := a2.times (IntWord.const 0xbc143fa4e250eb3117d955a0000000000)
  let a104 := a103.bump b 225
  let a105 := a104.bump b 225
  let a106 := a105.bump b 225
  let a107 := a106.bump b 45
  let a108 := a107.bump b 45
  let a109 := a108.bump b 5
  let a110 := a109.bump b 5
  let a111 := a110.bump b 5
  let a112 := a111.bump b 5
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.plus a102
  let a116 := a101.times a115
  let a117 := a15.times (IntWord.const 0xe8d4a51000)
  let a118 := a117.bump b 225
  let a119 := a118.bump b 45
  let a120 := a119.bump b 5
  let a121 := a120.bump b 1
  let a122 := a121.plus a74
  let a123 := a122.minus a121
  let a124 := a27.times a101
  let a125 := a21.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a126 := a125.bump b 225
  let a127 := a126.bump b 225
  let a128 := a127.bump b 45
  let a129 := a128.bump b 45
  let a130 := a129.bump b 5
  let a131 := a130.bump b 5
  let a132 := a131.bump b 5
  let a133 := a132.bump b 5
  let a134 := a133.bump b 1
  let a135 := a134.bump b 1
  let a136 := a135.plus a124
  let a137 := a123.times (IntWord.const 0xd3c21bcecceda1000000)
  let a138 := a137.bump b 225
  let a139 := a138.bump b 225
  let a140 := a139.bump b 45
  let a141 := a140.bump b 5
  let a142 := a141.bump b 5
  let a143 := a142.bump b 1
  let a144 := a136.plus a143
  let a145 := a123.times a144
  let a146 := a145.times (IntWord.const 0x58d15e176280000)
  let a147 := a146.bump b 225
  let a148 := a147.bump b 45
  let a149 := a148.bump b 5
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a116.plus a151
  let a153 := a42.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a154 := a153.bump b 225
  let a155 := a154.bump b 225
  let a156 := a155.bump b 225
  let a157 := a156.bump b 225
  let a158 := a157.bump b 45
  let a159 := a158.bump b 45
  let a160 := a159.bump b 45
  let a161 := a160.bump b 45
  let a162 := a161.bump b 5
  let a163 := a162.bump b 5
  let a164 := a163.bump b 5
  let a165 := a164.bump b 5
  let a166 := a165.bump b 5
  let a167 := a166.bump b 5
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.minus a152
  let a171 := a0.times a170
  let a172 := a43.times (IntWord.const 0xe8d4a51000)
  let a173 := a172.bump b 225
  let a174 := a173.bump b 5
  let a175 := a174.bump b 5
  let a176 := a175.bump b 1
  let a177 := a176.minus a74
  let a178 := a177.times (IntWord.const 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000)
  let a179 := a178.bump b 225
  let a180 := a179.bump b 225
  let a181 := a180.bump b 225
  let a182 := a181.bump b 225
  let a183 := a182.bump b 225
  let a184 := a183.bump b 45
  let a185 := a184.bump b 45
  let a186 := a185.bump b 45
  let a187 := a186.bump b 5
  let a188 := a187.bump b 5
  let a189 := a188.bump b 5
  let a190 := a189.bump b 5
  let a191 := a190.bump b 5
  let a192 := a191.bump b 5
  let a193 := a192.bump b 1
  let a194 := a193.bump b 1
  let a195 := a194.bump b 1
  let a196 := a171.minus a195
  let a197 := IntWord.const ca
  let a198 := IntWord.const 1
  let a199 := a197.times a198
  let a200 := IntWord.const 3
  let a201 := a200.times a43
  let a202 := a1.bump b 45
  let a203 := a201.bump b 1
  let a204 := a202.minus a203
  let a205 := a199.times a204
  let a206 := a205.times (IntWord.const 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000)
  let a207 := a206.bump b 225
  let a208 := a207.bump b 225
  let a209 := a208.bump b 225
  let a210 := a209.bump b 225
  let a211 := a210.bump b 225
  let a212 := a211.bump b 225
  let a213 := a212.bump b 45
  let a214 := a213.bump b 45
  let a215 := a214.bump b 45
  let a216 := a215.bump b 5
  let a217 := a216.bump b 5
  let a218 := a217.bump b 5
  let a219 := a218.bump b 5
  let a220 := a219.bump b 5
  let a221 := a220.bump b 5
  let a222 := a221.bump b 5
  let a223 := a222.bump b 5
  let a224 := a223.bump b 1
  let a225 := a224.bump b 1
  let a226 := a225.bump b 1
  let a227 := a196.minus a226
  let a228 := IntWord.const cb
  let a229 := a228.times a198
  let a230 := a0.times a1
  let a231 := IntWord.const 1
  let a232 := IntWord.const 223
  let a233 := a232.times a15
  let a234 := a231.times (IntWord.const 0x989680)
  let a235 := a234.bump b 5
  let a236 := a235.minus a233
  let a237 := a0.times a236
  let a238 := a237.times a43
  let a239 := a44.times (IntWord.const 0x989680)
  let a240 := a239.bump b 225
  let a241 := a240.bump b 5
  let a242 := a238.bump b 45
  let a243 := a241.plus a242
  let a244 := a230.times (IntWord.const 0x989680)
  let a245 := a244.bump b 45
  let a246 := a245.bump b 45
  let a247 := a246.bump b 5
  let a248 := a243.bump b 1
  let a249 := a247.minus a248
  let a250 := a229.times a249
  let a251 := a250.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a252 := a251.bump b 225
  let a253 := a252.bump b 225
  let a254 := a253.bump b 225
  let a255 := a254.bump b 225
  let a256 := a255.bump b 225
  let a257 := a256.bump b 45
  let a258 := a257.bump b 45
  let a259 := a258.bump b 5
  let a260 := a259.bump b 5
  let a261 := a260.bump b 5
  let a262 := a261.bump b 5
  let a263 := a262.bump b 5
  let a264 := a263.bump b 5
  let a265 := a264.bump b 5
  let a266 := a265.bump b 1
  let a267 := a266.bump b 1
  let a268 := a267.bump b 1
  let a269 := a227.minus a268
  let a270 := IntWord.const cc
  let a271 := a270.times a198
  let a272 := IntWord.const 253
  let a273 := IntWord.const 153
  let a274 := a273.times a15
  let a275 := a272.times (IntWord.const 0x9c40)
  let a276 := a275.bump b 5
  let a277 := a276.minus a274
  let a278 := a277.bump b 1
  let a279 := a1.times (IntWord.const 100)
  let a280 := a279.bump b 5
  let a281 := a278.minus a280
  let a282 := a271.times a281
  let a283 := a282.times (IntWord.const 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000)
  let a284 := a283.bump b 225
  let a285 := a284.bump b 225
  let a286 := a285.bump b 225
  let a287 := a286.bump b 225
  let a288 := a287.bump b 225
  let a289 := a288.bump b 225
  let a290 := a289.bump b 45
  let a291 := a290.bump b 45
  let a292 := a291.bump b 45
  let a293 := a292.bump b 45
  let a294 := a293.bump b 5
  let a295 := a294.bump b 5
  let a296 := a295.bump b 5
  let a297 := a296.bump b 5
  let a298 := a297.bump b 5
  let a299 := a298.bump b 5
  let a300 := a299.bump b 5
  let a301 := a300.bump b 1
  let a302 := a301.bump b 1
  let a303 := a302.bump b 1
  let a304 := a269.minus a303
  IntWord.pass b 0x627 a304

lemma cell5_ok (ca cb cc : ℕ) : Proves 4 0x186a0 (cell5 ca cb cc) (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (u 2) - cv ca*(u 3-3*u 1)
       - cv cb*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv cc*(1.012-1.53*u 2-u 3)) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![225,45,5,1]
  let b := 346
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p5 := p4.mul p0
  have p6 := p3.scale 0xc350
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := p8.mul p1
  have p10 := p2.scale 0x4a817c800
  have p11 := p10.lift 0
  have p12 := p11.lift 3
  have p13 := p12.add p9 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := hr 2
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p18 := p17.mul p0
  have p19 := p16.scale 0x2625a0
  have p20 := p19.lift 0
  have p21 := p20.add p18 (by decide +kernel)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p24 := p23.mul p0
  have p25 := p22.scale 0x2710
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p27.mul p1
  have p29 := p21.scale 0x30d40
  have p30 := p29.lift 3
  have p31 := p30.add p28 (by decide +kernel)
  have p32 := p31.lift 2
  have p33 := p15.scale 0x4c4b40
  have p34 := p33.lift 0
  have p35 := p34.lift 3
  have p36 := p32.add p35 (by decide +kernel)
  have p37 := p15.mul p36
  have p38 := p14.lift 2
  have p39 := p38.lift 2
  have p40 := p37.scale 2
  have p41 := p40.lift 3
  have p42 := p39.add p41 (by decide +kernel)
  have p43 := hr 1
  have p44 := p43.mul p43
  have p45 := p43.scale 0x186a0
  have p46 := p45.lift 1
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p49 := p48.scale 0x1388
  have p50 := p49.lift 2
  have p51 := p50.add p15 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p53 := p52.mul p1
  have p54 := p51.scale 10
  have p55 := p54.lift 3
  have p56 := p53.lift 2
  have p57 := p55.add p56 (by decide +kernel)
  have p58 := p0.mul p57
  have p59 := p58.mul p15
  have p60 := p43.scale 0x174876e800
  have p61 := p60.lift 0
  have p62 := p61.lift 2
  have p63 := p62.lift 2
  have p64 := p63.lift 3
  have p65 := p59.lift 1
  have p66 := p64.sub p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p68 := p67.mul p0
  have p69 := p68.mul p43
  have p70 := p69.mul p1
  have p71 := p66.scale 10
  have p72 := p70.lift 2
  have p73 := p72.lift 2
  have p74 := p71.sub p73 (by decide +kernel)
  have p75 := p47.scale 0x989680
  have p76 := p75.lift 0
  have p77 := p76.lift 2
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p74.lift 1
  have p81 := p79.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p83 := p82.mul p74
  have p84 := p83.mul p74
  have p85 := p81.scale 0x2c68af0bb140000
  have p86 := p85.lift 0
  have p87 := p86.lift 2
  have p88 := p87.lift 2
  have p89 := p88.lift 3
  have p90 := p89.sub p84 (by decide +kernel)
  have p91 := p1.scale 0x2863c1f5cdae42f9540000000
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.lift 2
  have p99 := p98.lift 2
  have p100 := p99.lift 3
  have p101 := p100.sub p90 (by decide +kernel)
  have p102 := p8.mul p101
  have p103 := p2.scale 0xbc143fa4e250eb3117d955a0000000000
  have p104 := p103.lift 0
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p109.lift 2
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 3
  have p114 := p113.lift 3
  have p115 := p114.add p102 (by decide +kernel)
  have p116 := p101.mul p115
  have p117 := p15.scale 0xe8d4a51000
  have p118 := p117.lift 0
  have p119 := p118.lift 1
  have p120 := p119.lift 2
  have p121 := p120.lift 3
  have p122 := p121.add p74 (by decide +kernel)
  have p123 := p122.sub p121 (by decide +kernel)
  have p124 := p27.mul p101
  have p125 := p21.scale 0x7b426fab61f00de36399000000000
  have p126 := p125.lift 0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.lift 2
  have p132 := p131.lift 2
  have p133 := p132.lift 2
  have p134 := p133.lift 3
  have p135 := p134.lift 3
  have p136 := p135.add p124 (by decide +kernel)
  have p137 := p123.scale 0xd3c21bcecceda1000000
  have p138 := p137.lift 0
  have p139 := p138.lift 0
  have p140 := p139.lift 1
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 3
  have p144 := p136.add p143 (by decide +kernel)
  have p145 := p123.mul p144
  have p146 := p145.scale 0x58d15e176280000
  have p147 := p146.lift 0
  have p148 := p147.lift 1
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p116.add p151 (by decide +kernel)
  have p153 := p42.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p154 := p153.lift 0
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 1
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p167.lift 3
  have p169 := p168.lift 3
  have p170 := p169.sub p152 (by decide +kernel)
  have p171 := p0.mul p170
  have p172 := p43.scale 0xe8d4a51000
  have p173 := p172.lift 0
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p175.lift 3
  have p177 := p176.sub p74 (by decide +kernel)
  have p178 := p177.scale 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 0
  have p181 := p180.lift 0
  have p182 := p181.lift 0
  have p183 := p182.lift 0
  have p184 := p183.lift 1
  have p185 := p184.lift 1
  have p186 := p185.lift 1
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 2
  have p191 := p190.lift 2
  have p192 := p191.lift 2
  have p193 := p192.lift 3
  have p194 := p193.lift 3
  have p195 := p194.lift 3
  have p196 := p171.sub p195 (by decide +kernel)
  have p197 := QR.atom (x:=t) (s:=s) (b:=b) ca 1 (↑ca) (by simp)
  have p198 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p199 := p197.mul p198
  have p200 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p201 := p200.mul p43
  have p202 := p1.lift 1
  have p203 := p201.lift 3
  have p204 := p202.sub p203 (by decide +kernel)
  have p205 := p199.mul p204
  have p206 := p205.scale 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 2
  have p217 := p216.lift 2
  have p218 := p217.lift 2
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p220.lift 2
  have p222 := p221.lift 2
  have p223 := p222.lift 2
  have p224 := p223.lift 3
  have p225 := p224.lift 3
  have p226 := p225.lift 3
  have p227 := p196.sub p226 (by decide +kernel)
  have p228 := QR.atom (x:=t) (s:=s) (b:=b) cb 1 (↑cb) (by simp)
  have p229 := p228.mul p198
  have p230 := p0.mul p1
  have p231 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p232 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p233 := p232.mul p15
  have p234 := p231.scale 0x989680
  have p235 := p234.lift 2
  have p236 := p235.sub p233 (by decide +kernel)
  have p237 := p0.mul p236
  have p238 := p237.mul p43
  have p239 := p44.scale 0x989680
  have p240 := p239.lift 0
  have p241 := p240.lift 2
  have p242 := p238.lift 1
  have p243 := p241.add p242 (by decide +kernel)
  have p244 := p230.scale 0x989680
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 2
  have p248 := p243.lift 3
  have p249 := p247.sub p248 (by decide +kernel)
  have p250 := p229.mul p249
  have p251 := p250.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p252 := p251.lift 0
  have p253 := p252.lift 0
  have p254 := p253.lift 0
  have p255 := p254.lift 0
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 1
  have p259 := p258.lift 2
  have p260 := p259.lift 2
  have p261 := p260.lift 2
  have p262 := p261.lift 2
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.lift 2
  have p266 := p265.lift 3
  have p267 := p266.lift 3
  have p268 := p267.lift 3
  have p269 := p227.sub p268 (by decide +kernel)
  have p270 := QR.atom (x:=t) (s:=s) (b:=b) cc 1 (↑cc) (by simp)
  have p271 := p270.mul p198
  have p272 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p273 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p274 := p273.mul p15
  have p275 := p272.scale 0x9c40
  have p276 := p275.lift 2
  have p277 := p276.sub p274 (by decide +kernel)
  have p278 := p277.lift 3
  have p279 := p1.scale 100
  have p280 := p279.lift 2
  have p281 := p278.sub p280 (by decide +kernel)
  have p282 := p271.mul p281
  have p283 := p282.scale 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000
  have p284 := p283.lift 0
  have p285 := p284.lift 0
  have p286 := p285.lift 0
  have p287 := p286.lift 0
  have p288 := p287.lift 0
  have p289 := p288.lift 0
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
  have p301 := p300.lift 3
  have p302 := p301.lift 3
  have p303 := p302.lift 3
  have p304 := p269.sub p303 (by decide +kernel)
  refine p304.yes (m:=0x627) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=225) rfl ?_
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree5 : Tree 4 :=
  (Bits.readTree 7 0x170067fd86817b459972a1156d37d05a5f9be60004401ba30800e00077244018800e6787c6c1a66fe750052a812748380016000f231002c00399e1f1b0699bf9d4011e632dea3b0eb29e52ea5000008058c52002c8048059805900566d1800040217f134f7187615075ad1800110042fe26a04a2005fc000840037886b0000a0016f32008f0085fc400bb001e462015600733c302c300dd18403a9002cec2)

theorem pass5 : tree5.run (checkTop cell5) ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] = true := by
  decide +kernel

theorem result5 {δ z T Q : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.53*T ≤ 1.012) :
    0 ≤ mount δ z T Q T :=
  peak cell5 (fun _ _ T _ => T) cell5_ok _ pass5 hx l m h

end Glacier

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

namespace Strong.Sample
variable {c k T Q : ℝ} {h s : V → ℝ}
variable (m : Sample G Y C w l h c k T)
include m
def roundFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k*x-(2*(c+k-(1-δ))+T)*t)

lemma rounded (p : Box G Y w l δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * roundFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      2*(1-δ)*(1-c) + (2*(c-(1-δ))+T)*lengthCost C w l + Q := by
  have t := p _ m.pn m.pu
  rw [m.weight,m.form] at t
  obtain ⟨a,b,e,j,cauchy⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := (2*((1-δ)-lengthCost C w l))*(∑ i ∈ Y\C, weighted w h i) -
    k*(∑ i ∈ Y\C,w i*(h i)^2) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (2*(c+k-(1-δ))+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold roundFee weighted; ring)
  · linarith only [t,ret,r,cauchy]


end Strong.Sample

namespace Swell
open Strong Soft Arcs Track Infer
open Gale (Shift field sq_bound)
open Strong.Sample (sqFee roundFee)
open Boost (Grant reward)
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L Λ : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
lemma box_bound (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.roundFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.rounded (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x


def capCost (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H L : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-L-0.24999*k-P-B))-a.V*F

def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*roundFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ n a δ z γ c k T E P B J F H R ≤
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

lemma sum_rate (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c (1+e) z a.Q A) (q' : Grant G X Y w t q c (1+e) z a.O B₀) :
    (∑ i ∈ tail Y t,rem w t i * job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost t₀ Λ K A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sq_bound m.survey cap nn nk u p' m.len m.gap s) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-R-0.24999*k-P-(γ*E+ν*J)) by linarith only [cost m cheap]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff field
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (claim : Suffices t₀ Λ K A B₀ n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost t₀ Λ K A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R
  let cost := job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c (1+e) z a.Q A := by
    refine ⟨claim.1.2.2.1,claim.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c (1+e) z a.O B₀ := by
    refine ⟨claim.1.2.2.2.1,claim.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m cheap s cp nn claim.1 nx ux ny uy bp bq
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

open Bay (den hit al total share overall amount charge pick pick_fits extraPay Stage between Mix balance menu)

variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}

def quote (t₀ Λ K δ z k e T _γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*(3.5*δ)*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)

def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2*y-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)

def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  a*γ+m*(3.5*δ)-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ

def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  m*(3.5*δ)+Y*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ

def primary (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)

def secondary (t₀ Λ δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o a t k f*γ

def third (t₀ z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k

def fourth (t₀ z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + 2*t₀*s + ν*a-i)-share p a k * ν

structure Pass (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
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
  first : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third t₀ z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth t₀ z k ν s b M Y w j p t i f

structure Table (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f

def award (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v 0 + test t₀ Λ δ z k e s b w v x y 0 f +
      mark t₀ Λ δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope t₀ Λ δ z T γ s b m Y x y*u +
    k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + 2*t₀*s + ν*(1+2*Y))*J

lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j + test t₀ Λ δ z k e s b w v x y i f +
        mark t₀ Λ δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope t₀ Λ δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + 2*t₀*s + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply Swell.net common p₀.ni p₀.nj tight
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e (3.5*δ) s b m M Y w v
    k*(r-tariff t₀ Λ ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H L ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold Bay.charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,roundFee,amount,overall,zero_mul,add_zero,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold overall at w₁
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]

theorem deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (tab : Table t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) n (menu z k e (3.5*δ) s b m M Y w v)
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
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm (mul_nonneg (by norm_num) g.pd.le),a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (proceed g tight r₀ tab.nY d)⟩


open Bay.Haven (lerp lerp_nonneg reach rate fee)
open Bay.Slate (loss)
variable {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ Δ : ℝ}

lemma one (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ primary t₀ Λ (Δ-R₀) δ z k e T γ₀ (5*z) 0 L₀ s b m M Y w v j p o t x y i f E)
    (r : 0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f E) :
    0 ≤ primary t₀ Λ (Δ-(lerp u R₀ R₁)) δ z k e T (lerp u γ₀ γ₁) (5*z+u*H₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f E := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold primary quote mark lerp
  dsimp only
  ring

lemma two (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ secondary t₀ Λ δ z k T γ₀ s b m Y j p o t x y f)
    (r : 0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f) :
    0 ≤ secondary t₀ Λ δ z k T (lerp u γ₀ γ₁) s b m Y j p o t x y f := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold secondary slope lerp
  dsimp only
  ring

def Pair (t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f : ℝ) :=
   Pass t₀ Λ (Δ-R₀) δ z k e T γ₀ ν (5*z) 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f

theorem Pair.sound (nt : 0 ≤ u) (ut : u ≤ 1)
    (g : Pair t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f) :
    Pass t₀ Λ (Δ-lerp u R₀ R₁) δ z k e T (lerp u γ₀ γ₁) ν (5*z+u*H₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f := by
  obtain ⟨l,r,q,t'⟩ := g
  exact ⟨l.nj,l.np,l.pt,l.nt,l.ut,l.no,l.uo,l.nx,l.ux,l.ny,l.uy,l.ni,
    one nt ut l.first r,one nt ut l.last q,two nt ut l.two t',l.three,l.four⟩


variable {a : ℝ}
def Joint (t₀ Λ Δ δ a z T R₀ R₁ H₁ : ℝ) :=
    ∃ s b m M Y w v, 0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ w ∧ 0 ≤ v ∧
      ∀ f, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
        Pair t₀ Λ Δ δ z (z*a) (reach δ z) T (fee δ T R₀) (fee δ T R₁) (rate δ z T)
          R₀ R₁ H₁ (loss δ z R₀) (loss δ z R₁) s b m M Y w v j p o t x y i f

lemma Joint.table (g : Joint t₀ Λ Δ δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table t₀ Λ (Δ-R) δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      (5*z+u*H₁) (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Bay.Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩

end Swell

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

namespace Swell.Heron
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)









def heron0On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))
  let a47 := (((FastWord.const 31).times a27).times a15).times a46
  let a49 := (a15.times (FastWord.const 100000)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a89 := FastWord.const 24999
  let a102 := (((((a47.times (FastWord.const 10)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).times (FastWord.const 10000)).minus (((a5.plus a9).times (((((((((a15.times (FastWord.const 1000000000000000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60).minus a47).bump b 15).minus (((((((a89.times a17).times (FastWord.const 100000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60))).bump b 15)
  let a103 := FastWord.const 1
  let a108 := (FastWord.const gW).times a3
  let a109 := a108.times a15
  let a112 := (FastWord.const gV).times a3
  let a118 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a126 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a131 := (((a118.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a126.bump b 15)
  let a154 := (a102.times (FastWord.const 40000000)).minus (((((a54.times (FastWord.const 2)).plus (a62.times a103)).times (((((((((a1.times a109).times a112).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a112.times a112).times a131)).times a59).plus ((((((((a108.times a108).times a15).times ((FastWord.const 5).times a15)).times (FastWord.const 20000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3))).bump b 1).bump b 60)
  let a170 := (FastWord.const gU).times a3
  let a177 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a180 := ((a177.times (FastWord.const 1000)).bump b 60).plus a34
  let a181 := a27.times a180
  let a185 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a181.bump b 3)
  let a210 := ((a154.minus (((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)).times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).bump b 60).plus ((((((a54.times a170).times (((((a1.times a185).times a59).times (FastWord.const 100)).bump b 60).minus ((a170.times ((((((a181.times a180).minus ((((a27.times a177).times (FastWord.const 100000000)).bump b 60).bump b 60)).times (FastWord.const 100)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 4000000000)).bump b 1).bump b 15).bump b 3)
  let a212 := (FastWord.const rX).times a3
  let a233 := (FastWord.const rY).times a3
  let a234 := a62.times a233
  let a250 := ((a54.times a212).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a52.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a212).bump b 240))).plus ((a234.times ((((((a52.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a103).times a233).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a259 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a290 := ((a17.times (((a250.times (FastWord.const 20)).bump b 3).plus ((((a1.times a54).times a212).plus a234).times ((((((a109.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a112.times ((a131.bump b 240).minus a259)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a118.minus a49).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a126).bump b 15)).bump b 240).minus a259)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a311 := (FastWord.const rP).times a3
  let a335 := (a25.times (((a210.bump b 240).bump b 240).plus (((((a290.bump b 60).plus ((((((((((a1.times a17).times a170).times a54).times a212).times a185).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60))).minus (((((((((((a17.times ((((a6.minus a311).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a89.times ((FastWord.const rO).times a3)))).times a25).plus ((a311.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 40000000000000000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240)
  FastWord.pass b 960 a335

def heron0 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron0On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 1000000000000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 100000
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 10000000000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 100000000000000000000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 10
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := p15.scale 1000000000000000000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 3
  have p88 := p87.sub p47 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p90 := p89.mul p17
  have p91 := p88.lift 1
  have p92 := p90.scale 100000000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := p81.mul p98
  have p100 := p80.scale 10000
  have p101 := p99.lift 1
  have p102 := p100.sub p101 (by decide +kernel)
  have p103 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p104 := p62.mul p103
  have p105 := p54.scale 2
  have p106 := p105.add p104 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p108 := p107.mul p3
  have p109 := p108.mul p15
  have p110 := p1.mul p109
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p112 := p111.mul p3
  have p113 := p110.mul p112
  have p114 := p112.mul p112
  have p115 := p0.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.sub p17 (by decide +kernel)
  have p119 := p27.mul p15
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p121 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p122 := p121.mul p15
  have p123 := p120.scale 80000
  have p124 := p123.lift 2
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p119.mul p125
  have p127 := p118.scale 2000000
  have p128 := p127.lift 0
  have p129 := p128.lift 2
  have p130 := p126.lift 1
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p114.mul p131
  have p133 := p113.scale 200000000000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.add p132 (by decide +kernel)
  have p138 := p137.mul p59
  have p139 := p108.mul p108
  have p140 := p139.mul p15
  have p141 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p142 := p141.mul p15
  have p143 := p140.mul p142
  have p144 := p143.scale 20000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p138.add p148 (by decide +kernel)
  have p150 := p106.mul p149
  have p151 := p102.scale 40000000
  have p152 := p150.lift 0
  have p153 := p152.lift 3
  have p154 := p151.sub p153 (by decide +kernel)
  have p155 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p156 := p155.mul p3
  have p157 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p158 := p157.mul p27
  have p159 := p156.mul p158
  have p160 := p159.mul p34
  have p161 := p160.scale 200000000000000000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p154.sub p167 (by decide +kernel)
  have p169 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p170 := p169.mul p3
  have p171 := p54.mul p170
  have p172 := p15.lift 0
  have p173 := p27.lift 2
  have p174 := p172.add p173 (by decide +kernel)
  have p175 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p176 := p30.scale 100
  have p177 := p176.add p175 (by decide +kernel)
  have p178 := p177.scale 1000
  have p179 := p178.lift 3
  have p180 := p179.add p34 (by decide +kernel)
  have p181 := p27.mul p180
  have p182 := p174.scale 100000
  have p183 := p182.lift 3
  have p184 := p181.lift 2
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p1.mul p185
  have p187 := p186.mul p59
  have p188 := p181.mul p180
  have p189 := p27.mul p177
  have p190 := p189.scale 100000000
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p188.sub p192 (by decide +kernel)
  have p194 := p193.scale 100
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p46.lift 3
  have p198 := p196.sub p197 (by decide +kernel)
  have p199 := p170.mul p198
  have p200 := p187.scale 100
  have p201 := p200.lift 3
  have p202 := p199.lift 1
  have p203 := p201.sub p202 (by decide +kernel)
  have p204 := p171.mul p203
  have p205 := p168.lift 3
  have p206 := p204.scale 4000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.add p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p212 := p211.mul p3
  have p213 := p54.mul p212
  have p214 := p52.mul p59
  have p215 := p214.lift 4
  have p216 := p11.scale 10000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p215.sub p219 (by decide +kernel)
  have p221 := p1.mul p220
  have p222 := p27.mul p17
  have p223 := p52.scale 10000000000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p225.add p222 (by decide +kernel)
  have p227 := p226.mul p212
  have p228 := p221.scale 100000
  have p229 := p227.lift 4
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p213.mul p230
  have p232 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p233 := p232.mul p3
  have p234 := p62.mul p233
  have p235 := p17.mul p103
  have p236 := p235.mul p233
  have p237 := p52.scale 20000000000
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.lift 0
  have p241 := p239.sub p240 (by decide +kernel)
  have p242 := p241.lift 4
  have p243 := p11.scale 20000000000
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.sub p246 (by decide +kernel)
  have p248 := p234.mul p247
  have p249 := p248.scale 50000
  have p250 := p231.add p249 (by decide +kernel)
  have p251 := p1.mul p54
  have p252 := p251.mul p212
  have p253 := p252.add p234 (by decide +kernel)
  have p254 := p131.lift 4
  have p255 := p11.scale 200000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p254.sub p259 (by decide +kernel)
  have p261 := p112.mul p260
  have p262 := p109.scale 200000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 4
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p253.mul p267
  have p269 := p250.scale 20
  have p270 := p269.lift 2
  have p271 := p270.add p268 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p118.sub p49 (by decide +kernel)
  have p277 := p1.mul p126
  have p278 := p276.scale 2000000
  have p279 := p278.lift 0
  have p280 := p279.lift 2
  have p281 := p277.lift 1
  have p282 := p280.add p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p283.sub p259 (by decide +kernel)
  have p285 := p275.mul p284
  have p286 := p272.lift 4
  have p287 := p285.scale 1000000000000000
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p170
  have p293 := p292.mul p54
  have p294 := p293.mul p212
  have p295 := p294.mul p185
  have p296 := p290.lift 3
  have p297 := p295.scale 2000000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p296.add p301 (by decide +kernel)
  have p303 := p210.lift 4
  have p304 := p303.lift 4
  have p305 := p302.scale 2
  have p306 := p305.lift 0
  have p307 := p306.lift 3
  have p308 := p304.add p307 (by decide +kernel)
  have p309 := p25.mul p308
  have p310 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p311 := p310.mul p3
  have p312 := p6.sub p311 (by decide +kernel)
  have p313 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p315 := p314.mul p3
  have p316 := p89.mul p315
  have p317 := p313.scale 100000
  have p318 := p317.add p316 (by decide +kernel)
  have p319 := p312.mul p318
  have p320 := p319.mul p25
  have p321 := p311.mul p21
  have p322 := p321.scale 10000000000
  have p323 := p320.add p322 (by decide +kernel)
  have p324 := p17.mul p323
  have p325 := p324.scale 40000000000000000
  have p326 := p325.lift 0
  have p327 := p326.lift 0
  have p328 := p327.lift 1
  have p329 := p328.lift 2
  have p330 := p329.lift 2
  have p331 := p330.lift 3
  have p332 := p331.lift 3
  have p333 := p332.lift 4
  have p334 := p333.lift 4
  have p335 := p309.sub p334 (by decide +kernel)
  refine p335.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron1On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))
  let a47 := (((FastWord.const 31).times a27).times a15).times a46
  let a49 := (a15.times (FastWord.const 100000)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a89 := FastWord.const 24999
  let a102 := (((((a47.times (FastWord.const 10)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).times (FastWord.const 10000)).minus (((a5.plus a9).times (((((((((a15.times (FastWord.const 1000000000000000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60).minus a47).bump b 15).minus (((((((a89.times a17).times (FastWord.const 100000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60))).bump b 15)
  let a103 := FastWord.const 1
  let a108 := (FastWord.const gW).times a3
  let a109 := a108.times a15
  let a112 := (FastWord.const gV).times a3
  let a118 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a126 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a131 := (((a118.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a126.bump b 15)
  let a154 := (a102.times (FastWord.const 40000000)).minus (((((a54.times (FastWord.const 2)).plus (a62.times a103)).times (((((((((a1.times a109).times a112).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a112.times a112).times a131)).times a59).plus ((((((((a108.times a108).times a15).times ((FastWord.const 5).times a15)).times (FastWord.const 20000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3))).bump b 1).bump b 60)
  let a159 := ((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)
  let a170 := (FastWord.const gU).times a3
  let a177 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a180 := ((a177.times (FastWord.const 1000)).bump b 60).plus a34
  let a181 := a27.times a180
  let a185 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a181.bump b 3)
  let a210 := ((a154.minus ((((((((a159.times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).bump b 60).plus ((((((a54.times a170).times (((((a1.times a185).times a59).times (FastWord.const 100)).bump b 60).minus ((a170.times ((((((a181.times a180).minus ((((a27.times a177).times (FastWord.const 100000000)).bump b 60).bump b 60)).times (FastWord.const 100)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 4000000000)).bump b 1).bump b 15).bump b 3)
  let a212 := (FastWord.const rX).times a3
  let a233 := (FastWord.const rY).times a3
  let a234 := a62.times a233
  let a250 := ((a54.times a212).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a52.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a212).bump b 240))).plus ((a234.times ((((((a52.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a103).times a233).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a251 := a1.times a54
  let a259 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a290 := ((a17.times (((a250.times (FastWord.const 20)).bump b 3).plus (((a251.times a212).plus a234).times ((((((a109.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a112.times ((a131.bump b 240).minus a259)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a118.minus a49).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a126).bump b 15)).bump b 240).minus a259)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a291 := a1.times a17
  let a320 := a27.times (((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a34).times (FastWord.const 10000000000000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46))
  let a366 := ((((a10.times a320).plus (((((a159.times (FastWord.const 500000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60)).bump b 15).minus (((((a54.times a27).times (((((a1.times a59).bump b 60).plus (((a34.times (FastWord.const 100000)).bump b 15).bump b 3)).times (FastWord.const 100000)).plus ((a291.times a212).bump b 60))).times (FastWord.const 1000)).bump b 1).bump b 3)).minus ((((a62.times ((((((a59.bump b 1).minus (((a52.times (FastWord.const 100000)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a103).times (FastWord.const 50000)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 100000)).plus (((a17.times a233).bump b 1).bump b 60))).times (FastWord.const 100000000)).bump b 1).bump b 3)
  let a381 := (((a210.bump b 240).bump b 240).plus (((((a290.bump b 60).plus (((((((((a291.times a170).times a54).times a212).times a185).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)).plus (((((((a366.minus (((((((a251.times a170).times a181).times (FastWord.const 100000000)).bump b 1).bump b 15).bump b 3).bump b 3)).times a34).times (FastWord.const 400000000)).bump b 15).bump b 3).bump b 240).bump b 240)
  let a384 := (FastWord.const rP).times a3
  let a411 := ((((((((a17.times ((((a6.minus a384).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a89.times ((FastWord.const rO).times a3)))).times a25).plus ((a384.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 1000)).bump b 1).bump b 1).bump b 3).bump b 60).bump b 60).plus ((((((a384.times a10).times a17).times a320).times a34).bump b 15).bump b 240)).times (FastWord.const 40000000000000)
  FastWord.pass b 960 ((a25.times a381).minus ((((a411.bump b 15).bump b 3).bump b 240).bump b 240))

def heron1 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron1On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 1000000000000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 100000
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 10000000000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 100000000000000000000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 10
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := p15.scale 1000000000000000000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 3
  have p88 := p87.sub p47 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p90 := p89.mul p17
  have p91 := p88.lift 1
  have p92 := p90.scale 100000000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := p81.mul p98
  have p100 := p80.scale 10000
  have p101 := p99.lift 1
  have p102 := p100.sub p101 (by decide +kernel)
  have p103 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p104 := p62.mul p103
  have p105 := p54.scale 2
  have p106 := p105.add p104 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p108 := p107.mul p3
  have p109 := p108.mul p15
  have p110 := p1.mul p109
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p112 := p111.mul p3
  have p113 := p110.mul p112
  have p114 := p112.mul p112
  have p115 := p0.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.sub p17 (by decide +kernel)
  have p119 := p27.mul p15
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p121 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p122 := p121.mul p15
  have p123 := p120.scale 80000
  have p124 := p123.lift 2
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p119.mul p125
  have p127 := p118.scale 2000000
  have p128 := p127.lift 0
  have p129 := p128.lift 2
  have p130 := p126.lift 1
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p114.mul p131
  have p133 := p113.scale 200000000000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.add p132 (by decide +kernel)
  have p138 := p137.mul p59
  have p139 := p108.mul p108
  have p140 := p139.mul p15
  have p141 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p142 := p141.mul p15
  have p143 := p140.mul p142
  have p144 := p143.scale 20000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p138.add p148 (by decide +kernel)
  have p150 := p106.mul p149
  have p151 := p102.scale 40000000
  have p152 := p150.lift 0
  have p153 := p152.lift 3
  have p154 := p151.sub p153 (by decide +kernel)
  have p155 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p156 := p155.mul p3
  have p157 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p158 := p157.mul p27
  have p159 := p156.mul p158
  have p160 := p159.mul p34
  have p161 := p160.scale 200000000000000000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p154.sub p167 (by decide +kernel)
  have p169 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p170 := p169.mul p3
  have p171 := p54.mul p170
  have p172 := p15.lift 0
  have p173 := p27.lift 2
  have p174 := p172.add p173 (by decide +kernel)
  have p175 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p176 := p30.scale 100
  have p177 := p176.add p175 (by decide +kernel)
  have p178 := p177.scale 1000
  have p179 := p178.lift 3
  have p180 := p179.add p34 (by decide +kernel)
  have p181 := p27.mul p180
  have p182 := p174.scale 100000
  have p183 := p182.lift 3
  have p184 := p181.lift 2
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p1.mul p185
  have p187 := p186.mul p59
  have p188 := p181.mul p180
  have p189 := p27.mul p177
  have p190 := p189.scale 100000000
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p188.sub p192 (by decide +kernel)
  have p194 := p193.scale 100
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p46.lift 3
  have p198 := p196.sub p197 (by decide +kernel)
  have p199 := p170.mul p198
  have p200 := p187.scale 100
  have p201 := p200.lift 3
  have p202 := p199.lift 1
  have p203 := p201.sub p202 (by decide +kernel)
  have p204 := p171.mul p203
  have p205 := p168.lift 3
  have p206 := p204.scale 4000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.add p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p212 := p211.mul p3
  have p213 := p54.mul p212
  have p214 := p52.mul p59
  have p215 := p214.lift 4
  have p216 := p11.scale 10000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p215.sub p219 (by decide +kernel)
  have p221 := p1.mul p220
  have p222 := p27.mul p17
  have p223 := p52.scale 10000000000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p225.add p222 (by decide +kernel)
  have p227 := p226.mul p212
  have p228 := p221.scale 100000
  have p229 := p227.lift 4
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p213.mul p230
  have p232 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p233 := p232.mul p3
  have p234 := p62.mul p233
  have p235 := p17.mul p103
  have p236 := p235.mul p233
  have p237 := p52.scale 20000000000
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.lift 0
  have p241 := p239.sub p240 (by decide +kernel)
  have p242 := p241.lift 4
  have p243 := p11.scale 20000000000
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.sub p246 (by decide +kernel)
  have p248 := p234.mul p247
  have p249 := p248.scale 50000
  have p250 := p231.add p249 (by decide +kernel)
  have p251 := p1.mul p54
  have p252 := p251.mul p212
  have p253 := p252.add p234 (by decide +kernel)
  have p254 := p131.lift 4
  have p255 := p11.scale 200000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p254.sub p259 (by decide +kernel)
  have p261 := p112.mul p260
  have p262 := p109.scale 200000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 4
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p253.mul p267
  have p269 := p250.scale 20
  have p270 := p269.lift 2
  have p271 := p270.add p268 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p118.sub p49 (by decide +kernel)
  have p277 := p1.mul p126
  have p278 := p276.scale 2000000
  have p279 := p278.lift 0
  have p280 := p279.lift 2
  have p281 := p277.lift 1
  have p282 := p280.add p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p283.sub p259 (by decide +kernel)
  have p285 := p275.mul p284
  have p286 := p272.lift 4
  have p287 := p285.scale 1000000000000000
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p170
  have p293 := p292.mul p54
  have p294 := p293.mul p212
  have p295 := p294.mul p185
  have p296 := p290.lift 3
  have p297 := p295.scale 2000000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p296.add p301 (by decide +kernel)
  have p303 := p210.lift 4
  have p304 := p303.lift 4
  have p305 := p302.scale 2
  have p306 := p305.lift 0
  have p307 := p306.lift 3
  have p308 := p304.add p307 (by decide +kernel)
  have p309 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p310 := p309.scale 5000
  have p311 := p310.lift 3
  have p312 := p311.add p34 (by decide +kernel)
  have p313 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p314 := p313.mul p46
  have p315 := p312.scale 10000000000000
  have p316 := p315.lift 0
  have p317 := p316.lift 2
  have p318 := p317.lift 2
  have p319 := p318.add p314 (by decide +kernel)
  have p320 := p27.mul p319
  have p321 := p10.mul p320
  have p322 := p159.scale 500000000000000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 3
  have p327 := p321.add p326 (by decide +kernel)
  have p328 := p54.mul p27
  have p329 := p1.mul p59
  have p330 := p329.lift 3
  have p331 := p34.scale 100000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p291.mul p212
  have p336 := p334.scale 100000
  have p337 := p335.lift 3
  have p338 := p336.add p337 (by decide +kernel)
  have p339 := p328.mul p338
  have p340 := p327.lift 1
  have p341 := p339.scale 1000
  have p342 := p341.lift 0
  have p343 := p342.lift 2
  have p344 := p340.sub p343 (by decide +kernel)
  have p345 := p59.lift 0
  have p346 := p52.scale 100000
  have p347 := p346.lift 1
  have p348 := p347.lift 2
  have p349 := p345.sub p348 (by decide +kernel)
  have p350 := p34.mul p103
  have p351 := p349.lift 3
  have p352 := p350.scale 50000
  have p353 := p352.lift 0
  have p354 := p353.lift 1
  have p355 := p354.lift 2
  have p356 := p351.add p355 (by decide +kernel)
  have p357 := p17.mul p233
  have p358 := p356.scale 100000
  have p359 := p357.lift 0
  have p360 := p359.lift 3
  have p361 := p358.add p360 (by decide +kernel)
  have p362 := p62.mul p361
  have p363 := p362.scale 100000000
  have p364 := p363.lift 0
  have p365 := p364.lift 2
  have p366 := p344.sub p365 (by decide +kernel)
  have p367 := p251.mul p170
  have p368 := p367.mul p181
  have p369 := p368.scale 100000000
  have p370 := p369.lift 0
  have p371 := p370.lift 1
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p366.sub p373 (by decide +kernel)
  have p375 := p374.mul p34
  have p376 := p375.scale 400000000
  have p377 := p376.lift 1
  have p378 := p377.lift 2
  have p379 := p378.lift 4
  have p380 := p379.lift 4
  have p381 := p308.add p380 (by decide +kernel)
  have p382 := p25.mul p381
  have p383 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p384 := p383.mul p3
  have p385 := p6.sub p384 (by decide +kernel)
  have p386 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p387 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p388 := p387.mul p3
  have p389 := p89.mul p388
  have p390 := p386.scale 100000
  have p391 := p390.add p389 (by decide +kernel)
  have p392 := p385.mul p391
  have p393 := p392.mul p25
  have p394 := p384.mul p21
  have p395 := p394.scale 10000000000
  have p396 := p393.add p395 (by decide +kernel)
  have p397 := p17.mul p396
  have p398 := p384.mul p10
  have p399 := p398.mul p17
  have p400 := p399.mul p320
  have p401 := p400.mul p34
  have p402 := p397.scale 1000
  have p403 := p402.lift 0
  have p404 := p403.lift 0
  have p405 := p404.lift 2
  have p406 := p405.lift 3
  have p407 := p406.lift 3
  have p408 := p401.lift 1
  have p409 := p408.lift 4
  have p410 := p407.add p409 (by decide +kernel)
  have p411 := p410.scale 40000000000000
  have p412 := p411.lift 1
  have p413 := p412.lift 2
  have p414 := p413.lift 4
  have p415 := p414.lift 4
  have p416 := p382.sub p415 (by decide +kernel)
  refine p416.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron2On (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a33 := FastWord.aff b 60 A3.1 A3.2
  let a38 := FastWord.const capB
  let a60 := a29.times (((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a33).times (FastWord.const 10000000000000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times (a15.times (((((a38.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a29.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a33).bump b 3)))))))
  let a69 := (FastWord.const gS).times a3
  let a71 := (FastWord.const rX).times a3
  let a93 := FastWord.const 1
  let a104 := ((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a29)).times (FastWord.const 500000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60).plus (a4.times a60)).minus ((((((a69.times a71).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a33.bump b 3))).times (FastWord.const 100000000)).bump b 1).bump b 3)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a33.times a93).bump b 1).bump b 3))).times (FastWord.const 5000000000000)).bump b 1).bump b 3)
  let a125 := (FastWord.const rP).times a3
  let a139 := ((a25.times (a104.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a69).times a71).times (a29.times (((((a38.times (FastWord.const 100)).plus (FastWord.const 9)).times (FastWord.const 1000)).bump b 60).plus a33))).times (FastWord.const 1000)).bump b 1).bump b 3).bump b 3))).times (FastWord.const 200000)).plus (((((a6.minus a125).times ((a93.times (FastWord.const 100000)).plus (a93.times ((FastWord.const rO).times a3)))).times a25).plus ((a125.times a21).times (FastWord.const 200000))).times a60)
  FastWord.pass b 960 a139

def heron2 (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  heron2On gY rJ rT gM capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := hr 0
  have p30 := p28.mul p29
  have p31 := p27.mul p30
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p33 := hr 3
  have p34 := p32.scale 5000
  have p35 := p34.lift 3
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p40 := p39.mul p15
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p42 := p41.mul p33
  have p43 := p40.scale 100
  have p44 := p43.lift 3
  have p45 := p42.lift 2
  have p46 := p44.add p45 (by decide +kernel)
  have p47 := p29.mul p46
  have p48 := p38.scale 1000000000000
  have p49 := p48.lift 0
  have p50 := p49.lift 2
  have p51 := p50.lift 3
  have p52 := p51.add p47 (by decide +kernel)
  have p53 := p15.mul p52
  have p54 := p37.mul p53
  have p55 := p36.scale 10000000000000
  have p56 := p55.lift 0
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.add p54 (by decide +kernel)
  have p60 := p29.mul p59
  have p61 := p4.mul p60
  have p62 := p31.scale 500000000000000000
  have p63 := p62.lift 0
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p66.add p61 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p71 := p70.mul p3
  have p72 := p69.mul p71
  have p73 := p72.mul p29
  have p74 := p6.lift 2
  have p75 := p74.add p15 (by decide +kernel)
  have p76 := p1.mul p75
  have p77 := p76.lift 3
  have p78 := p33.lift 2
  have p79 := p77.add p78 (by decide +kernel)
  have p80 := p73.mul p79
  have p81 := p80.scale 100000000
  have p82 := p81.lift 0
  have p83 := p82.lift 2
  have p84 := p67.sub p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p86 := p85.mul p3
  have p87 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p88 := p87.mul p3
  have p89 := p86.mul p88
  have p90 := p15.lift 0
  have p91 := p29.lift 2
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p94 := p33.mul p93
  have p95 := p92.scale 2
  have p96 := p95.lift 3
  have p97 := p94.lift 0
  have p98 := p97.lift 2
  have p99 := p96.add p98 (by decide +kernel)
  have p100 := p89.mul p99
  have p101 := p100.scale 5000000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 2
  have p104 := p84.sub p103 (by decide +kernel)
  have p105 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p106 := p105.mul p3
  have p107 := p1.mul p106
  have p108 := p107.mul p69
  have p109 := p108.mul p71
  have p110 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p111 := p38.scale 100
  have p112 := p111.add p110 (by decide +kernel)
  have p113 := p112.scale 1000
  have p114 := p113.lift 3
  have p115 := p114.add p33 (by decide +kernel)
  have p116 := p29.mul p115
  have p117 := p109.mul p116
  have p118 := p117.scale 1000
  have p119 := p118.lift 0
  have p120 := p119.lift 2
  have p121 := p120.lift 2
  have p122 := p104.sub p121 (by decide +kernel)
  have p123 := p25.mul p122
  have p124 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p125 := p124.mul p3
  have p126 := p6.sub p125 (by decide +kernel)
  have p127 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p128 := p127.mul p3
  have p129 := p93.mul p128
  have p130 := p93.scale 100000
  have p131 := p130.add p129 (by decide +kernel)
  have p132 := p126.mul p131
  have p133 := p132.mul p25
  have p134 := p125.mul p21
  have p135 := p134.scale 200000
  have p136 := p133.add p135 (by decide +kernel)
  have p137 := p136.mul p60
  have p138 := p123.scale 200000
  have p139 := p138.add p137 (by decide +kernel)
  refine p139.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron3On (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := (FastWord.const gS).times a3
  let a31 := (FastWord.const gB).times a3
  let a32 := FastWord.const 1
  let a37 := (FastWord.const gW).times a3
  let a49 := (FastWord.const rX).times a3
  let a71 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 2000000000)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 250000)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a93 := (((((((((((FastWord.const gH).times a3).times (FastWord.const 2000000000000000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (a31.times a32)).times a37).times a37).times a15)).plus (((((a1.times ((FastWord.const gU).times a3)).times a29).times a49).times (FastWord.const 200000)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a71.times a4).times (FastWord.const 2))).minus (((((((((a1.times a29).times a49).plus (a31.times ((FastWord.const rY).times a3))).times ((FastWord.const gV).times a3)).times (FastWord.const 1000000)).bump b 1).bump b 3).bump b 3).bump b 60)
  let a109 := (FastWord.const rP).times a3
  let a125 := ((a25.times (((a17.times a93).bump b 240).minus ((((((((((FastWord.const rI).times a3).times a11).times (FastWord.const 1000000000000000000000)).bump b 1).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60))).times (FastWord.const 100000)).plus (((((((a6.minus a109).times ((a32.times (FastWord.const 100000)).plus (a32.times ((FastWord.const rO).times a3)))).times a25).plus ((a109.times a21).times (FastWord.const 200000))).times a71).times a17).bump b 240)
  FastWord.pass b 960 a125

def heron3 (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron3On gY rJ rT gH gS gB gW gU rX rY gV rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 100000 (heron3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p49 := p48.mul p3
  have p50 := p47.mul p49
  have p51 := p50.scale 200000
  have p52 := p51.lift 2
  have p53 := p43.add p52 (by decide +kernel)
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p55 := hr 0
  have p56 := p54.mul p55
  have p57 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p58 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p59 := hr 3
  have p60 := p58.mul p59
  have p61 := p57.scale 250000
  have p62 := p61.lift 3
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p63.mul p15
  have p65 := p64.mul p15
  have p66 := p56.scale 2000000000
  have p67 := p66.lift 2
  have p68 := p67.lift 2
  have p69 := p68.lift 3
  have p70 := p65.lift 0
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p71.mul p4
  have p73 := p53.scale 5
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p75.lift 3
  have p77 := p72.scale 2
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := p1.mul p29
  have p80 := p79.mul p49
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p82 := p81.mul p3
  have p83 := p31.mul p82
  have p84 := p80.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p86 := p85.mul p3
  have p87 := p84.mul p86
  have p88 := p87.scale 1000000
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.lift 2
  have p92 := p91.lift 3
  have p93 := p78.sub p92 (by decide +kernel)
  have p94 := p17.mul p93
  have p95 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p96 := p95.mul p3
  have p97 := p96.mul p11
  have p98 := p94.lift 4
  have p99 := p97.scale 1000000000000000000000
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.lift 3
  have p106 := p98.sub p105 (by decide +kernel)
  have p107 := p25.mul p106
  have p108 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p109 := p108.mul p3
  have p110 := p6.sub p109 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p112 := p111.mul p3
  have p113 := p32.mul p112
  have p114 := p32.scale 100000
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := p110.mul p115
  have p117 := p116.mul p25
  have p118 := p109.mul p21
  have p119 := p118.scale 200000
  have p120 := p117.add p119 (by decide +kernel)
  have p121 := p120.mul p71
  have p122 := p121.mul p17
  have p123 := p107.scale 100000
  have p124 := p122.lift 4
  have p125 := p123.add p124 (by decide +kernel)
  refine p125.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron4On (gY rJ rT gH gS gB gW gU rI rP : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a10 := (a6.plus (a1.times ((FastWord.const gY).times a3))).plus ((FastWord.const rJ).times a3)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a29 := (FastWord.const gS).times a3
  let a37 := (FastWord.const gW).times a3
  let a68 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 2000000000)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 250000)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a75 := ((((((((((FastWord.const gH).times a3).times (FastWord.const 2000000000000000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (((FastWord.const gB).times a3).times (FastWord.const 1))).times a37).times a37).times a15)).plus ((((a1.times ((FastWord.const gU).times a3)).times a29).times (FastWord.const 20000000000)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a68.times a10).times (FastWord.const 2))
  let a92 := ((((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus ((((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11))).times (a75.minus (((((((FastWord.const rI).times a3).times (FastWord.const 10000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60))).minus (((((((FastWord.const rP).times a3).times a10).times a17).times a68).times (FastWord.const 200000)).bump b 240)
  FastWord.pass b 960 a92

def heron4 (gY rJ rT gH gS gB gW gU rI rP : ℕ) (B : Block 5) : Bool :=
  heron4On gY rJ rT gH gS gB gW gU rI rP (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 100000 (heron4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := p47.scale 20000000000
  have p49 := p48.lift 2
  have p50 := p43.add p49 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p52 := hr 0
  have p53 := p51.mul p52
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p55 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p56 := hr 3
  have p57 := p55.mul p56
  have p58 := p54.scale 250000
  have p59 := p58.lift 3
  have p60 := p59.sub p57 (by decide +kernel)
  have p61 := p60.mul p15
  have p62 := p61.mul p15
  have p63 := p53.scale 2000000000
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.lift 0
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p68.mul p10
  have p70 := p50.scale 5
  have p71 := p70.lift 0
  have p72 := p71.lift 2
  have p73 := p72.lift 3
  have p74 := p69.scale 2
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000000000
  have p79 := p78.lift 0
  have p80 := p79.lift 2
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p75.sub p82 (by decide +kernel)
  have p84 := p25.mul p83
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p86 := p85.mul p3
  have p87 := p86.mul p10
  have p88 := p87.mul p17
  have p89 := p88.mul p68
  have p90 := p89.scale 200000
  have p91 := p90.lift 4
  have p92 := p84.sub p91 (by decide +kernel)
  refine p92.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron5On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 100000)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 100000000)).bump b 60).bump b 60)))
  let a62 := (((FastWord.const 31).times a27).times a15).times a61
  let a64 := (a15.times (FastWord.const 100000)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a104 := FastWord.const 24999
  let a117 := ((((((a62.times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).times (FastWord.const 100)).minus ((((a5.plus a9).times ((((((((a15.times (FastWord.const 10000000000000000000000)).bump b 1).bump b 1).bump b 60).bump b 60).minus a62).bump b 15).minus ((((((a104.times a17).times (FastWord.const 1000000000000)).bump b 1).bump b 1).bump b 60).bump b 60))).bump b 15).bump b 3)
  let a118 := FastWord.const 1
  let a123 := (FastWord.const gW).times a3
  let a124 := a123.times a15
  let a127 := (FastWord.const gV).times a3
  let a133 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a141 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a146 := (((a133.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a141.bump b 15)
  let a177 := (((a61.times (FastWord.const 100)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))).bump b 60)
  let a191 := ((a69.times (FastWord.const 2)).plus (a77.times a118)).times (((((((((((a1.times a124).times a127).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a127.times a127).times a146)).times a74).bump b 60).bump b 60).plus ((((((a123.times a123).times a15).times ((((((((FastWord.const 5).times a15).times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).bump b 60).plus a177)).times (FastWord.const 20000)).bump b 15).bump b 15))
  let a219 := ((((a117.times (FastWord.const 4000000000)).bump b 3).minus (a191.bump b 1)).minus ((((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)).times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60)).minus ((((((((FastWord.const gH).times a3).times a177).times (FastWord.const 40000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3)
  let a221 := (FastWord.const gU).times a3
  let a228 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a229 := a27.times a228
  let a233 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a229.bump b 3)
  let a256 := (FastWord.const rX).times a3
  let a277 := (FastWord.const rY).times a3
  let a278 := a77.times a277
  let a294 := ((a69.times a256).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a67.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a256).bump b 240))).plus ((a278.times ((((((a67.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a118).times a277).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a303 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a334 := ((a17.times (((a294.times (FastWord.const 20)).bump b 3).plus ((((a1.times a69).times a256).plus a278).times ((((((a124.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a127.times ((a146.bump b 240).minus a303)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a133.minus a64).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a141).bump b 15)).bump b 240).minus a303)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a352 := (((a219.plus ((((((a69.times a221).times ((((a1.times a233).times a74).bump b 60).minus ((((a221.times (((a229.times a228).minus ((((a27.times a52).times (FastWord.const 100000000)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 400000000000)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a334.bump b 60).plus ((((((((((a1.times a17).times a221).times a69).times a256).times a233).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a355 := (FastWord.const rP).times a3
  FastWord.pass b 960 ((a25.times a352).minus (((((((((((a17.times ((((a6.minus a355).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a104.times ((FastWord.const rO).times a3)))).times a25).plus ((a355.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 40000000000000000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240))

def heron5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron5On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 100000
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 100000000
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 100000000
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 100000
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 100000
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 100000000000000000000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := p15.scale 10000000000000000000000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 3
  have p103 := p102.sub p62 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p105 := p104.mul p17
  have p106 := p103.lift 1
  have p107 := p105.scale 1000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p106.sub p111 (by decide +kernel)
  have p113 := p97.mul p112
  have p114 := p96.scale 100
  have p115 := p113.lift 1
  have p116 := p115.lift 2
  have p117 := p114.sub p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p119 := p77.mul p118
  have p120 := p69.scale 2
  have p121 := p120.add p119 (by decide +kernel)
  have p122 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p123 := p122.mul p3
  have p124 := p123.mul p15
  have p125 := p1.mul p124
  have p126 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p127 := p126.mul p3
  have p128 := p125.mul p127
  have p129 := p127.mul p127
  have p130 := p0.scale 10000000000
  have p131 := p130.lift 1
  have p132 := p131.lift 2
  have p133 := p132.sub p17 (by decide +kernel)
  have p134 := p27.mul p15
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p136 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p137 := p136.mul p15
  have p138 := p135.scale 80000
  have p139 := p138.lift 2
  have p140 := p139.add p137 (by decide +kernel)
  have p141 := p134.mul p140
  have p142 := p133.scale 2000000
  have p143 := p142.lift 0
  have p144 := p143.lift 2
  have p145 := p141.lift 1
  have p146 := p144.add p145 (by decide +kernel)
  have p147 := p129.mul p146
  have p148 := p128.scale 200000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p74
  have p154 := p123.mul p123
  have p155 := p154.mul p15
  have p156 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p157 := p156.mul p15
  have p158 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p159 := p158.mul p15
  have p160 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p161 := p160.mul p34
  have p162 := p159.scale 100
  have p163 := p162.lift 3
  have p164 := p161.lift 2
  have p165 := p163.add p164 (by decide +kernel)
  have p166 := p27.mul p165
  have p167 := p42.scale 1000000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p169.lift 3
  have p171 := p170.add p166 (by decide +kernel)
  have p172 := p15.mul p171
  have p173 := p61.scale 100
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p172.lift 3
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p157.scale 1000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 2
  have p181 := p180.lift 3
  have p182 := p181.lift 3
  have p183 := p182.add p177 (by decide +kernel)
  have p184 := p155.mul p183
  have p185 := p153.lift 3
  have p186 := p185.lift 3
  have p187 := p184.scale 20000
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p186.add p189 (by decide +kernel)
  have p191 := p121.mul p190
  have p192 := p117.scale 4000000000
  have p193 := p192.lift 2
  have p194 := p191.lift 0
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p197 := p196.mul p3
  have p198 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p199 := p198.mul p27
  have p200 := p197.mul p199
  have p201 := p200.mul p34
  have p202 := p201.scale 200000000000000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 2
  have p209 := p208.lift 3
  have p210 := p195.sub p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p212 := p211.mul p3
  have p213 := p212.mul p177
  have p214 := p213.scale 40000000000000000000
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 2
  have p219 := p210.sub p218 (by decide +kernel)
  have p220 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p221 := p220.mul p3
  have p222 := p69.mul p221
  have p223 := p15.lift 0
  have p224 := p27.lift 2
  have p225 := p223.add p224 (by decide +kernel)
  have p226 := p52.scale 1000
  have p227 := p226.lift 3
  have p228 := p227.add p34 (by decide +kernel)
  have p229 := p27.mul p228
  have p230 := p225.scale 100000
  have p231 := p230.lift 3
  have p232 := p229.lift 2
  have p233 := p231.sub p232 (by decide +kernel)
  have p234 := p1.mul p233
  have p235 := p234.mul p74
  have p236 := p229.mul p228
  have p237 := p27.mul p52
  have p238 := p237.scale 100000000
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p236.sub p240 (by decide +kernel)
  have p242 := p241.sub p61 (by decide +kernel)
  have p243 := p221.mul p242
  have p244 := p235.lift 3
  have p245 := p243.lift 1
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p244.sub p247 (by decide +kernel)
  have p249 := p222.mul p248
  have p250 := p249.scale 400000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p219.add p253 (by decide +kernel)
  have p255 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p256 := p255.mul p3
  have p257 := p69.mul p256
  have p258 := p67.mul p74
  have p259 := p258.lift 4
  have p260 := p11.scale 10000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p259.sub p263 (by decide +kernel)
  have p265 := p1.mul p264
  have p266 := p27.mul p17
  have p267 := p67.scale 10000000000
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.add p266 (by decide +kernel)
  have p271 := p270.mul p256
  have p272 := p265.scale 100000
  have p273 := p271.lift 4
  have p274 := p272.sub p273 (by decide +kernel)
  have p275 := p257.mul p274
  have p276 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p277 := p276.mul p3
  have p278 := p77.mul p277
  have p279 := p17.mul p118
  have p280 := p279.mul p277
  have p281 := p67.scale 20000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.lift 0
  have p285 := p283.sub p284 (by decide +kernel)
  have p286 := p285.lift 4
  have p287 := p11.scale 20000000000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.sub p290 (by decide +kernel)
  have p292 := p278.mul p291
  have p293 := p292.scale 50000
  have p294 := p275.add p293 (by decide +kernel)
  have p295 := p1.mul p69
  have p296 := p295.mul p256
  have p297 := p296.add p278 (by decide +kernel)
  have p298 := p146.lift 4
  have p299 := p11.scale 200000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p302.lift 2
  have p304 := p298.sub p303 (by decide +kernel)
  have p305 := p127.mul p304
  have p306 := p124.scale 200000000000
  have p307 := p306.lift 0
  have p308 := p307.lift 1
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.add p305 (by decide +kernel)
  have p312 := p297.mul p311
  have p313 := p294.scale 20
  have p314 := p313.lift 2
  have p315 := p314.add p312 (by decide +kernel)
  have p316 := p17.mul p315
  have p317 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p318 := p317.mul p3
  have p319 := p318.mul p11
  have p320 := p133.sub p64 (by decide +kernel)
  have p321 := p1.mul p141
  have p322 := p320.scale 2000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p321.lift 1
  have p326 := p324.add p325 (by decide +kernel)
  have p327 := p326.lift 4
  have p328 := p327.sub p303 (by decide +kernel)
  have p329 := p319.mul p328
  have p330 := p316.lift 4
  have p331 := p329.scale 1000000000000000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p1.mul p17
  have p336 := p335.mul p221
  have p337 := p336.mul p69
  have p338 := p337.mul p256
  have p339 := p338.mul p233
  have p340 := p334.lift 3
  have p341 := p339.scale 2000000
  have p342 := p341.lift 1
  have p343 := p342.lift 2
  have p344 := p343.lift 4
  have p345 := p344.lift 4
  have p346 := p340.add p345 (by decide +kernel)
  have p347 := p254.lift 4
  have p348 := p347.lift 4
  have p349 := p346.scale 2
  have p350 := p349.lift 0
  have p351 := p350.lift 3
  have p352 := p348.add p351 (by decide +kernel)
  have p353 := p25.mul p352
  have p354 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p355 := p354.mul p3
  have p356 := p6.sub p355 (by decide +kernel)
  have p357 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p358 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p359 := p358.mul p3
  have p360 := p104.mul p359
  have p361 := p357.scale 100000
  have p362 := p361.add p360 (by decide +kernel)
  have p363 := p356.mul p362
  have p364 := p363.mul p25
  have p365 := p355.mul p21
  have p366 := p365.scale 10000000000
  have p367 := p364.add p366 (by decide +kernel)
  have p368 := p17.mul p367
  have p369 := p368.scale 40000000000000000
  have p370 := p369.lift 0
  have p371 := p370.lift 0
  have p372 := p371.lift 1
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 3
  have p376 := p375.lift 3
  have p377 := p376.lift 4
  have p378 := p377.lift 4
  have p379 := p353.sub p378 (by decide +kernel)
  refine p379.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron6On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 100000)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 100000000)).bump b 60).bump b 60)))
  let a62 := (((FastWord.const 31).times a27).times a15).times a61
  let a64 := (a15.times (FastWord.const 100000)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a104 := FastWord.const 24999
  let a117 := ((((((a62.times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).times (FastWord.const 100)).minus ((((a5.plus a9).times ((((((((a15.times (FastWord.const 10000000000000000000000)).bump b 1).bump b 1).bump b 60).bump b 60).minus a62).bump b 15).minus ((((((a104.times a17).times (FastWord.const 1000000000000)).bump b 1).bump b 1).bump b 60).bump b 60))).bump b 15).bump b 3)
  let a118 := FastWord.const 1
  let a123 := (FastWord.const gW).times a3
  let a124 := a123.times a15
  let a127 := (FastWord.const gV).times a3
  let a133 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a141 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a146 := (((a133.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a141.bump b 15)
  let a177 := (((a61.times (FastWord.const 100)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))).bump b 60)
  let a191 := ((a69.times (FastWord.const 2)).plus (a77.times a118)).times (((((((((((a1.times a124).times a127).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a127.times a127).times a146)).times a74).bump b 60).bump b 60).plus ((((((a123.times a123).times a15).times ((((((((FastWord.const 5).times a15).times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).bump b 60).plus a177)).times (FastWord.const 20000)).bump b 15).bump b 15))
  let a200 := ((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)
  let a221 := (FastWord.const gU).times a3
  let a228 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a229 := a27.times a228
  let a233 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a229.bump b 3)
  let a254 := (((((a117.times (FastWord.const 4000000000)).bump b 3).minus (a191.bump b 1)).minus (((((((((a200.times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60)).minus ((((((((FastWord.const gH).times a3).times a177).times (FastWord.const 40000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3)).plus ((((((a69.times a221).times ((((a1.times a233).times a74).bump b 60).minus ((((a221.times (((a229.times a228).minus ((((a27.times a52).times (FastWord.const 100000000)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 400000000000)).bump b 1).bump b 15).bump b 3)
  let a256 := (FastWord.const rX).times a3
  let a277 := (FastWord.const rY).times a3
  let a278 := a77.times a277
  let a294 := ((a69.times a256).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a67.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a256).bump b 240))).plus ((a278.times ((((((a67.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a118).times a277).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a295 := a1.times a69
  let a303 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a334 := ((a17.times (((a294.times (FastWord.const 20)).bump b 3).plus (((a295.times a256).plus a278).times ((((((a124.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a127.times ((a146.bump b 240).minus a303)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a133.minus a64).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a141).bump b 15)).bump b 240).minus a303)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a335 := a1.times a17
  let a363 := a27.times ((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a34).times (FastWord.const 100000000000)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61))
  let a409 := (((((a10.times a363).plus ((((a200.times (FastWord.const 5000000000000000)).bump b 1).bump b 60).bump b 60)).bump b 15).bump b 3).minus (((((a69.times a27).times (((((a1.times a74).bump b 60).plus (((a34.times (FastWord.const 100000)).bump b 15).bump b 3)).times (FastWord.const 100000)).plus ((a335.times a256).bump b 60))).times (FastWord.const 10)).bump b 1).bump b 60)).minus ((((a77.times ((((((a74.bump b 1).minus (((a67.times (FastWord.const 100000)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a118).times (FastWord.const 50000)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 100000)).plus (((a17.times a277).bump b 1).bump b 60))).times (FastWord.const 1000000)).bump b 1).bump b 60)
  let a426 := ((((a254.bump b 240).bump b 240).plus (((((a334.bump b 60).plus (((((((((a335.times a221).times a69).times a256).times a233).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)).bump b 60).plus ((((((((a409.minus (((((((a295.times a221).times a229).times (FastWord.const 1000000)).bump b 1).bump b 15).bump b 3).bump b 60)).times a34).times (FastWord.const 40000000000)).bump b 15).bump b 3).bump b 3).bump b 240).bump b 240)
  let a429 := (FastWord.const rP).times a3
  let a457 := ((((((((a17.times ((((a6.minus a429).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a104.times ((FastWord.const rO).times a3)))).times a25).plus ((a429.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 10)).bump b 1).bump b 1).bump b 60).bump b 60).bump b 60).plus (((((((a429.times a10).times a17).times a363).times a34).bump b 15).bump b 3).bump b 240)).times (FastWord.const 4000000000000000)
  FastWord.pass b 960 ((a25.times a426).minus (((((a457.bump b 15).bump b 3).bump b 3).bump b 240).bump b 240))

def heron6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron6On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 100000
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 100000000
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 100000000
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 100000
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 100000
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 100000000000000000000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := p15.scale 10000000000000000000000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 3
  have p103 := p102.sub p62 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p105 := p104.mul p17
  have p106 := p103.lift 1
  have p107 := p105.scale 1000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p106.sub p111 (by decide +kernel)
  have p113 := p97.mul p112
  have p114 := p96.scale 100
  have p115 := p113.lift 1
  have p116 := p115.lift 2
  have p117 := p114.sub p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p119 := p77.mul p118
  have p120 := p69.scale 2
  have p121 := p120.add p119 (by decide +kernel)
  have p122 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p123 := p122.mul p3
  have p124 := p123.mul p15
  have p125 := p1.mul p124
  have p126 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p127 := p126.mul p3
  have p128 := p125.mul p127
  have p129 := p127.mul p127
  have p130 := p0.scale 10000000000
  have p131 := p130.lift 1
  have p132 := p131.lift 2
  have p133 := p132.sub p17 (by decide +kernel)
  have p134 := p27.mul p15
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p136 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p137 := p136.mul p15
  have p138 := p135.scale 80000
  have p139 := p138.lift 2
  have p140 := p139.add p137 (by decide +kernel)
  have p141 := p134.mul p140
  have p142 := p133.scale 2000000
  have p143 := p142.lift 0
  have p144 := p143.lift 2
  have p145 := p141.lift 1
  have p146 := p144.add p145 (by decide +kernel)
  have p147 := p129.mul p146
  have p148 := p128.scale 200000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p74
  have p154 := p123.mul p123
  have p155 := p154.mul p15
  have p156 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p157 := p156.mul p15
  have p158 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p159 := p158.mul p15
  have p160 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p161 := p160.mul p34
  have p162 := p159.scale 100
  have p163 := p162.lift 3
  have p164 := p161.lift 2
  have p165 := p163.add p164 (by decide +kernel)
  have p166 := p27.mul p165
  have p167 := p42.scale 1000000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p169.lift 3
  have p171 := p170.add p166 (by decide +kernel)
  have p172 := p15.mul p171
  have p173 := p61.scale 100
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p172.lift 3
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p157.scale 1000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 2
  have p181 := p180.lift 3
  have p182 := p181.lift 3
  have p183 := p182.add p177 (by decide +kernel)
  have p184 := p155.mul p183
  have p185 := p153.lift 3
  have p186 := p185.lift 3
  have p187 := p184.scale 20000
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p186.add p189 (by decide +kernel)
  have p191 := p121.mul p190
  have p192 := p117.scale 4000000000
  have p193 := p192.lift 2
  have p194 := p191.lift 0
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p197 := p196.mul p3
  have p198 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p199 := p198.mul p27
  have p200 := p197.mul p199
  have p201 := p200.mul p34
  have p202 := p201.scale 200000000000000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 2
  have p209 := p208.lift 3
  have p210 := p195.sub p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p212 := p211.mul p3
  have p213 := p212.mul p177
  have p214 := p213.scale 40000000000000000000
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 2
  have p219 := p210.sub p218 (by decide +kernel)
  have p220 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p221 := p220.mul p3
  have p222 := p69.mul p221
  have p223 := p15.lift 0
  have p224 := p27.lift 2
  have p225 := p223.add p224 (by decide +kernel)
  have p226 := p52.scale 1000
  have p227 := p226.lift 3
  have p228 := p227.add p34 (by decide +kernel)
  have p229 := p27.mul p228
  have p230 := p225.scale 100000
  have p231 := p230.lift 3
  have p232 := p229.lift 2
  have p233 := p231.sub p232 (by decide +kernel)
  have p234 := p1.mul p233
  have p235 := p234.mul p74
  have p236 := p229.mul p228
  have p237 := p27.mul p52
  have p238 := p237.scale 100000000
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p236.sub p240 (by decide +kernel)
  have p242 := p241.sub p61 (by decide +kernel)
  have p243 := p221.mul p242
  have p244 := p235.lift 3
  have p245 := p243.lift 1
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p244.sub p247 (by decide +kernel)
  have p249 := p222.mul p248
  have p250 := p249.scale 400000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p219.add p253 (by decide +kernel)
  have p255 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p256 := p255.mul p3
  have p257 := p69.mul p256
  have p258 := p67.mul p74
  have p259 := p258.lift 4
  have p260 := p11.scale 10000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p259.sub p263 (by decide +kernel)
  have p265 := p1.mul p264
  have p266 := p27.mul p17
  have p267 := p67.scale 10000000000
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.add p266 (by decide +kernel)
  have p271 := p270.mul p256
  have p272 := p265.scale 100000
  have p273 := p271.lift 4
  have p274 := p272.sub p273 (by decide +kernel)
  have p275 := p257.mul p274
  have p276 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p277 := p276.mul p3
  have p278 := p77.mul p277
  have p279 := p17.mul p118
  have p280 := p279.mul p277
  have p281 := p67.scale 20000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.lift 0
  have p285 := p283.sub p284 (by decide +kernel)
  have p286 := p285.lift 4
  have p287 := p11.scale 20000000000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.sub p290 (by decide +kernel)
  have p292 := p278.mul p291
  have p293 := p292.scale 50000
  have p294 := p275.add p293 (by decide +kernel)
  have p295 := p1.mul p69
  have p296 := p295.mul p256
  have p297 := p296.add p278 (by decide +kernel)
  have p298 := p146.lift 4
  have p299 := p11.scale 200000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p302.lift 2
  have p304 := p298.sub p303 (by decide +kernel)
  have p305 := p127.mul p304
  have p306 := p124.scale 200000000000
  have p307 := p306.lift 0
  have p308 := p307.lift 1
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.add p305 (by decide +kernel)
  have p312 := p297.mul p311
  have p313 := p294.scale 20
  have p314 := p313.lift 2
  have p315 := p314.add p312 (by decide +kernel)
  have p316 := p17.mul p315
  have p317 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p318 := p317.mul p3
  have p319 := p318.mul p11
  have p320 := p133.sub p64 (by decide +kernel)
  have p321 := p1.mul p141
  have p322 := p320.scale 2000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p321.lift 1
  have p326 := p324.add p325 (by decide +kernel)
  have p327 := p326.lift 4
  have p328 := p327.sub p303 (by decide +kernel)
  have p329 := p319.mul p328
  have p330 := p316.lift 4
  have p331 := p329.scale 1000000000000000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p1.mul p17
  have p336 := p335.mul p221
  have p337 := p336.mul p69
  have p338 := p337.mul p256
  have p339 := p338.mul p233
  have p340 := p334.lift 3
  have p341 := p339.scale 2000000
  have p342 := p341.lift 1
  have p343 := p342.lift 2
  have p344 := p343.lift 4
  have p345 := p344.lift 4
  have p346 := p340.add p345 (by decide +kernel)
  have p347 := p254.lift 4
  have p348 := p347.lift 4
  have p349 := p346.scale 2
  have p350 := p349.lift 0
  have p351 := p350.lift 3
  have p352 := p348.add p351 (by decide +kernel)
  have p353 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p354 := p353.scale 5000
  have p355 := p354.lift 3
  have p356 := p355.add p34 (by decide +kernel)
  have p357 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p358 := p357.mul p61
  have p359 := p356.scale 100000000000
  have p360 := p359.lift 0
  have p361 := p360.lift 3
  have p362 := p361.add p358 (by decide +kernel)
  have p363 := p27.mul p362
  have p364 := p10.mul p363
  have p365 := p200.scale 5000000000000000
  have p366 := p365.lift 0
  have p367 := p366.lift 3
  have p368 := p367.lift 3
  have p369 := p364.add p368 (by decide +kernel)
  have p370 := p69.mul p27
  have p371 := p1.mul p74
  have p372 := p371.lift 3
  have p373 := p34.scale 100000
  have p374 := p373.lift 1
  have p375 := p374.lift 2
  have p376 := p372.add p375 (by decide +kernel)
  have p377 := p335.mul p256
  have p378 := p376.scale 100000
  have p379 := p377.lift 3
  have p380 := p378.add p379 (by decide +kernel)
  have p381 := p370.mul p380
  have p382 := p369.lift 1
  have p383 := p382.lift 2
  have p384 := p381.scale 10
  have p385 := p384.lift 0
  have p386 := p385.lift 3
  have p387 := p383.sub p386 (by decide +kernel)
  have p388 := p74.lift 0
  have p389 := p67.scale 100000
  have p390 := p389.lift 1
  have p391 := p390.lift 2
  have p392 := p388.sub p391 (by decide +kernel)
  have p393 := p34.mul p118
  have p394 := p392.lift 3
  have p395 := p393.scale 50000
  have p396 := p395.lift 0
  have p397 := p396.lift 1
  have p398 := p397.lift 2
  have p399 := p394.add p398 (by decide +kernel)
  have p400 := p17.mul p277
  have p401 := p399.scale 100000
  have p402 := p400.lift 0
  have p403 := p402.lift 3
  have p404 := p401.add p403 (by decide +kernel)
  have p405 := p77.mul p404
  have p406 := p405.scale 1000000
  have p407 := p406.lift 0
  have p408 := p407.lift 3
  have p409 := p387.sub p408 (by decide +kernel)
  have p410 := p295.mul p221
  have p411 := p410.mul p229
  have p412 := p411.scale 1000000
  have p413 := p412.lift 0
  have p414 := p413.lift 1
  have p415 := p414.lift 2
  have p416 := p415.lift 3
  have p417 := p409.sub p416 (by decide +kernel)
  have p418 := p417.mul p34
  have p419 := p352.lift 3
  have p420 := p418.scale 40000000000
  have p421 := p420.lift 1
  have p422 := p421.lift 2
  have p423 := p422.lift 2
  have p424 := p423.lift 4
  have p425 := p424.lift 4
  have p426 := p419.add p425 (by decide +kernel)
  have p427 := p25.mul p426
  have p428 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p429 := p428.mul p3
  have p430 := p6.sub p429 (by decide +kernel)
  have p431 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p432 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p433 := p432.mul p3
  have p434 := p104.mul p433
  have p435 := p431.scale 100000
  have p436 := p435.add p434 (by decide +kernel)
  have p437 := p430.mul p436
  have p438 := p437.mul p25
  have p439 := p429.mul p21
  have p440 := p439.scale 10000000000
  have p441 := p438.add p440 (by decide +kernel)
  have p442 := p17.mul p441
  have p443 := p429.mul p10
  have p444 := p443.mul p17
  have p445 := p444.mul p363
  have p446 := p445.mul p34
  have p447 := p442.scale 10
  have p448 := p447.lift 0
  have p449 := p448.lift 0
  have p450 := p449.lift 3
  have p451 := p450.lift 3
  have p452 := p451.lift 3
  have p453 := p446.lift 1
  have p454 := p453.lift 2
  have p455 := p454.lift 4
  have p456 := p452.add p455 (by decide +kernel)
  have p457 := p456.scale 4000000000000000
  have p458 := p457.lift 1
  have p459 := p458.lift 2
  have p460 := p459.lift 2
  have p461 := p460.lift 4
  have p462 := p461.lift 4
  have p463 := p427.sub p462 (by decide +kernel)
  refine p463.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron7On (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := a0.times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a33 := FastWord.aff b 60 A3.1 A3.2
  let a38 := FastWord.const edgeB
  let a49 := FastWord.const capB
  let a53 := FastWord.const 9
  let a56 := (((a49.times (FastWord.const 100000)).bump b 60).plus a33).plus ((a53.times (FastWord.const 1000)).bump b 60)
  let a59 := (a49.times (FastWord.const 100)).plus a53
  let a73 := (((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a33).times (FastWord.const 100000000000)).bump b 1).bump b 60).plus ((FastWord.const 19).times (((((a38.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a33))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a38).times a29).times ((a56.times a56).minus (((a59.times (FastWord.const 100000000)).bump b 60).bump b 60)))))
  let a74 := a29.times a73
  let a82 := (FastWord.const gS).times a3
  let a84 := (FastWord.const rX).times a3
  let a107 := FastWord.const 1
  let a118 := ((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a29)).times (FastWord.const 5000000000000000)).bump b 1).bump b 60).bump b 60).plus (a4.times a74)).bump b 3).minus ((((((a82.times a84).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a33.bump b 3))).times (FastWord.const 1000000)).bump b 1).bump b 60)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a33.times a107).bump b 1).bump b 3))).times (FastWord.const 50000000000)).bump b 1).bump b 60)
  let a136 := (FastWord.const rP).times a3
  let a151 := ((a25.times (a118.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a82).times a84).times (a29.times (((a59.times (FastWord.const 1000)).bump b 60).plus a33))).times (FastWord.const 10)).bump b 1).bump b 3).bump b 60))).times (FastWord.const 200000)).plus ((((((a6.minus a136).times ((a107.times (FastWord.const 100000)).plus (a107.times ((FastWord.const rO).times a3)))).times a25).plus ((a136.times a21).times (FastWord.const 200000))).times a74).bump b 3)
  FastWord.pass b 960 a151

def heron7 (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  heron7On gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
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
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := hr 0
  have p30 := p28.mul p29
  have p31 := p27.mul p30
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p33 := hr 3
  have p34 := p32.scale 5000
  have p35 := p34.lift 3
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p40 := p39.mul p3
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p42 := p41.mul p33
  have p43 := p40.scale 100
  have p44 := p43.lift 3
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := p38.mul p45
  have p47 := p0.sub p38 (by decide +kernel)
  have p48 := p47.mul p29
  have p49 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p50 := p49.scale 100000
  have p51 := p50.lift 3
  have p52 := p51.add p33 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p54 := p53.scale 1000
  have p55 := p54.lift 3
  have p56 := p52.add p55 (by decide +kernel)
  have p57 := p56.mul p56
  have p58 := p49.scale 100
  have p59 := p58.add p53 (by decide +kernel)
  have p60 := p59.scale 100000000
  have p61 := p60.lift 3
  have p62 := p61.lift 3
  have p63 := p57.sub p62 (by decide +kernel)
  have p64 := p48.mul p63
  have p65 := p46.scale 100000000
  have p66 := p65.lift 0
  have p67 := p66.lift 3
  have p68 := p67.add p64 (by decide +kernel)
  have p69 := p37.mul p68
  have p70 := p36.scale 100000000000
  have p71 := p70.lift 0
  have p72 := p71.lift 3
  have p73 := p72.add p69 (by decide +kernel)
  have p74 := p29.mul p73
  have p75 := p4.mul p74
  have p76 := p31.scale 5000000000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 3
  have p79 := p78.lift 3
  have p80 := p79.add p75 (by decide +kernel)
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p82 := p81.mul p3
  have p83 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p84 := p83.mul p3
  have p85 := p82.mul p84
  have p86 := p85.mul p29
  have p87 := p6.lift 2
  have p88 := p87.add p15 (by decide +kernel)
  have p89 := p1.mul p88
  have p90 := p89.lift 3
  have p91 := p33.lift 2
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := p86.mul p92
  have p94 := p80.lift 2
  have p95 := p93.scale 1000000
  have p96 := p95.lift 0
  have p97 := p96.lift 3
  have p98 := p94.sub p97 (by decide +kernel)
  have p99 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p100 := p99.mul p3
  have p101 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p102 := p101.mul p3
  have p103 := p100.mul p102
  have p104 := p15.lift 0
  have p105 := p29.lift 2
  have p106 := p104.add p105 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p108 := p33.mul p107
  have p109 := p106.scale 2
  have p110 := p109.lift 3
  have p111 := p108.lift 0
  have p112 := p111.lift 2
  have p113 := p110.add p112 (by decide +kernel)
  have p114 := p103.mul p113
  have p115 := p114.scale 50000000000
  have p116 := p115.lift 0
  have p117 := p116.lift 3
  have p118 := p98.sub p117 (by decide +kernel)
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p120 := p119.mul p3
  have p121 := p1.mul p120
  have p122 := p121.mul p82
  have p123 := p122.mul p84
  have p124 := p59.scale 1000
  have p125 := p124.lift 3
  have p126 := p125.add p33 (by decide +kernel)
  have p127 := p29.mul p126
  have p128 := p123.mul p127
  have p129 := p128.scale 10
  have p130 := p129.lift 0
  have p131 := p130.lift 2
  have p132 := p131.lift 3
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p25.mul p133
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p136 := p135.mul p3
  have p137 := p6.sub p136 (by decide +kernel)
  have p138 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p139 := p138.mul p3
  have p140 := p107.mul p139
  have p141 := p107.scale 100000
  have p142 := p141.add p140 (by decide +kernel)
  have p143 := p137.mul p142
  have p144 := p143.mul p25
  have p145 := p136.mul p21
  have p146 := p145.scale 200000
  have p147 := p144.add p146 (by decide +kernel)
  have p148 := p147.mul p74
  have p149 := p134.scale 200000
  have p150 := p148.lift 2
  have p151 := p149.add p150 (by decide +kernel)
  refine p151.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  capB : ℕ
  roofB : ℕ

structure Fare where
  edgeB : ℕ
  gU : ℕ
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

def Fare.acceptOn (p : Fare) (c : Rule) (pick : ℕ → Move) (A0 A1 A2 A3 A4 : Bits.Pair) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 100000 ∧ m.rO ≤ 100000 ∧
    m.rX ≤ 100000 ∧ m.rY ≤ 100000) &&
    heron0On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron1On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron2On p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4 &&
    heron3On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron4On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP A0 A1 A2 A3 A4 &&
    heron5On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron6On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron7On p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4

def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  p.acceptOn c pick (B 0) (B 1) (B 2) (B 3) (B 4) i

def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def bottom (c : Rule) (δ z T : ℝ) : ℝ := z*(c.capB+δ*(7*z+2.79*T))
def price (c : Rule) (δ T : ℝ) : ℝ := δ*(c.capB+0.09+T)
def ceiling (c : Rule) (δ T : ℝ) : ℝ := price c δ T*(c.capB+0.09+T)-δ*(c.capB+0.09)
def high (c : Rule) (δ T : ℝ) : ℝ :=
  δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))
def top (c : Rule) (T : ℝ) : ℝ := c.roofB*0.00001-1.53*T
def rail (c : Rule) (r : ℕ) (δ T : ℝ) : ℝ :=
  r*top c T+(1-(r:ℝ))*δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))

def Fare.goal (p : Fare) (c : Rule) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair (cv p.gU) (price c δ T) (ceiling c δ T) δ z (z*a) (reach δ z) T
    (fee δ T (bottom c δ z T)) (fee δ T (rail c p.edgeB δ T)) (rate δ z T)
    (bottom c δ z T) (rail c p.edgeB δ T) (rail c p.edgeB δ T-bottom c δ z T) (loss δ z (bottom c δ z T)) (loss δ z (rail c p.edgeB δ T))
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (c : Rule) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, acceptOn, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,Bay.base,off,hit,overall,extraPay,charge,pow_two,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,half]

  · exact heron0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact heron1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact heron2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact heron3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact heron4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP y B h b4
  · exact heron5_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact heron6_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact heron7_ok p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b7

def empty1 (capB : ℕ) (B : Block 4) : Bool :=
  let b := 97
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a5 := a0.times (FastWord.const 100000)
  let a6 := a5.bump b 1
  let a7 := a6.plus a4
  let a8 := FastWord.const 9
  let a9 := a8.times (FastWord.const 1000)
  let a10 := a9.bump b 1
  let a11 := a7.plus a10
  let a12 := a11.times a11
  let a13 := a0.times (FastWord.const 100)
  let a14 := a13.plus a8
  let a15 := a14.times (FastWord.const 100000000)
  let a16 := a15.bump b 1
  let a17 := a16.bump b 1
  let a18 := a12.minus a17
  let a19 := a3.times a18
  let a20 := a2.times (FastWord.const 10000000000)
  let a21 := a20.bump b 6
  let a22 := a21.bump b 1
  let a23 := a22.bump b 1
  let a24 := a19.bump b 3
  let a25 := a23.minus a24
  let a26 := FastWord.const 1
  let a27 := a26.times (FastWord.const 10000000)
  let a28 := a27.bump b 6
  let a29 := a28.bump b 3
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a25.minus a31
  FastWord.pass b 12 a32

lemma empty1_ok (capB : ℕ) : Proves 4 100000 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 97
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := hr 3
  have p5 := p0.scale 100000
  have p6 := p5.lift 3
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p9 := p8.scale 1000
  have p10 := p9.lift 3
  have p11 := p7.add p10 (by decide +kernel)
  have p12 := p11.mul p11
  have p13 := p0.scale 100
  have p14 := p13.add p8 (by decide +kernel)
  have p15 := p14.scale 100000000
  have p16 := p15.lift 3
  have p17 := p16.lift 3
  have p18 := p12.sub p17 (by decide +kernel)
  have p19 := p3.mul p18
  have p20 := p2.scale 10000000000
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 3
  have p24 := p19.lift 2
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000000 0.00000001 (by norm_num)
  have p27 := p26.scale 10000000
  have p28 := p27.lift 0
  have p29 := p28.lift 2
  have p30 := p29.lift 3
  have p31 := p30.lift 3
  have p32 := p25.sub p31 (by decide +kernel)
  refine p32.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def empty2 (capB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 52
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const roofB
  let a4 := FastWord.const 1
  let a5 := a3.times a4
  let a6 := FastWord.const 153
  let a7 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times a7
  let a9 := a5.times (FastWord.const 100)
  let a10 := a9.bump b 1
  let a11 := a10.minus a8
  let a12 := a2.times (FastWord.const 100)
  let a13 := a12.bump b 1
  let a14 := a11.bump b 2
  let a15 := a13.minus a14
  let a16 := FastWord.const 1
  let a17 := a15.times (FastWord.const 10)
  let a18 := a16.bump b 2
  let a19 := a18.bump b 1
  let a20 := a17.minus a19
  FastWord.pass b 4 a20

lemma empty2_ok (capB roofB : ℕ) : Proves 4 100000 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p7 := hr 3
  have p8 := p6.mul p7
  have p9 := p5.scale 100
  have p10 := p9.lift 3
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := p2.scale 100
  have p13 := p12.lift 3
  have p14 := p11.lift 2
  have p15 := p13.sub p14 (by decide +kernel)
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000000 0.00000001 (by norm_num)
  have p17 := p15.scale 10
  have p18 := p16.lift 2
  have p19 := p18.lift 3
  have p20 := p17.sub p19 (by decide +kernel)
  refine p20.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5



def Ready (c : Rule) (δ a z T : ℝ) :=
  low c z ≤ high c δ T → low c z ≤ top c T →
    ∃ r : ℕ, r ≤ 1 ∧ ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      Joint t₀ (price c δ T) (ceiling c δ T) δ a z T
        (bottom c δ z T) (rail c r δ T) (rail c r δ T-bottom c δ z T)

def Page.run (p : Page) (c : Rule) (B : Block 4) :=
  decide (p.fare.edgeB ≤ 1) && p.tree.slice (p.fare.acceptOn c p.pick (B 0) (B 1) (B 2) (B 3)) 0 100000

lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨r.edgeB,t.1,cv r.gU,cv_n _,cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  obtain ⟨I,i,hI,good⟩ := p.tree.point ((100000:ℝ)*f)
    (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) t.2
  have d : Inside 100000 ![B 0,B 1,B 2,B 3,I] ![y 0,y 1,y 2,y 3,f] := by
    intro j
    fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    exact hI
  exact r.sound c p.pick _ _ i d good

inductive Entry
| page (a : Page)
| void

def Entry.run (p : Entry) (c : Rule) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run c B
  | .void => empty1 c.capB B || empty2 c.capB c.roofB B

lemma Entry.good (p : Entry) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good c y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok c.capB y B h w
      change 0 ≤ low c (y 2)-high c (y 0) (y 3)-0.00000001 at a
      linarith only [l,a]
    · have a := empty2_ok c.capB c.roofB y B h w
      change 0 ≤ low c (y 2)-top c (y 3)-0.00000001 at a
      linarith only [u,a]

def run (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run c B) B

def Covers (c : Rule) (B : Block 4) :=
  ∀ y, Inside 100000 B y → Ready c (y 0) (y 1) (y 2) (y 3)

lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun x => Ready c (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good c x b h) t h z

lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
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






def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      (5*z+H₀) H₀ (loss d z Q) s b n M Y w v

lemma sufficient {c : Rule} {d a z T Q H m : ℝ} (rd : Ready c d a z T)
    (lo : H+bottom c d z T ≤ Q) (lt : low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T)
    (nd : 0 ≤ d) (nt : 0 ≤ T) (nm : 1 ≤ m) (um : m ≤ c.capB+0.09) :
    Sufficient d a z T Q H m := by
  obtain ⟨r,ur,u,nu,v⟩ := rd (lt.trans hi) (lt.trans roof)
  have l : bottom c d z T ≤ Q := by linarith only [lo,nh]
  have j : Q ≤ rail c r d T := by
    interval_cases r
    · simpa only [rail,high,Nat.cast_zero,zero_mul,zero_add,sub_zero,one_mul,pow_two] using hi
    simpa only [rail,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero] using roof
  obtain ⟨t,n,w,e⟩ := interpolate l j
  refine ⟨_,?_,u,price c d T,ceiling c d T,nu,?_,?_,v.table n w e⟩
  · unfold lerp at e
    linarith only [e,lo]
  · exact mul_le_mul_of_nonneg_left (add_le_add um le_rfl) nd
  unfold ceiling price
  have h := mul_nonneg (sub_nonneg.mpr um) (show 0 ≤ (c.capB:ℝ)+0.09+m+2*T-1 by
    linarith only [nm,nt,um])
  linarith only [mul_nonneg nd h]


end Swell.Heron

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Glacier
open Coast
open Bay.Slate (Span)
open March (den askN)
open Fold (ask)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.19
  nt : 0 ≤ T
  ut : T ≤ 0.67
  small : Q+1.53*T ≤ 1.012
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q

namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.69 ≤ quad δ := by unfold quad; linarith only [s.ld]
lemma uw : quad δ ≤ 0.77 := by unfold quad; linarith only [s.ud]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.59 ≤ tilt δ := by unfold tilt; linarith only [s.ud]
lemma ut : tilt δ ≤ 1.61 := by unfold tilt; linarith only [s.ld]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice

namespace Basin
variable (r : Basin δ z T Q)
include r
lemma pd : 0 < δ := r.span.pd
lemma nd : 0 ≤ δ := r.pd.le
lemma q0 : 0 ≤ Q := by linarith only [r.mass,r.nz]
lemma q1 : Q ≤ 1.012 := by linarith only [r.small,r.nt,r.span.ud]
lemma sp : 0 ≤ spare δ z T := by
  unfold spare
  linarith only [r.big,mul_le_mul_of_nonneg_left r.small r.nd]
lemma box : Inside 100000 ![(2941,4167),(0,19000),(0,67000)] ![δ,z,T] := by
  intro i
  fin_cases i <;> norm_num <;> constructor <;>
    linarith only [r.span.ld,r.span.ud,r.uz,r.nz,r.ut,r.nt]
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
    ((δ*(1.06+quad δ*(0-((z+ρ*z*z)+q-C*q*q))+tilt δ*(T+q-E))*
      ((z+ρ*z*z)+q-C*q*q)+δ*(E-q)*(pitch δ+(T+(T+q-E)))+(q-z))+
      (2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q))*u)*D^4 := by
  unfold angle
  rw [e]
  dsimp only
  ring


open SpanPrice

lemma growing (s : Span δ) (zq : q ≤ z) (nz : 0 ≤ z) (uz : z ≤ 0.19) (lq : -0.101 ≤ q)
    (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) (ge : -q ≤ E) :
    0 ≤ 2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q) := by
  have k := mul_le_mul_of_nonneg_right uc (sq_nonneg q)
  have n := mul_nonneg nr (sq_nonneg z)
  have i := mul_nonneg (pt s).le ne
  rcases le_total q 0 with h|h
  · have a : 1.36*q ≤ (z+ρ*z*z)+q-C*q*q := by
      linarith only [nz,k,n,h,mul_nonneg (sub_nonneg.mpr lq) (neg_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left ge (pt s).le,mul_le_mul_of_nonneg_left a (pw s).le,
      mul_le_mul_of_nonpos_right (uw s) h,mul_le_mul_of_nonpos_right (lt s) h,h]
  have a : 1.33*q ≤ (z+ρ*z*z)+q-C*q*q := by
    linarith only [k,n,mul_le_mul_of_nonneg_right (zq.trans uz) h,h,zq]
  linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
    mul_le_mul_of_nonneg_right (lw s) h,mul_le_mul_of_nonneg_right (ut s) h,h]

lemma Basin.convert {D F G : ℝ} (r : Basin δ z T Q)
    (v : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ angle δ z T D F G E ρ C (base δ z T p))
    (pd : 0 < D) (e : z*(D-F)-δ*G*E = q*D)
    (zq : q ≤ z) (lq : -0.101 ≤ q) (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) (ge : -q ≤ E) :
    Out δ z T Q ρ C q E := by
  obtain ⟨p,np,up,b⟩ := v
  rw [scale e] at b
  have l := nonneg_of_mul_nonneg_left b (pow_pos pd 4)
  have j := mul_le_mul_of_nonneg_left (r.value np up)
    (growing r.span zq r.nz.le r.uz lq nr uc ne ge)
  unfold Out phi left
  linarith only [l,j]


structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.19
  nt : 0 ≤ T
  ut : T ≤ 0.67
  room : ask δ z T*T+1.72*z*z < 2.09*δ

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
  rw [show (0.41-0.475*T-0.32*z)*δ*askN z T = (0.41-0.475*T-0.32*z)*(den δ z*ask δ z T) by rw [r.ask_eq]; ring]
  ring
lemma askpos : 0 ≤ ask δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  exact div_nonneg (by positivity) r.dn.le
lemma asklo : 0.88 ≤ den δ z := by
  unfold den
  have a : 0.958 ≤ 1-δ := by linarith only [r.s.ud]
  have b : 0.924 ≤ 1-0.4*z := by linarith only [r.uz]
  linarith only [mul_le_mul a b (by norm_num) (by linarith only [a] : 0 ≤ 1-δ)]
lemma asks : ask δ z T ≤ 0.17 := by
  apply le_of_mul_le_mul_left _ r.dn
  rw [r.ask_eq]
  have n : askN z T ≤ 2.67*1.19 :=
    mul_le_mul (by linarith only [r.ut]) (by linarith only [r.uz]) (by linarith only [r.pz]) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left n r.s.pd.le,r.s.ud,r.asklo]
lemma sf0 : 0 ≤ spend δ z T := by
  have a : 0 ≤ 1.15-1.1*14*δ := by linarith only [r.s.ud]
  have g : 0 ≤ 0.41-0.475*T-0.32*z := by linarith only [r.uz,r.ut]
  unfold spend
  have d := r.s.pd
  have p := r.pz
  have h := r.nt
  linarith only [mul_nonneg (mul_nonneg d.le p.le) a, mul_nonneg (mul_nonneg g r.askpos) h,
    mul_nonneg d.le (sq_nonneg T),sq_nonneg (δ*z),sq_nonneg z]

lemma sf1 : spend δ z T ≤ 1.3*δ := by
  unfold spend
  have a : 0 ≤ 14*z-49*z*z := by linarith only [r.pz,mul_le_mul_of_nonneg_right r.uz r.pz.le]
  linarith only [r.room,mul_le_mul_of_nonneg_right r.uz r.s.pd.le,sq_nonneg z,r.s.pd,
    mul_nonneg (sq_nonneg δ) a,mul_le_mul_of_nonneg_left (mul_self_le_mul_self r.nt r.ut) r.s.pd.le,
    mul_nonneg (show 0 ≤ 0.475*T+0.32*z by linarith only [r.nt,r.pz]) (mul_nonneg r.askpos r.nt)]

lemma enough : z*spend δ z T+ask δ z T*T ≤ 2.4*δ := by
  linarith only [r.room,sq_nonneg z,mul_le_mul r.uz r.sf1 r.sf0 (by norm_num),r.s.pd]
lemma cheap (ne : 0 ≤ E) (et : E ≤ T) :
    -0.101 ≤ z*(1-spend δ z T)-ask δ z T*E ∧ z*(1-spend δ z T)-ask δ z T*E ≤ z ∧
    -(z*(1-spend δ z T)-ask δ z T*E) ≤ E := by
  have e := mul_le_mul_of_nonneg_left et r.askpos
  have a : spend δ z T ≤ 1 := by linarith only [r.sf1,r.s.ud]
  constructor
  · linarith only [e,r.room,r.s.ud,sq_nonneg z,mul_nonneg r.pz.le (sub_nonneg.mpr a)]
  exact ⟨by linarith only [mul_nonneg r.pz.le r.sf0,mul_nonneg r.askpos ne],by
    linarith only [mul_nonneg r.pz.le (sub_nonneg.mpr a),mul_le_mul_of_nonneg_right r.asks ne,ne]⟩
lemma charge (E : ℝ) :
    z*(den δ z-spentN δ z T)-δ*askN z T*E =
      (z*(1-spend δ z T)-ask δ z T*E)*den δ z := by
  rw [r.spent,← r.ask_eq]
  ring
end Band

def timing (δ z T γ ρ C L : ℝ) :=
  0 ≤ γ ∧ γ ≤ 0.17 ∧ 0 ≤ L ∧ z*L+γ*T ≤ 2.4*δ ∧
    0.84 ≤ ρ ∧ ρ ≤ 1 ∧ 2.9 ≤ C ∧ C ≤ 3.5

def Ends (δ z T Q γ ρ C L : ℝ) :=
  timing δ z T γ ρ C L ∧
  Out δ z T Q ρ C (z*(1-L)-γ*0) 0 ∧ Out δ z T Q ρ C (z*(1-L)-γ*T) T

lemma Basin.low (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (ask δ z T) 0.84 2.9 (spend δ z T) := by
  have i := b.cheap le_rfl b.nt
  have j := b.cheap b.nt le_rfl
  exact ⟨⟨b.askpos,b.asks,b.sf0,b.enough,le_rfl,by norm_num,le_rfl,by norm_num⟩,
    r.convert (result0 r.box r.sp) b.dn (b.charge 0) i.2.1 i.1 (by norm_num) (by norm_num) le_rfl i.2.2,
    r.convert (result1 r.box r.sp) b.dn (b.charge T) j.2.1 j.1 (by norm_num) (by norm_num) b.nt j.2.2⟩


def HalfOut (δ z T q E : ℝ) :=
  z-q ≤ δ*(phi δ (2*z) T-psi δ (T+q-E))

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

lemma Band.two (b : Band δ z T) (h : z ≤ 2.66*δ) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*0) 0 ∧
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*T) T := by
  have l := div_nonneg b.pz.le b.s.pd.le
  have r := (div_le_iff₀ b.s.pd).mpr h
  have g : Inside 100000 ![(2941,4167),(0,266000),(0,67000)] ![δ,z/δ,T] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [b.s.ld,b.s.ud,l,r,b.nt,b.ut]
  have c := result6 g
  have d := result7 g
  rw [mul_div_cancel₀ _ b.s.pd.ne'] at c d
  exact ⟨b.expand c,b.expand d⟩


lemma top_out (g : 0 ≤ mount δ z T Q E) :
    Out δ z T Q 1 3.5 (z*(1-0.31*δ*Q)-Bay.Haven.fee δ T Q*E) E := by
  unfold Out left Bay.Haven.fee
  rw [show z*(1-0.31*δ*Q)-δ*(2.05+T+1.9*Q)*E =
    z-δ*(2.05+T+1.9*Q)*E-0.31*δ*z*Q by ring,one_mul]
  exact sub_nonneg.mp g

def price (δ z T Q : ℝ) :=
  if z ≤ 0.04 then ask δ z T else Bay.Haven.fee δ T Q
def fee (δ z Q : ℝ) := if z ≤ 0.04 then 0 else 0.31*δ*Q

lemma Basin.high (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (price δ z T Q) 1 3.5 (fee δ z Q) := by
  unfold price fee
  by_cases small : z ≤ 0.04
  · rw [ite_eq_left small,ite_eq_left small]
    have a : Out δ z T Q 1 3.5 z 0 := r.convert (result2 r.box r.sp) b.dn
      (by ring) le_rfl (by linarith only [r.nz]) zero_le_one le_rfl le_rfl (by linarith only [r.nz])
    refine ⟨⟨b.askpos,b.asks,le_rfl,by linarith only [b.enough,mul_nonneg b.pz.le b.sf0],
      by norm_num,le_rfl,by norm_num,le_rfl⟩,by simpa using a,?_⟩
    have bx : Inside 100000 ![(2941,4167),(0,4000),(0,67000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.ld,r.span.ud,r.nz,small,r.nt,r.ut]
    refine r.convert (result3 bx r.sp) b.dn ?_ ?_ ?_ zero_le_one le_rfl r.nt ?_
    · rw [← b.ask_eq]
      ring
    · linarith only [mul_nonneg b.askpos r.nt]
    · linarith only [r.nz,b.room,r.span.ud,sq_nonneg z]
    linarith only [r.nz,mul_le_mul_of_nonneg_right b.asks r.nt,r.nt]
  rw [ite_eq_right small,ite_eq_right small]
  have u : T ≤ 0.59 := by linarith only [small,r.mass,r.small]
  have v : Q ≤ 1.012 := by linarith only [r.nt,r.small]
  have ix : Inside 100000 ![(2941,4167),(4000,19000),(0,59000),(12000,101200)] ![δ,z,T,Q] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [r.span.ld,r.span.ud,r.nz,small,r.uz,r.nt,u,r.mass,v]
  refine ⟨?_,top_out (result4 ix r.mass r.big r.small),top_out (result5 ix r.mass r.big r.small)⟩
  have n : 0 ≤ 2.05+T+1.9*Q := by linarith only [r.nt,r.q0]
  have x : 2.05+T+1.9*Q ≤ 3.98 := by linarith only [r.nt,r.small]
  have c : 0.31*z*Q+(2.05+T+1.9*Q)*T ≤ 2.4 := by
    linarith only [mul_le_mul r.uz v r.q0 (by norm_num : (0:ℝ) ≤ 0.19),
      mul_le_mul_of_nonneg_right r.small r.nt,sq_nonneg (T-0.8),u]
  exact ⟨mul_nonneg r.nd n,
    (mul_le_mul r.span.ud x n (by norm_num)).trans (by norm_num),
    mul_nonneg (mul_nonneg (by norm_num) r.nd) r.q0,by
      unfold Bay.Haven.fee
      linarith only [mul_le_mul_of_nonneg_left c r.nd],
    by norm_num,le_rfl,by norm_num,le_rfl⟩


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
      (Y-X)*(1.06+quad δ*(X+Y)+tilt δ*V)+(V-U)*(pitch δ+tilt δ*X+U+V) := by
  unfold phi
  ring

lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.101 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]

lemma safe_left (r : Basin δ z T Q) (n : -0.101 ≤ q) (u : q ≤ z)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1) (nc : 0 ≤ C) (uc : C ≤ 3.5) :
    0 ≤ left Q z ρ C q ∧ left Q z ρ C q ≤ 1.25 := by
  have q2 : q*q ≤ 0.037 := by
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
    (n1 : -0.101 ≤ q₁) (z0 : q₀ ≤ z) (ord : q₁ ≤ q₀) (step : q₀-q₁ ≤ 0.17*T)
    (p0 : Out δ z T Q ρ C q₀ 0) (p1 : Out δ z T Q ρ C q₁ T)
    (ni : 0 ≤ i) (ui : i ≤ 1) (et : i*T=E) :
    Out δ z T Q ρ C (mix i q₀ q₁) E := by
  let q := mix i q₀ q₁
  let U := T+q₀-0
  let V := T+q₁-T
  let X := left Q z ρ C q₀
  let Y := left Q z ρ C q₁
  have yx : Y-X ≤ 1.71*(q₀-q₁) := by
    have b : -0.71 ≤ C*(q₁+q₀) := by
      linarith only [uh,mul_le_mul_of_nonneg_left (by linarith only [n1,ord] : -0.202 ≤ q₁+q₀) nh]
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
  have ru : -0.101 ≤ mix i U V := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ U by
      unfold V U; linarith only [ord,r.nt]) (sub_nonneg.mpr ui),
      show -0.101 ≤ V by unfold V; linarith only [n1]]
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
    (by linarith only [cap,r.span.ud,r.nz] : -0.101 ≤ z*(1-L)-γ*T)
    (by linarith only [mul_nonneg r.nz.le nl] : z*(1-L)-γ*0 ≤ z)
    (by linarith only [mul_nonneg ng r.nt]) (by linarith only [mul_le_mul_of_nonneg_right ug r.nt])
    p0 p1 ni ui f
  rw [show mix i (z*(1-L)-γ*0) (z*(1-L)-γ*T) = z*(1-L)-γ*E by
    unfold mix; rw [← f]; ring] at c
  exact c


lemma later (r : Basin δ z T Q) (h : timing δ z T γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (l : -0.101 ≤ q) (u : q ≤ j) (m : j ≤ z) (cash : Out δ z T Q ρ C q E) :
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
        (by linarith only [m,u,r.uz] : j+q ≤ 0.38) n,uc]
    unfold X Y left
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr u)]
  have x1 : 0 ≤ X ∧ X ≤ 1.25 := safe_left r l (u.trans m) v ur n uc
  have y1 : 0 ≤ Y ∧ Y ≤ 1.25 := safe_left r (l.trans u) m v ur n uc
  have u1 : U ≤ 0.86 := by unfold U; linarith only [u,m,r.uz,r.ut,ne]
  have v1 : -0.101 ≤ V ∧ V ≤ 0.86 := by unfold V; constructor <;>
    linarith only [l,u,m,r.uz,r.ut,ne,et]
  have k0 : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le (add_nonneg x1.1 y1.1),
      mul_le_mul_of_nonneg_left v1.1 (pt r.span).le,ut r.span]
  have k1 : 1.06+quad δ*(X+Y)+tilt δ*V ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1.2 y1.2) (pw r.span).le,
      mul_le_mul_of_nonneg_left v1.2 (pt r.span).le,ut r.span,uw r.span]
  have k2 : pitch δ+tilt δ*X+U+V ≤ 6 := by
    unfold pitch
    linarith only [r.span.ud,mul_le_mul_of_nonneg_left x1.2 (pt r.span).le,ut r.span,u1,v1.2]
  have k3 : phi δ Y V-phi δ X U ≤ 11*(j-q) := by
    rw [phi_diff,show V-U=j-q by unfold U V; ring]
    linarith only [mul_le_mul_of_nonneg_right a k0,
      mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left k2 (sub_nonneg.mpr u)]
  have k4 := mul_le_mul_of_nonneg_left k3 r.nd
  change z-q ≤ δ*(phi δ Q T-phi δ X U) at cash
  change z-j ≤ δ*(phi δ Q T-phi δ Y V)
  linarith only [k4,cash,mul_le_mul_of_nonneg_right r.span.ud (sub_nonneg.mpr u),
    mul_nonneg r.nd (sub_nonneg.mpr u)]

lemma pay (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (m : j ≤ z) (cash : z ≤ j+γ*E+z*L) :
    Out δ z T Q ρ C j E := by
  have l : -0.101 ≤ z*(1-L)-γ*E := by
    linarith only [u.1.2.2.2.1,r.span.ud,r.nz,mul_le_mul_of_nonneg_left et u.1.1]
  exact later r u.1 ne et l (by linarith only [cash]) m (interval r u ne et)


lemma mix_psi (ni : 0 ≤ i) (ui : i ≤ 1) :
    psi δ (mix i U V) ≤ mix i (psi δ U) (psi δ V) := by
  unfold psi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (sq_nonneg (U-V))]

lemma half_pay (b : Band δ z T) (h : z ≤ 2.66*δ) (ne : 0 ≤ E) (et : E ≤ T)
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
  have l : psi δ (T+q-E)-psi δ (T+j-E) ≤ 4*(q-j) := by
    unfold psi
    linarith only [mul_le_mul_of_nonneg_right
      (show pitch δ+(T+q-E)+(T+j-E) ≤ 4 by unfold pitch; linarith only [b.s.ud,b.ut,b.uz,u,uq,ne]) (sub_nonneg.mpr u)]
  unfold HalfOut at *
  linarith only [w,mul_le_mul_of_nonneg_left l b.s.pd.le,
    mul_le_mul_of_nonneg_right b.s.ud (sub_nonneg.mpr u),mul_nonneg b.s.pd.le (sub_nonneg.mpr u)]

lemma half_move (b : Band δ z T) (h : z ≤ 2.66*δ) (f : 2*z ≤ Q)
    (ne : 0 ≤ E) (et : E ≤ T) (uq : q ≤ z)
    (_d1 : d=0 ∨ d=1)
    (cash : z ≤ q+ask δ z T*E+z*spend δ z T) :
    z-q ≤ δ*(phi δ Q T-psi δ (T+q-E)) := by
  have v := phi_rise b.s (by linarith only [b.pz] : 0 ≤ 2*z) f (by linarith only [b.nt] : -0.101 ≤ T)
  have c := cash
  exact (half_pay b h ne et uq c).trans (mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) b.s.pd.le)



lemma Band.fee_top (b : Band δ z T) : factor δ z T ≤ 0.178 := by
  unfold factor
  linarith only [b.s.ud,mul_self_le_mul_self b.pz.le b.uz,mul_nonneg b.nt (sq_nonneg z)]

lemma Band.fee_pos (b : Band δ z T) : 0 ≤ factor δ z T := by
  unfold factor
  linarith only [b.s.pd,mul_nonneg (show 0 ≤ 2.5-1.8*T by linarith only [b.ut]) (sq_nonneg z)]

lemma Basin.residual (r : Basin δ z T Q) (b : Band δ z T)
    (x1 : 4*z-2*z*z-2*j ≤ X) (x2 : 2*floor δ z T-δ*(2*z+2*z*z+2*j) ≤ δ*X)
    (ju : j ≤ U) (nj : 0 ≤ j) :
    factor δ z T ≤ δ*(2-factor δ z T)*(1.06+quad δ*X+tilt δ*U) +
      δ*factor δ z T*(2-1.9*z) := by
  obtain ⟨p,np,up,hp⟩ := result8 r.box r.sp
  have a : 2*base δ z T p-δ*(2*z+2*z*z) ≤ δ*(X+2*j) := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_left x2 (sub_nonneg.mpr up),
      mul_le_mul_of_nonneg_left x1 (mul_nonneg np r.nd)]
  have c : quad δ*(2*base δ z T p-δ*(2*z+2*z*z)) ≤ δ*(quad δ*X+tilt δ*U) := by
    linarith only [mul_le_mul_of_nonneg_left a (pw r.span).le,
      mul_le_mul_of_nonneg_left (uw r.span) (mul_nonneg r.nd nj),
      mul_le_mul_of_nonneg_left (lt r.span) (mul_nonneg r.nd nj),
      mul_le_mul_of_nonneg_left ju (mul_nonneg r.nd (pt r.span).le),
      mul_nonneg r.nd nj]
  unfold rebate at hp
  linarith only [hp,mul_le_mul_of_nonneg_left c (show 0 ≤ 2-factor δ z T by linarith only [b.fee_top])]

lemma phi_below (s : Span δ) (nx : -0.19 ≤ X) (xy : X ≤ Y) (u : 0 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have h : 0 ≤ 1.06+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add nx (nx.trans xy)) (pw s).le,
      uw s,mul_nonneg (pt s).le u]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) h]


lemma guard (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (jq : q ≤ j) (uj : j ≤ z) (sc : j-q ≤ factor δ z T*h)
    (et : E ≤ T) (u : timing δ z T γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q) :
    j-q ≤ δ*(phi δ (left Q z ρ C j) (T+j-E)-phi δ X (T+q-E)) := by
  let Y := left Q z ρ C q-2*h
  let Z := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  let n := factor δ z T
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
  have c : 2*floor δ z T-δ*(2*z+2*z*z+2*j) ≤ δ*(Y+Z) := by
    unfold Y Z left
    have f := mul_le_mul_of_nonneg_left
      (show 2*(Q-h)-(2*z+2*z*z+2*j) ≤
        Q-((z+ρ*z*z)+q-C*q*q)-2*h+(Q-((z+ρ*z*z)+j-C*j*j)) by
        linarith only [jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
          mul_le_mul_of_nonneg_right m (sq_nonneg z)]) r.nd
    linarith only [f,sh]
  have ny : 0 ≤ Y+Z := by linarith only [a,uj,r.nz,mul_le_mul_of_nonneg_right r.uz r.nz.le]
  have ju : j ≤ V := by unfold V; linarith only [et]
  have nu : 0 ≤ U := by unfold U; linarith only [et,nq]
  have nv := nj.trans ju
  have sub : V-U=j-q := by unfold V U; ring
  have l := r.residual b a c ju nj
  have ab : 0 ≤ 1.06+quad δ*(Y+Z)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le ny,mul_nonneg (pt r.span).le nv]
  have ac : 2-1.9*z ≤ pitch δ+tilt δ*Y+U+V := by
    unfold pitch
    linarith only [nu,nv,r.nd,r.nz,mul_le_mul_of_nonneg_left ly (pt r.span).le,
      mul_le_mul_of_nonneg_right (SpanPrice.ut r.span) r.nz.le]
  have p : (2-n)*h*(1.06+quad δ*(Y+Z)+tilt δ*V)+(j-q)*(2-1.9*z)
      ≤ phi δ Z V-phi δ X U := by
    linarith only [phi_diff δ Y Z U V,phi_below r.span (by linarith only [lx,r.uz,nq]) yx nu,
      mul_le_mul_of_nonneg_right (show (2-n)*h ≤ Z-Y by linarith only [lt]) ab,
      mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr jq),
      congrArg (fun x => x*(pitch δ+tilt δ*Y+U+V)) sub]
  have low : 0 ≤ 1-δ*(2-1.9*z) := by
    linarith only [r.span.ud,mul_nonneg r.nd r.nz.le]
  change j-q ≤ δ*(phi δ Z V-phi δ X U)
  unfold n at p
  linarith only [mul_le_mul_of_nonneg_right l nh,mul_le_mul_of_nonneg_right sc low,
    mul_le_mul_of_nonneg_left p r.nd]


lemma refund (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (u : Ends δ z T Q γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q)
    (price : z ≤ q+γ*E+factor δ z T*h+z*L) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  let j := min z (q+factor δ z T*h)
  have jq : q ≤ j := le_min uq (le_add_of_nonneg_right (mul_nonneg b.fee_pos nh))
  have uj : j ≤ z := min_le_left ..
  have sc : j-q ≤ factor δ z T*h := sub_le_iff_le_add'.mpr (min_le_right ..)
  have p : z ≤ j+γ*E+z*L := by
    unfold j
    rcases le_total z (q+factor δ z T*h) with i|i
    · rw [min_eq_left i]
      linarith only [mul_nonneg u.1.1 ne,mul_nonneg r.nz.le u.1.2.2.1]
    rw [min_eq_right i]
    linarith only [price]
  have a := guard r b nh ph sh nq jq uj sc et u.1 lx ux
  have c := pay r u ne et uj p
  unfold Out at c
  linarith only [a,c]


open Bay.Slate (limit ceiling ceilingCost levy)

theorem move {a : ℕ} (r : Basin δ z T Q) (b : Band δ z T) (na : a ≠ 2)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (d1 : d=0 ∨ d=1)
    (lx : -z+q ≤ X) (ux : X+speed d z q+2*h ≤ Q+q-z)
    (cash : z ≤ q+limit a δ z T Q d*E+Bay.Slate.factor a δ z T*h+
      (if d = 1 then z*spend δ z T else ceilingCost a δ z T Q)) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  have le : ceilingCost a δ z T Q = z*fee δ z Q := by
    unfold ceilingCost levy fee Bay.Slate.loss
    simp only [na,false_or,ite_false]
    split <;> ring
  have ce : ceiling a δ z T Q = price δ z T Q := by simp [ceiling,price,na]
  rw [le,
    show Bay.Slate.factor a δ z T = factor δ z T from ite_eq_right na] at cash
  unfold speed at ux
  rcases d1 with rfl|rfl
  · refine refund r b nh ph sh nq uq ne et (r.high b) lx ?_ (by simpa [limit,ce] using cash)
    unfold left
    linarith only [ux]
  refine refund r b nh ph sh nq uq ne et (r.low b) lx ?_ (by simpa [limit] using cash)
  unfold left
  linarith only [ux]
end Glacier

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

namespace Gale.Soar
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
lemma lift {d a z T Q H m : ℝ}
    (h : ∃ H₀, H ≤ H₀ ∧ ∃ s b n M Y w v, Bay.Table d z (z*a) (reach d z) T
      (fee d T Q) (rate d z T) Q H₀ (loss d z Q) s b n M Y w v) :
    Sufficient d a z T Q H m := by
  obtain ⟨H₀,l,s,b,n,M,Y,w,v,x⟩ := h
  refine ⟨_,l,0,_,_,le_rfl,le_rfl,le_rfl,s,b,n,M,Y,w,v,x.ns,x.nb,x.nm,x.nM,x.nY,x.nw,x.nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,u⟩ := x.get f nf uf
  refine ⟨j,p,o,t,x,y,i,u.nj,u.np,u.pt,u.nt,u.ut,u.no,u.uo,u.nx,u.ux,u.ny,u.uy,u.ni,
    ?_,?_,?_,?_,?_⟩
  · simpa only [primary,quote,test,mark,Bay.primary,Bay.quote,Bay.test,Bay.mark,
      zero_mul,mul_zero,add_zero,sub_zero] using u.first
  · simpa only [primary,quote,test,mark,Bay.primary,Bay.quote,Bay.test,Bay.mark,
      zero_mul,mul_zero,add_zero,sub_zero] using u.last
  · simpa only [secondary,slope,Bay.secondary,Bay.slope,zero_mul,mul_zero,sub_zero] using u.two
  · simpa only [third,Bay.third,zero_mul,mul_zero,add_zero] using u.three
  · simpa only [fourth,Bay.fourth,zero_mul,mul_zero,add_zero] using u.four
end Gale.Soar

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

namespace Bay.Slate
open Strong Sample Infer Boost Coast Soft Track Arcs
open Fold (ask)

variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}


def Route2 (b : ℕ) (δ z T Q H m : ℝ) :=
  ∀ a, 1.38 ≤ a → a ≤ 4.001 → 0.04 < z → Gale.Soar.Sufficient δ a z T Q H m ∨ b = 5 ∧ Swell.Heron.Sufficient δ a z T Q H m

lemma ask_new (s : Board δ H m T z Q b) (h : b ≠ 2 → Route2 b δ z T Q H m)
    (last : b = 2 → Last δ z T) (base : Iris.Bound G X w l δ)
    (sys : System G X w l δ b) (total : (∑ i ∈ X,w i) = m)
    (len : lengthCost X w l = T) (eh : (∑ i ∈ X,w i * surplus G X w z i) = H)
    (r : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T E P J H D)
    (var : variance Y w t ≤ δ) (eq : γ = fare b δ z T Q (k/z)) (fn : ν = factor b δ z T) :
    (k ≤ 1.35*z ∧ z ≤ D.total+ask δ z T*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+z*spend δ z T) ∨
    z ≤ D.total+ceiling b δ z T Q*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+ceilingCost b δ z T Q := by
  obtain ⟨eg,_,at0,at1⟩ := s.prices (k/z)
  rw [← eq] at eg at0 at1
  have pk := r.powerful (s.strong.trans
    (mul_le_mul_of_nonneg_left eg (sub_nonneg.mpr s.sd.le))) s.sd
  have nk := mul_nonneg r.nν r.nJ
  have ek := div_mul_cancel₀ k s.pz.ne'
  have deal : 1-δ+variance Y w t ≤ 1 := by linarith only [var]
  have bud : ask δ z T*E+0.24999*k < z := by
    linarith only [r.budget,r.nP,nk,mul_le_mul_of_nonneg_right eg r.nE]
  rcases le_total (k/z) 1.1 with lo|hi
  · rw [at0 (.inl (by linarith))] at r
    have w₀ := r.survey.pos.mono r.survey.sub
    have u := base.lower r.survey.sub r.survey.cl (part_sub ..)
      (main_pos w₀ t).nn (fun j hj => main_le r.survey.cut w₀.nn (part_sub _ _ hj))
    rw [r.survey.mass,r.len] at u
    have extra : δ+(1-k/z)*z ≤ E := by linarith only [r.edge,u,ek]
    have f : Rose.Frame δ z (ask δ z T) c k (k/z) T E (P+ν*J) (variance Y w t) :=
      ⟨s.ld,s.ud,s.pz,s.bound,r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,add_nonneg r.nP nk,s.room,lo,s.cone,by linarith only [s.cap,s.base],
        s.trend,extra,by
          by_cases two : b = 2
          · exact .inr (s.last_slope two)
          · exact .inl (by linarith only [s.many two,s.cap]),
        s.price_cap,deal,bud⟩
    obtain ⟨_,_,x⟩ := f.low (step b δ z) J
    have j := Shell.apply_claim r pk x
    rw [paid_eq] at j
    exact Or.inl ⟨by linarith only [(div_le_iff₀ s.pz).mp lo,s.pz],
      le_trans (by simpa only [add_assoc,zero_mul,zero_add] using j) (add_le_add_right s.major _)⟩
  rcases le_or_gt z 0.04 with small|big
  · rw [at0 (.inr (.inr small))] at r
    have f : Fold.Poppy.Frame δ z (ask δ z T) c k (k/z) T E P (variance Y w t) :=
      ⟨s.ld,s.ud,s.pz,by linarith only [small],r.edge,pk,ek,s.nt,s.ut,rfl,
        r.nE,r.et,r.nP,s.sprout small,deal,bud⟩
    obtain ⟨_,x⟩ := f.near (H:=H) (e:=step b δ z) hi small r.nν (le_refl 0) r.nJ
    exfalso
    linarith only [r.bad,r.apply_claim pk x]
  have uc : c ≤ 1 := by linarith only [r.edge,(le_div_iff₀ s.pz).mp hi,s.pz]
  have ua : k/z ≤ 4.001 := (div_le_iff₀ s.pz).mpr (by
    linarith only [r.budget,r.nP,nk,mul_nonneg r.nγ r.nE,s.pz])
  have uk : k ≤ 1 := by linarith only [(div_le_iff₀ s.pz).mp ua,s.bound]
  have zz : z*(k/z)=k := mul_div_cancel₀ _ s.pz.ne'
  have cheap (R H₀ L : ℝ) (bnd : H+m*z ≤ R) (low : H ≤ H₀)
      (tr : ∃ s b₀ m₀ M Y w v, Table δ z (z*(k/z)) (step b δ z) T
        (Bog.fee δ z T) ν R H₀ L s b₀ m₀ M Y w v) :
      z ≤ D.total+γ*D.defect Y w l+ν*D.margin Y w (surplus G X w z)+L := by
    obtain ⟨_,_,_,_,_,_,_,tab⟩ := tr
    rw [zz] at tab
    have le := s.below.trans eg
    have st : Stage δ z k (step b δ z) T (Bog.fee δ z T) ν R H₀
        c E J (P+(γ-Bog.fee δ z T)*E) (variance Y w t) H m :=
      ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,by
        have d := s.pd
        have n := s.nt
        have a := s.pz
        unfold Bog.fee
        positivity,
        r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,add_nonneg r.nP (mul_nonneg (sub_nonneg.mpr le) r.nE),
        by linarith only [r.budget],deal,bnd,low⟩
    have y := raise_cost le r.nE pk.le (st.deliver tab)
    have u := Boost.apply_charge r sys.cap s.bm pk y
    rw [paid_eq] at u
    simpa only [add_assoc,zero_mul,zero_add] using u
  by_cases t₂ : b = 2
  · have l := s.last t₂
    right
    rw [ceilingCost,ite_eq_left t₂,ceiling,ite_eq_left (Or.inl t₂),← at0 (.inr (.inl t₂))]
    apply le_trans _ (add_le_add_right s.low_spend _)
    apply cheap (δ*((2.09+T)*(2.09+T)-2.09)) (δ*((2.09+T)*(2.09+T)-2.09)-2*z)
    · linarith only [s.eq,l]
    · linarith only [s.eq,l,mul_le_mul_of_nonneg_right s.hm s.pz.le]
    rw [fn,factor,step,ite_eq_left t₂,ite_eq_left t₂]
    exact last t₂ _ hi ua big
  rcases le_total (k/z) 1.29 with mid|m₁
  · left
    refine ⟨by linarith only [(div_le_iff₀ s.pz).mp mid,s.pz],?_⟩
    rw [← at0 (.inl mid)]
    apply le_trans _ (add_le_add_right s.low_spend _)
    apply cheap (Meadow.height T) (Meadow.short z T)
    · unfold Meadow.height
      exact s.eq.le.trans s.cap
    · exact s.mid t₂
    rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
    exact Meadow.reach s.ld s.ud hi mid (by linarith only [big]) s.bound s.nt s.ut
  rcases le_total (k/z) 1.38 with mid|high
  · exfalso
    have j : z ≤ D.total+γ*D.defect Y w l+ν*D.margin Y w (surplus G X w z)+0 := by
      apply cheap (Wheel.height T) (Wheel.short δ z T)
      · unfold Wheel.height
        exact s.eq.le.trans s.cap
      · exact s.turn t₂ big.le
      rw [fn,factor,step,ite_eq_right t₂,ite_eq_right t₂]
      exact Wheel.reach s.ld s.ud m₁ mid big.le s.bound s.nt (s.half_top t₂ big.le)
    have bad := r.bad
    rw [paid_eq] at bad
    linarith only [bad,j]
  have f : γ = Haven.fee δ T Q := at1 high t₂ big
  have no : ¬ (b = 2 ∨ z ≤ 0.04) := by simp [t₂,not_le.mpr big]
  have u : step b δ z = Haven.reach δ z := ite_eq_right t₂
  have p : ν = Haven.rate δ z T := fn.trans (ite_eq_right t₂)
  have sqeq : sq G X w = Q + m := by
    have id : (∑ i ∈ X,w i * surplus G X w z i) = sq G X w-(1+z)*∑ i ∈ X,w i := by
      rw [sq,rect_load,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold surplus; ring
    rw [total] at id
    linarith only [s.eq,id,eh]
  right
  rw [ceilingCost,ite_eq_right t₂,ceiling,levy,ite_eq_right no,ite_eq_right no,← f]
  rcases h t₂ _ high ua big with std|⟨five,sp⟩
  · obtain ⟨H₀,low,ρ,Λ,Δ,nρ,uΛ,hΔ,_,_,_,_,_,_,_,tab⟩ := std
    rw [zz,← u,← f,← p] at tab
    have st : Stage δ z k (step b δ z) T γ ν Q H₀ c E J P (variance Y w t) H m :=
      ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,s.pos.trans_le eg,r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,r.nP,
        r.budget.le,deal,s.eq.le,low⟩
    have sh := Gale.shift (z:=z) (K:=Δ-Q) sys nρ uΛ total len
      (by linarith only [hΔ,sqeq])
    have x := Gale.apply_charge r sh sys.cap s.bm pk (Gale.deliver st tab)
    rw [paid_eq] at x
    simpa [add_assoc] using x
  obtain ⟨H₀,low,ρ,Λ,Δ,nρ,uΛ,hΔ,_,_,_,_,_,_,_,tab⟩ := sp
  rw [zz,← u,← f,← p] at tab
  have st : Stage δ z k (step b δ z) T γ ν (5*z+H₀) H₀ c E J P (variance Y w t) H 5 :=
    ⟨s.pd,s.sd,s.pz.le,pk,uk,s.ne,s.pos.trans_le eg,r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,r.nP,
      r.budget.le,deal,by linarith only [low],low⟩
  have sh := Gale.shift (z:=z) (K:=Δ-Q) sys nρ uΛ total len
    (by linarith only [hΔ,sqeq])
  suffices xx : z ≤ D.total+D.margin Y w (price G X Y w l z γ ν 0 t)+loss δ z Q by
    rw [paid_eq] at xx
    simpa [add_assoc] using xx
  by_contra! ch
  have x := Swell.cost r ch
  have a : 0 ≤ ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν 0 t i :=
    sum_nonneg fun i hi => mul_nonneg (r.wk.nn _ hi) (r.nL _ (tail_sub _ _ hi))
  have tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-loss δ z Q := by linarith only [x,a]
  exact (not_le.mpr ch) (Swell.apply_charge r sh sys.cap (by norm_num [five]) pk ch
    (Swell.deliver st tight tab))


lemma offer_new [Fintype V] {b : ℕ} (h : System G X w l δ b) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+step b δ z))
    (s : Board δ (∑ i ∈ X,w i*surplus G X w z i) m T z Q b)
    (ht : b ≠ 2 → Route2 b δ z T Q (∑ i ∈ X,w i*surplus G X w z i) m)
    (total : (∑ i ∈ X,w i)=m)
    (last : b = 2 → Last δ z T) (base : Iris.Bound G X w l δ)
    (r : Chart G Y w (schedule G X Y w l b δ z T Q t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Deal D' G X Y w l b δ z T Q d := by
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  let γ := fare b δ z T Q (k/z)
  let ν := factor b δ z T
  have ng : 0 ≤ γ := (s.pos).le.trans (s.prices _).1
  have ug : γ ≤ ceiling b δ z T Q := (s.prices _).2.1
  have nv : 0 ≤ ν := s.nv
  have pw := h.pos.mono sub
  have nn : Nonneg Y (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  unfold schedule at r
  rw [active_eq r.cut] at r
  rcases le_total z D.total with u|u
  · obtain ⟨E,p,q,_⟩ := r.pat.thin s.sd.le s.pz u
    exact ⟨E,0,free s.over_nn p q.le (by
      linarith only [q,mul_nonneg (ng.trans ug) (p.defect_nn fun i hi => h.len _ (sub hi)),
        mul_nonneg nv (p.margin_nn nn)])⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ ν 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,free s.over_nn r.pat u (by
      linarith only [ok,mul_le_mul_of_nonneg_right ug (r.pat.defect_nn fun i hi => h.len _ (sub hi))])⟩
  have y : Survey G X Y w l t δ c k (1+step b δ z) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,s.pd.le,s.sd.le⟩
  have pr : Plan G X Y w l t g δ z γ ν 0 c k (step b δ z) T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,j,s.pz.le,ng,nv,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  rcases ask_new s ht last base h total len rfl pr var rfl rfl with ⟨sm,paid⟩|paid
  case inr =>
    refine ⟨D,0,r.pat.toValid,Or.inl rfl,u,?_,by simpa [limit] using paid⟩
    have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.pat.residual)
    unfold speed
    linarith only [a,Savings.half r.pat]
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,u,?_,by simpa [limit] using paid⟩
  have e := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat j (by linarith only [s.ud] : δ ≤ 0.06) u
    (by linarith only [s.bound] : z ≤ 0.224) (by linarith only [e,s.pz])
  have en := tight sav (by linarith only [e])
  unfold speed
  linarith only [en,sq_nonneg D.total]


section
open Multiply

variable [Fintype V] {n : ℕ} [NeZero n]

lemma obtain_new (hs : System (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+step b δ z))
    (s : Board δ (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z Q b)
    (ht : b ≠ 2 → Route2 b δ z T Q (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m) (big : 200 ≤ n)
    (total : (∑ i ∈ Multiply.copies X n,divide w n i)=m)
    (last : b = 2 → Last δ z T)
    (base : Iris.Bound (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) b δ z T Q d := by
  have sd : δ < 1 := by linarith only [s.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let L := schedule (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) b δ z T Q
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    have c := sub_nonneg.mpr (hs.len _ (sub' hi))
    have u := sub_nonneg.mpr (mi _ (sub' hi))
    unfold L schedule Track.price
    rw [zero_mul,add_zero]
    exact add_nonneg (mul_nonneg ((s.pos).le.trans (s.prices _).1) c)
      (mul_nonneg (s.nv) u)
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L (schedule_cont ..) pl
    (fun t => uniform_price w l z _ _ 0 t) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer_new hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide s ht total last base r j
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,s.ld,s.bound,mul_le_mul_of_nonneg_left u s.pd.le]))

end



lemma last_route (s : Board δ H m T z Q b) (e : b=2) : Last δ z T := by
  intro a h u z4
  rcases le_total a 1.29 with l|l
  · exact Dusk.reach s.ld s.ud h l z4.le (by linarith only [s.tiny e]) s.nt s.ut
  exact Sun.reach s.ld s.ud l u z4.le (s.tiny e) s.nt (by linarith only [s.cap,s.base,z4])

def Corridor (δ z T Q H m : ℝ) (b : ℕ) :=
  ∀ a, 1.85 ≤ a → a ≤ 4.001 → 0.098 ≤ z → 4 ≤ b → b ≤ 5 →
    Gale.Soar.Sufficient δ a z T Q H m ∨ b = 5 ∧ Swell.Heron.Sufficient δ a z T Q H m

lemma route (s : Board δ H m T z Q b) (c : Corridor δ z T Q H m b)
    (ne : b ≠ 2) : Route2 b δ z T Q H m := by
  intro a la ua lz
  have ut := s.half_top ne lz.le
  obtain ⟨ht,hl,t,n,u,e,h⟩ := Ridge.geometry s.ld s.ud s.pz s.nt ut
    (s.triple ne) s.eq s.nh s.pal s.cap
  have r (w : Ridge.Ready δ a z T) : Gale.Soar.Sufficient δ a z T Q H m :=
    Gale.Soar.lift ⟨_,h,Jet.charge_table (w hl ht) n u e⟩
  rcases le_total a 1.85 with a1|a1
  · left
    apply r
    apply Ridge.wave0 ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [s.ld,s.ud,la,ua,lz,s.bound,s.nt,ut,a1]
  rcases le_total z 0.098 with z1|z1
  · left
    apply r
    apply Ridge.wave1 ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [s.ld,s.ud,la,ua,lz,s.bound,s.nt,ut,a1,z1]
  by_cases b3 : b=3
  · left
    exact Gale.Soar.lift (Jet.small Jet.wave3 s b3 a1 ua z1)
  by_cases b6 : 6 ≤ b
  · left
    exact Gale.Soar.lift (Jet.big Jet.wave6 s b6 a1 ua z1)
  have := s.two
  exact c a a1 ua z1 (by omega) (by omega)

end Bay.Slate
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
namespace Glacier
open Arcs Coast SpanPrice
open Bay.Slate (Span Board)

def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.53*lengthCost X w l ≤ 1.012 ∧
    energy G X w a+((∑ i ∈ X,w i)-(a:ℝ))+1.53*lengthCost X w l ≤ 1.012

variable {z d T : ℝ}

def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2.08*δ ∧ M ≤ δ*phi δ (A+M) T

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))

section
variable {A M A' T' M' Q q : ℝ}

lemma cap (p : Span δ) (n : 0 ≤ Q) (nt : 0 ≤ T) (u : Q+1.53*T ≤ 1.012) :
    phi δ Q T ≤ 2.07 := by
  have x : Q+1.53*T ≤ 1.012 := by linarith only [u,p.ud]
  have b : phi δ Q T ≤ 1.06*Q+pitch δ*T+
      (0.77*Q+0.66*T)*(Q+1.53*T) := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right (uw p) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) (mul_nonneg n nt),
      mul_nonneg n nt,sq_nonneg T]
  unfold pitch at b
  linarith only [b,x,n,nt,mul_le_mul_of_nonneg_right p.ud nt,mul_le_mul_of_nonneg_left x
    (show 0 ≤ 0.77*Q+0.66*T by positivity)]

lemma negative (p : Span δ) (na : 0 ≤ A) (nt : 0 ≤ T) (s : A+1.53*T ≤ 1.012)
    (m : M ≤ 0) : Limit δ A T M := by
  have k : δ*(1.06+tilt δ*T) ≤ 1 := by
    have t : tilt δ*T ≤ 1.2 := by
      linarith only [na,s,mul_le_mul_of_nonneg_right (SpanPrice.ut p) nt]
    linarith only [p.ud,mul_le_mul_of_nonneg_left t p.pd.le]
  refine ⟨by linarith only [p.pd,m],?_⟩
  have h : M*(1.06+tilt δ*T) ≤ phi δ (A+M) T := by
    unfold phi pitch
    linarith only [na,nt,mul_nonneg p.pd.le nt,sq_nonneg T,mul_nonneg (pw p).le (sq_nonneg (A+M)),
      mul_nonneg (pt p).le (mul_nonneg na nt)]
  linarith only [mul_le_mul_of_nonneg_left h p.pd.le,mul_le_mul_of_nonpos_right k m]

lemma rises (p : Span δ) (na : 0 ≤ A') (ua : A' ≤ A)
    (nt : 0 ≤ T') (lt : T' ≤ T) (s : A+1.53*T ≤ 1.012)
    (nm : 0 ≤ M) (lm : M ≤ M') (b : Limit δ A' T' M') : Limit δ A T M := by
  have n := na.trans ua
  have nn := nt.trans lt
  have ax := phi_rise p (add_nonneg na (nm.trans lm)) (add_le_add_left ua M')
    (by linarith only [nt] : -0.101 ≤ T')
  have ay : phi δ (A+M') T' ≤ phi δ (A+M') T := by
    linarith only [phi_diff δ (A+M') (A+M') T' T,mul_nonneg (sub_nonneg.mpr lt)
      (show 0 ≤ pitch δ+tilt δ*(A+M')+T'+T by
        unfold pitch
        linarith only [p.pd,nt,nn,mul_nonneg (pt p).le (add_nonneg n (nm.trans lm))])]
  have t : 1.06+quad δ*(A+M+(A+M'))+tilt δ*T ≤ 5 := by
    linarith only [s,n,nn,lm,b.1,p.ud,mul_le_mul_of_nonneg_right (uw p)
      (add_nonneg (add_nonneg n nm) (add_nonneg n (nm.trans lm))),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) nn]
  have a : phi δ (A'+M') T' ≤ phi δ (A+M) T+5*(M'-M) := by
    linarith only [ax,ay,phi_diff δ (A+M) (A+M') T T,
      mul_le_mul_of_nonneg_left t (sub_nonneg.mpr lm)]
  refine ⟨lm.trans b.1, ?_⟩
  linarith only [b.2,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_nonneg (sub_nonneg.mpr lm) (show 0 ≤ 1-5*δ by linarith only [p.ud])]

end

lemma cut_weights {m : ℝ} (h : System G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, System G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l ∧
      (∀ i ∈ X,v i ≤ w i) := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_,fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq⟩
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

lemma reduce (h : System G X w l δ a) (pa : 0 < a) (p : Span δ)
    (box : Box G X w l δ) (ir : Iris.Bound G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Iris.Bound G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2.08*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.pd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact negative p (h.energy_nn pa) nn ok.1 (sub_nonpos.mpr sm)
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2.08*δ) with sm|lg
  · exact bound _ h box ir ok big sm
  obtain ⟨v,d,b,e,y,t,sm⟩ := cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    constructor <;> linarith only [ok.1,ok.2,y,t,lg,e]
  have z := bound _ d b (ir.shrink (Subset.refl _) sm) s (by rw [e]; linarith) e.le
  have nv := d.energy_nn pa
  have c := cap p (add_nonneg nv (show 0 ≤ (∑ i ∈ X,v i)-(a:ℝ) by linarith only [e,pd]))
    (len_nonneg d.pos.nn d.len) (by unfold Safe at s; linarith only [s.2,e])
  linarith only [e,z.2,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (p : Span δ)
    (s : Safe G X w l 1) : Target G X w l δ 1 := by
  have pd := p.pd
  have ud := p.ud
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  rcases le_total (∑ i ∈ X, w i) ((1:ℕ):ℝ) with c|c
  · exact negative p n nt s.1 (sub_nonpos.mpr c)
  have a := phi_rise p (show (0:ℝ) ≤ 0 from le_rfl) (add_nonneg n (sub_nonneg.mpr c))
    (show -0.101 ≤ lengthCost X w l by linarith only [nt])
  unfold Target Limit
  unfold Safe at s
  simp only [Nat.cast_one,phi,zero_mul,zero_add,mul_zero,add_zero] at a
  have k : (2+1.04*δ+lengthCost X w l)*lengthCost X w l ≤ 2 := by
    have m : lengthCost X w l ≤ 0.67 := by linarith only [n,s.1]
    linarith only [mul_le_mul_of_nonneg_right ud nt,mul_le_mul_of_nonneg_right m nt,m]
  rw [Nat.cast_one]
  exact ⟨by linarith only [j,pd,mul_le_mul_of_nonneg_left k pd.le],
    by
      apply le_trans (by linarith only [j] :
        _ ≤ δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l))
      apply mul_le_mul_of_nonneg_left _ pd.le
      apply le_trans _ a
      unfold pitch
      linarith only [nt,mul_le_mul_of_nonneg_right ud nt]⟩

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    System G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Iris.Bound G' X' w' l' δ ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))


def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,ir,u,back⟩ := s
  exact back (j t b g ir pa u)


def value (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ))

abbrev State (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ z : ℝ) :=
  Board δ (∑ i ∈ X,w i*surplus G X w z i) (∑ i ∈ X,w i)
    (lengthCost X w l) z (value G X w a) a

abbrev Offer (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ) (a : ℕ) (δ z d : ℝ) :=
  Bay.Slate.Deal D G X Y w l a δ z (lengthCost X w l) (value G X w a) d

lemma state (p : Span δ) (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ba : 2 ≤ a) (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2.08*δ)
    (range : Safe G X w l a) (pz : 0 < z) : State G X w l a δ z := by
  refine ⟨p,pz,len_nonneg h.pos.nn h.len,?_,ba,ge,?_,Mast.excess G X w a z,?_,?_,?_⟩
  · linarith only [h.energy_nn (by omega : 0 < a),range.1]
  · linarith only [up,p.ud]
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · unfold value energy
    linarith only [h.test]
  · unfold value
    linarith only [range.2]

lemma band {H m Q : ℝ} (v : Board δ H m T z Q a) : Band δ z T :=
  ⟨v.toSpan,v.pz,v.bound,v.nt,v.ut,v.room⟩

lemma bottom {H m Q h : ℝ} (v : Board δ H m T z Q a) (g : 3 ≤ m) (e : h ≤ H) :
    floor δ z T ≤ δ*(Q-h) := by
  have l : z ≤ δ*(m-1+2.23*T) := by
    apply le_of_mul_le_mul_left _ (by linarith only [g] : 0 < m)
    linarith only [v.mz,v.pal,mul_nonneg (mul_nonneg v.pd.le v.nt)
      (show 0 ≤ 0.23*m-T by linarith only [g,v.ut])]
  unfold floor
  linarith only [mul_le_mul_of_nonneg_right l v.pz.le,
    mul_le_mul_of_nonneg_left (show m*z ≤ Q-h by linarith only [v.eq,e]) v.pd.le]

lemma basin {H m Q : ℝ} (v : Board δ H m T z Q a) (g : 3 ≤ m) : Basin δ z T Q := by
  have c := v.cap
  refine ⟨v.toSpan,v.pz,v.bound,v.nt,v.ut,by linarith only [c],?_,?_⟩
  · simpa using bottom v g v.nh
  linarith only [v.mz,mul_le_mul_of_nonneg_right g v.pz.le]

lemma sharp {H m Q : ℝ} (s : Board δ H m T z Q a) : z ≤ 0.188 := by
  by_contra! h
  have u : 1.012-1.53*T-z*(1-2.34*T) ≤ 0.824 := by
    linarith only [h,mul_nonneg s.nt (show 0 ≤ 1.53-2.34*z by linarith only [s.bound])]
  linarith only [s.trend,mul_le_mul_of_nonneg_left u s.pd.le,s.ud,
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.188) h.le]

lemma rate {q : ℝ} (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) (uz : z ≤ 0.188) :
    1.53*q ≤ speed d z q := by
  have w := pow_le_pow_left₀ nq uq 2
  unfold speed
  rcases b with rfl|rfl <;> linarith only [nq,w,mul_le_mul_of_nonneg_right (uq.trans uz) nq]
lemma go [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (u : State G X w l (a+1) δ z)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2.08*δ)
    (big : 3 ≤ ∑ i ∈ X,w i)
    (na : a+1 ≠ 2) (v : Offer D G X (row G X x) w l (a+1) δ z d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Bay.Slate.arrange h sub n v
  have t := v.valid.ordered_step h hx er
  have r := rate v.kind v.valid.total_nn v.small (sharp u)
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have nf : Nonneg X (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi i hi)
  have nn := v.valid.margin_nn (fun i hi => nf i (sub hi))
  have eu := Mast.excess G X w (a+1) z
  have b := basin u big
  have k := Mast.bill v.valid sub h.pos nf
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,
    ir.step v.valid.toReady sub h.len R,?_,?_⟩
  · unfold Safe
    rw [new_total D sub,n,e]
    have cap := u.cap
    unfold value at cap
    push_cast at cap ge ⊢
    constructor <;> linarith only [cap,ge,v.small,nd,s,r,nn]
  intro tail
  unfold Target Limit at *
  rw [new_total D sub,n,e] at tail
  refine ⟨by linarith only [up],?_⟩
  have m := move b (band u) na nn
    (by unfold value; linarith only [eu,k,mul_le_mul_of_nonneg_right big u.pz.le])
    (bottom u big k) v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) v.kind
    (X:=energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      ((∑ i ∈ X,w i)-(1+z)+D.total-(a:ℝ)))
    (by push_cast at ge; linarith only [ge,t.energy_nn pa])
    (by unfold value; push_cast; linarith only [s]) v.cost
  unfold value at m
  push_cast at m ⊢
  linarith only [m,tail.2]


lemma endgame [Fintype V] [Fintype W] (h : System G X w l δ (1+1))
    (gap : Sharp.Gap X l) (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (p : Span δ) (u : State G X w l (1+1) δ z)
    (up : (∑ i ∈ X,w i) ≤ ((1+1:ℕ):ℝ)+2.08*δ)
    (v : Offer D G X (row G X x) w l (1+1) δ z d) : Target G X w l δ (1+1) := by
  have sub := row_sub G X x
  obtain ⟨R,er,_⟩ := v.valid.save_order
  have t := v.valid.ordered_step h hx er
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have eu := Mast.excess G X w (1+1) z
  have bq : 2*z ≤ energy G X w (1+1) + ((∑ i ∈ X,w i)-((1+1:ℕ):ℝ)) := u.base
  have ub : z ≤ 2.66*δ := by
    have y := u.mb
    norm_num at y
    linarith only [u.slope,mul_le_mul_of_nonneg_left
      (show (∑ i ∈ X,w i)-1+2.34*lengthCost X w l ≤ 2.66 by linarith only [y,u.ut]) p.pd.le]
  have m := half_move (band u) ub bq nd
    (Climb.def_le h sub v.valid) v.small v.kind (by
      have d₁ := v.kind
      have v1 := v.cost
      rcases d₁ with rfl|rfl <;> simpa [Bay.Slate.limit,Bay.Slate.factor,Bay.Slate.ceiling,
        Bay.Slate.ceilingCost,show Bay.Slate.spend δ z (lengthCost X w l) = spend δ z (lengthCost X w l) by rfl] using v1)
  have n' := len_nonneg t.pos.nn t.len
  have f := Sharp.last t (gap.update v.valid.toReady sub) p.pd.le
    (by linarith only [p.ud] : δ ≤ 0.06) e
  rw [e] at n'
  rw [new_total D sub,n] at f
  refine ⟨by linarith only [up],?_⟩
  unfold psi pitch at m
  push_cast at m ⊢
  linarith only [m,f]


lemma restore [Fintype W] {N : Web W} {Y : Finset W} {v u : W → ℝ}
    (p : Span δ) (safe : Safe G X w l a) (ge : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (j : Holds δ b) (pb : 0 < b)
    (h : System N Y v u δ b) (box : Box N Y v u δ) (gap : Sharp.Gap Y u) (ir : Iris.Bound N Y v u δ)
    (ae : energy N Y v b ≤ energy G X w a)
    (te : lengthCost Y v u ≤ lengthCost X w l)
    (me : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ Y,v i)-(b:ℝ)) : Target G X w l δ a := by
  obtain ⟨t,d,bx,e,y,f,sm⟩ := cut_weights (m:=(b:ℝ)+((∑ i ∈ X,w i)-(a:ℝ))) h pb box p.sd.le
    (le_add_of_nonneg_right (sub_nonneg.mpr ge)) (by linarith only [me])
  have s : Safe N Y t u b := by
    unfold Safe at *
    constructor <;> linarith only [safe.1,safe.2,ae,te,y,f,e]
  exact rises p (d.energy_nn pb) (y.trans ae) (len_nonneg d.pos.nn d.len) (f.trans te)
    safe.1 (sub_nonneg.mpr ge) (by linarith only [e]) (j d bx gap (ir.shrink (Subset.refl _) sm) pb s)

lemma skip [Fintype V] (j : Holds δ a) (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Span δ)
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

  refine restore p safe ge j pa t (v.box box sub R) (gap.update v.toReady sub)
    (ir.step v.toReady sub h.len R) (by linarith only [s,sq_nonneg z]) (by linarith only [e,nd]) ?_
  rw [new_total (Arcs.empty V) sub,n,empty_total]
  push_cast
  linarith only [nz]


section
variable {A M A' T' M' Q c P : ℝ}

lemma wide_bound (p : Span δ) (nt : 0 ≤ T) (na : 0 ≤ A) (nm : 0 ≤ M)
    (uc : c ≤ 1.06+quad δ*(A+M))
    (h : δ*phi δ (A+M) T < M) :
    δ*c*(A+M) < M := by
  have k : 0 ≤ pitch δ+tilt δ*(A+M)+T := by
    unfold pitch
    linarith only [p.pd,nt,mul_nonneg (pt p).le (add_nonneg na nm)]
  unfold phi at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right uc (add_nonneg na nm)) p.pd.le,
    mul_nonneg p.pd.le (mul_nonneg nt k)]

lemma wide_smaller (p : Span δ) (lt : T' ≤ T) (nt : 0 ≤ T') (na : 0 ≤ A')
    (ua : A' ≤ A) (nm : 0 ≤ M') (lm : M' ≤ M)
    (uc : c ≤ 1.06+quad δ*(A+M))
    (h : δ*phi δ (A+M) T < M) (h' : M' ≤ δ*phi δ (A'+M') T') :
    δ*c*((A+M)-(A'+M')) < M-M' := by
  have a : 0 ≤ A'+M' := add_nonneg na nm
  have k : 0 ≤ pitch δ+tilt δ*(A'+M')+T'+T := by
    unfold pitch
    linarith only [p.pd,nt,lt,mul_nonneg (pt p).le a]
  have l : c ≤ 1.06+quad δ*((A'+M')+(A+M))+tilt δ*T := by
    linarith only [uc,mul_nonneg (pw p).le a,mul_nonneg (pt p).le (nt.trans lt)]
  have y : c*((A+M)-(A'+M')) ≤ phi δ (A+M) T-phi δ (A'+M') T' := by
    linarith only [phi_diff δ (A'+M') (A+M) T' T,
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (add_le_add ua lm)),
      mul_nonneg (sub_nonneg.mpr lt) k]
  linarith only [h,h',mul_le_mul_of_nonneg_left y p.pd.le]

lemma wide_cash (d : 0 < 1-δ*c) (h : δ*c*(A+M) < M) :
    δ*(c/(1-δ*c)*A) ≤ M := by
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ d]
  linarith only [h]
end

lemma wide [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : System G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (v : State G X w l a δ z)
    (up : (∑ i ∈ X,w i) ≤ (a:ℝ)+2.08*δ)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+Bay.Slate.step a δ z) := by
  let c := if a = 2 then (0:ℝ) else 1.04+1.85*z
  have nc : 0 ≤ c := by unfold c; split <;> linarith only [v.pz]
  have sc : Bay.Slate.step a δ z = δ*c*z := by
    unfold c Bay.Slate.step Bay.Haven.reach
    split <;> ring
  have den : 0 < 1-δ*c := by
    have m : c ≤ 1.4 := by unfold c; split <;> linarith only [v.bound]
    linarith only [mul_le_mul p.ud m nc (by norm_num : (0:ℝ) ≤ 0.04167)]
  have uc : c ≤ 1.06+quad δ*value G X w a := by
    have s : 0 ≤ value G X w a := by linarith only [v.base,v.pz]
    unfold c
    split
    · linarith only [mul_nonneg (pw p).le s]
    next ne =>
      linarith only [mul_le_mul_of_nonneg_right (lw p) s,v.mz,v.pz,
        mul_le_mul_of_nonneg_right (v.triple ne) v.pz.le]
  have fail : δ*phi δ (value G X w a) (lengthCost X w l) < (∑ i ∈ X,w i)-(a:ℝ) :=
    lt_of_not_ge fun k => bad ⟨by linarith only [up],k⟩
  have m := wide_cash den (wide_bound p v.nt (h.energy_nn (by have := v.two; omega))
    (sub_nonneg.mpr v.bm) uc fail)
  refine Strong.make_wide h box mi v.pz.le (by linarith only [v.bound]) p.pd
    (div_nonneg nc den.le) v.ne ?_ (by linarith only [m]) ?_
  · rw [sc]
    exact le_of_eq (by field_simp)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  by_cases inc : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ U,w i)-(b:ℝ)
  · exact (bad (restore p safe v.bm (ih b ba) pb t d (gap.mono sub) (ir.mono sub) e len inc)).elim
  have dec := le_of_not_ge inc
  have s : Safe G U w l b := by
    unfold Safe at *
    constructor <;> linarith only [safe.1,safe.2,e,len,dec]
  have q := ih b ba t d (gap.mono sub) (ir.mono sub) pb s
  rcases le_total (∑ i ∈ U,w i) (b:ℝ) with l|l
  · linarith only [l,m,mul_nonneg (mul_nonneg p.pd.le (div_nonneg nc den.le)) (t.energy_nn pb)]
  have y := wide_smaller p len (len_nonneg t.pos.nn t.len) (t.energy_nn pb)
    e (sub_nonneg.mpr l) dec uc fail q.2
  have u := wide_cash den (A:=energy G X w a-energy G U w b)
    (M:=((∑ i ∈ X,w i)-(a:ℝ))-((∑ i ∈ U,w i)-(b:ℝ))) (by linarith only [y])
  linarith only [u]
open Multiply

def Certified (δ : ℝ) :=
  ∀ {H m T z Q : ℝ} {b : ℕ}, Board δ H m T z Q b →
    δ*phi δ Q T < m-(b:ℝ) → Bay.Slate.Corridor δ z T Q H m b

lemma positive [Fintype V] (cert : Certified δ) (p : Span δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 0 < a)
    (h : System G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (safe : Safe G X w l (a+1))
    (gt : ((a+1:ℕ):ℝ) < ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2.08*δ)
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
    simpa only [Safe,energy_eq,length_eq,Multiply.total] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ copies X N,divide w N i := by
    simpa only [Multiply.total] using gt.le
  have l₂ : (∑ i ∈ copies X N,divide w N i) ≤ ((a+1:ℕ):ℝ)+2.08*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ i ∈ copies X N, 1+z ≤ load (extend G N) (copies X N) (divide w N) i := by
    intro i hi
    rw [fold_load, fold_divide]
    exact mi _ (member.mp hi)
  have v := state p g mi' (by omega) l₁ l₂ s pz
  by_contra bad
  have ir' := ir.splitCopies (n:=N) h.pos.nn
  have full := wide p ih g b t ir' s mi' v l₂ bad
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : copies (row G X x) N = row (extend G N) (copies X N) y := (row_eq G X y).symm
  obtain ⟨D,d,r⟩ := Bay.Slate.obtain_new g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v (Bay.Slate.route v
      (cert v (lt_of_not_ge fun d => bad ⟨by linarith only [l₂],d⟩))) le_rfl rfl
    (Bay.Slate.last_route v) ir'
  rw [key] at r
  by_cases ea : a = 1
  · subst a
    exact bad (endgame g t sub mass p v l₂ r)
  have big : 3 ≤ ∑ i ∈ copies X N,divide w N i :=
    le_trans (by exact_mod_cast (show 3 ≤ a+1 by omega)) l₁
  exact bad (solved (ih a (by omega)) pa (go g b t ir' pa sub mass mi' v l₁ l₂ big (by omega) r))


theorem holds (p : Span δ) (cert : Certified δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro V _ G X w l h box gap ir pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p ok
      have u : 0 < a := by omega
      apply reduce h pa p box ir ok
      intro v t b iw safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact skip (ih a (by omega)) t b gap iw safe u p gt.le hx n mi small
      exact positive cert p ih u t b gap iw safe gt up hx n mi pz


end Glacier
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

namespace Tundra
open Arcs Glacier Wall
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def scale := 0x186a0

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+0x5fa*T ≤ 0x3f4*L ∧
    scale*(X*(0x424*r*L+(545*r+0x14aa)*X)+T*((0x7d0*r+0x410)*L+0x646*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)+scale*380*T*X)

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(0x424*r*L+(545*r+0x14aa)*X)+T*((0x7d0*r+0x410)*L+0x646*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)+scale*380*T*X) :
    Glacier.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.101 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Glacier.phi Glacier.quad tilt pitch
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.53*t ≤ 1.012 ∧ Glacier.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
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
        (0x186a0*((b:ℝ)*(0x186a0*Z+n)+(0x186a0*Z:ℝ)^2)+k*(0x186a0:ℝ)^2) =
        0x186a0*((b:ℝ)^2+0x186a0^2)+c*(n:ℝ)^2 := by
      unfold L b n scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+0x5fa*T ≤ 0x3f4*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.53*t ≤ 1.012
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2

theorem launch (cert : Certified δ) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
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
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := holds p cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])



open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}

def gate (r Z : ℕ) : Gate := fun A E => price r Z A 0x61a80 E

lemma first (cert : Certified δ) [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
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
    (Sharp.Gap.one _) (Iris.root M pd rate) pa p rate en L size hx count rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 0x61a80=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus



open Gale.Soar (Covers Ready sufficient)

def Four : Prop := Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4074),(0,0xa028)]
def Five : Prop :=
  Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4a38),(0,0x86c4)] ∧
  Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4a38),(0,0x86c4)] ∧
  Swell.Heron.Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4a38),(0,0x86c4)]

lemma certify (r₄ : Four) (r₅ : Five) : Certified δ := by
  intro H m T z Q b v fail a la ua lz lb ub
  have bm : 4 ≤ m := (show (4:ℝ) ≤ b by exact_mod_cast lb).trans v.bm
  have q : 4*z ≤ Q := (mul_le_mul_of_nonneg_right bm v.pz.le).trans v.mz
  have q1 : 0.392 ≤ Q := by linarith only [q,lz]
  have q0 : 0 ≤ Q := by linarith only [q1]
  have p : 5.25*z+2.65*T ≤ Glacier.phi δ Q T := by
    have r : 1.3125 ≤ 1.06+quad δ*Q := by
      linarith only [q1,mul_le_mul_of_nonneg_right (SpanPrice.lw v.toSpan) q0]
    have t : 2.65 ≤ pitch δ+tilt δ*Q+T := by
      unfold pitch
      linarith only [q1,mul_le_mul_of_nonneg_right (SpanPrice.lt v.toSpan) q0,v.nt,v.ld]
    unfold Glacier.phi
    linarith only [q,mul_le_mul_of_nonneg_left r q0,mul_le_mul_of_nonneg_left t v.nt]
  have lower : (b:ℝ)+δ*(5.25*z+2.65*T) ≤ m := by
    linarith only [fail,mul_le_mul_of_nonneg_left p v.pd.le]
  have roof : Q ≤ δ*((b+T+0.09)*(b+T+0.09)-(b+0.09)) := by
    have h := mul_nonneg (sub_nonneg.mpr v.mb)
      (show 0 ≤ (b:ℝ)+0.09+m+2*T-1 by linarith only [bm,v.nt,v.mb])
    linarith only [v.pal,mul_nonneg v.pd.le h]
  by_cases spec : b = 5 ∧ 2.42 ≤ a ∧ a ≤ 3
  · obtain ⟨rfl,la5,ua5⟩ := spec
    refine Or.inr ⟨rfl,?_⟩
    have j := v.bm
    norm_num at j
    have q : 5*z ≤ Q := (mul_le_mul_of_nonneg_right j v.pz.le).trans v.mz
    have q1 : 0.49 ≤ Q := by linarith only [q,lz]
    have ut : T ≤ 0.345 := by linarith only [v.cap,lz,q]
    have rp : 7*z+2.79*T ≤ Glacier.phi δ Q T := by
      have t₀ : 0.70 ≤ quad δ := by unfold quad; linarith only [v.ld]
      have r : 1.4 ≤ 1.06+quad δ*Q := by
        linarith only [q1,mul_le_mul_of_nonneg_right t₀ q0]
      have t : 2.79 ≤ pitch δ+tilt δ*Q+T := by
        unfold pitch
        linarith only [q1,mul_le_mul_of_nonneg_right (SpanPrice.lt v.toSpan) q0,v.nt,v.ld]
      unfold Glacier.phi
      linarith only [q,mul_le_mul_of_nonneg_left r q0,mul_le_mul_of_nonneg_left t v.nt]
    have rd : Swell.Heron.Ready ⟨5,0x18b50⟩ δ a z T := by
      apply r₅.2.2 ![δ,a,z,T]
      intro i
      fin_cases i <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,v.bound,la5,ua5]
    have h5 : ((5:ℕ):ℝ)+δ*(7*z+2.79*T) ≤ m := by
      rw [add_comm]
      exact le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_left rp v.pd.le).trans fail.le)
    refine Swell.Heron.sufficient rd ?_ ?_ v.nh roof ?_ v.pd.le v.nt (by linarith only [bm]) v.mb
    · change H+z*(((5:ℕ):ℝ)+δ*(7*z+2.79*T)) ≤ Q
      linarith only [v.eq,mul_le_mul_of_nonneg_right h5 v.pz.le]
    · exact (mul_le_mul_of_nonneg_right v.bm v.pz.le).trans v.mz
    norm_num [Swell.Heron.top]
    linarith only [v.cap]
  left
  suffices g : Ready ⟨b,0x18b50⟩ δ a z T by
    refine sufficient g ?_ ?_ v.nh roof ?_ v.pd.le v.nt (by linarith only [bm]) v.mb
    · change H+z*(b+δ*(5.25*z+2.65*T)) ≤ Q
      linarith only [v.eq,mul_le_mul_of_nonneg_right lower v.pz.le]
    · exact (mul_le_mul_of_nonneg_right v.bm v.pz.le).trans v.mz
    norm_num [Gale.Soar.top]
    linarith only [v.cap]
  interval_cases b
  · have ut : T ≤ 0.41 := by linarith only [v.cap,lz,q]
    have uz : z ≤ 0.165 := by
      by_contra! h
      have uh : T ≤ 0.231 := by linarith only [v.cap,h,q]
      have w := v.mb
      norm_num at w
      linarith only [h,v.ud,v.slope,mul_le_mul_of_nonneg_left
        (show m-1+2.34*T ≤ 3.64 by linarith only [w,uh]) v.pd.le]
    apply r₄ ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,uz,la,ua]
  have j := v.bm
  norm_num at j
  have ut : T ≤ 0.345 := by linarith only [v.cap,lz,v.mz,mul_le_mul_of_nonneg_right j v.pz.le]
  rcases le_total a 2.42 with al|al
  · apply r₅.1 ![δ,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,v.bound,la,al]
  have au : 3 ≤ a := le_of_not_ge fun hi => spec ⟨rfl,al,hi⟩
  apply r₅.2.1 ![δ,a,z,T]
  intro j
  fin_cases j <;> norm_num <;> constructor <;> linarith only [v.ld,v.ud,v.nt,ut,lz,v.bound,au,ua]

end Tundra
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

namespace Willow
open Quartz Local617 Gem
variable {i j : V} {N : SimpleGraph V} {Z H I m n h : ℕ} {pay : Gate}

def tax (N : SimpleGraph V) (X : Finset V) (r Z : ℕ) (i : V) :=
  deg N X i+1-(r+Z)

lemma cost (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    (∑ i ∈ X,tax N X r Z i) ≤ Bloom.limit r Z a := by
  have he : (∑ i ∈ X,tax N X r Z i) + X.card*(r+Z) = mass N X+X.card := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    trans ∑ i ∈ X,(deg N X i+1)
    · exact sum_congr rfl fun i hi => Nat.sub_add_cancel (mi i hi)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [M.n] at he
  apply le_min
  · have g := M.pay
    rw [M.n] at g
    apply Nat.le_sub_of_add_le
    linarith only [g,he]
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at g
  have h : r-1+1=r := by have := M.hr; omega
  have c : a-1+1=a := by have := M.lo; omega
  have k : 3*a-1+1=3*a := by have := M.lo; omega
  apply Nat.le_sub_of_add_le
  linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
    congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,congrArg (fun m => (r-1)*m) k,congrArg (· * (4*a)) h,
    congrArg (· * (3*a)) h,h]

lemma reflect (hi : i ∈ X) (hj : j ∈ X) : j ∈ block N X i ↔ i ∈ block N X j := by
  simp only [block,mem_insert,mem_filter,hi,hj,true_and]
  rw [eq_comm,SimpleGraph.adj_comm]

lemma double (w : V → ℕ) : (∑ i ∈ X,∑ j ∈ block N X i,w j) =
    ∑ i ∈ X,(deg N X i+1)*w i := by
  have a (i : V) (hi : i ∈ X) (f : V → ℕ) : (∑ j ∈ block N X i,f j) =
      ∑ j ∈ X,if j ∈ block N X i then f j else 0 := by
    rw [← sum_filter,show X.filter (· ∈ block N X i) = block N X i by
      ext j
      exact mem_filter.trans (and_iff_right_of_imp (fun h => block_subset N hi h))]
  rw [sum_congr rfl (fun i hi => a i hi w),sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← block_card,← smul_eq_mul,← sum_const,a i hi]
  exact sum_congr rfl fun j hj => by simp only [reflect (N:=N) hi hj]

lemma amount (I R t : ℕ) : (if t=0 then 0 else I)+(R+t)*min I t ≤ (R+I+1)*t := by
  split
  · subst t; simp
  rcases le_total t I with l|l
  · rw [min_eq_right l]
    have p : 1 ≤ t := by omega
    nlinarith [Nat.mul_le_mul_right (t-1) l,Nat.sub_add_cancel p,
      congrArg (· * t) (Nat.sub_add_cancel p),congrArg (· * I) (Nat.sub_add_cancel p)]
  rw [min_eq_left l]; nlinarith


def Room (r Z a I : ℕ) :=
  (r+Z+I+1)*Bloom.limit r Z a < (a*r+1)*I

def Local (N : SimpleGraph V) (X Y : Finset V) (r Z I : ℕ) :=
  I = 0 ∨ ∑ i ∈ Y,excess N X r Z i < I

lemma select (M : Core N r X a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (room : Room r Z a I) :
    ∃ x ∈ X,(block N X x).card=r+Z ∧ Local N X (block N X x) r Z I := by
  let e := tax N X r Z
  let w i := min I (e i)
  let u i := if e i = 0 then 0 else I
  have g : (∑ i ∈ X,(u i+∑ j ∈ block N X i,w j)) < ∑ _ ∈ X,I := by
    rw [sum_add_distrib,double,← sum_add_distrib,sum_const,smul_eq_mul,M.n]
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_left _ (cost M mi)).trans_lt room)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show deg N X i+1=r+Z+e i from (Nat.add_sub_of_le (mi i hi)).symm]
    exact amount _ _ _
  obtain ⟨i,hi,b⟩ := exists_lt_of_sum_lt g
  have v : e i = 0 := by
    by_contra n
    rw [show u i=I by simp [u,n]] at b
    omega
  refine ⟨i,hi,?_,Or.inr ?_⟩
  · rw [block_card]
    have := mi i hi
    dsimp [e,tax] at v
    omega
  have y : (∑ j ∈ block N X i,w j) < I := by omega
  have t : (∑ j ∈ block N X i,excess N X r Z j) = ↑(∑ j ∈ block N X i,w j) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have p := (single_le_sum (f:=w) (by intros; omega) hj).trans_lt y
    have f : e j < I := (min_lt_iff.mp p).resolve_left (lt_irrefl I)
    dsimp only [w]
    rw [min_eq_right f.le]
    unfold excess e tax
    rw [Nat.cast_sub (mi j (block_subset N hi hj))]
    push_cast
    rfl
  rw [t]
  exact_mod_cast y

def choice (r Z I : ℕ) := decide (I=0) || (List.range r).all fun a =>
  decide (a < Z+3 ∨ r ≤ Z*a ∨ (r+Z+I+1)*Bloom.limit r Z a < (a*r+1)*I)


open Jewel Arcs
lemma pair_budget (s : Y ⊆ X) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hi : i ∈ Y) (hj : j ∈ Y) (n : i ≠ j) :
    excess N X r Z i + excess N X r Z j ≤ ∑ p ∈ Y,excess N X r Z p := by
  have u := sum_le_sum_of_subset_of_nonneg (f:=excess N X r Z)
    (show ({i,j}:Finset V) ⊆ Y from insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    (fun t ht _ => excess_nn mi t (s ht))
  simpa [n] using u

def near (r Z k h I : ℕ) := if I=0 then 0 else r+1-(Z+k+h+I)
lemma guard (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (wc : Local N X Y r Z I)
    (i : V) (hi : i ∈ Y) (g : 1/2 ≤ D.pay i) :
    near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card := by
  have u : D.pay i ≠ 0 := by linarith
  obtain ⟨e,he,l⟩ := m.incident u
  obtain ⟨j,jy,p,v⟩ : ∃ j ∈ Y,D.pay j ≤ 1/2 ∧ ¬(fromGraph N).link i j := by
    rcases l with l|l
    · exact ⟨_,m.right _ he,m.down he,l ▸ m.gap _ he⟩
    exact ⟨_,m.left _ he,by linarith only [m.exact _ he,show 1/2 ≤ D.pay (D.snd e) by rwa [l]],
      fun v => m.gap _ he ((fromGraph N).sym (l.symm ▸ v))⟩
  have d := Quartz.pair (Z:=Z) M ((show low D Y ⊆ Y from filter_subset ..).trans s)
    (s hi) (s jy) (fun a => g.not_gt (mem_filter.mp a).2) v
    (fun t ht => (fromGraph N).sym (m.linked ht jy p))
  unfold near
  split
  · omega
  next w =>
    have c := wc.resolve_left w
    have t := partition_card D Y
    rw [ny,em,eh] at t
    rw [Nat.sub_le_iff_le_add]
    rify at t ⊢
    have b := pair_budget s mi hi jy (show i ≠ j from fun e => v (.inl e))
    linarith only [b,t,d,c]

lemma cap (m : Balanced D G Y) (i : V) : (core D).pay i ≤ 1/2 := by
  by_cases h : D.pay i = 1/2
  · exact (core_pay m h).le
  have n (e) (he : e ∈ (core D).E) := core_within m e he
  rw [Arcs.pay,both,Pi.add_apply,Pool.avoid (f:=(core D).fst) (i:=i) (core D).wt (fun e he g =>
    h (g ▸ (mem_filter.mp (n e he).1).2)), Pool.avoid (f:=(core D).snd) (i:=i) (core D).wt (fun e he g =>
    h (g ▸ (mem_filter.mp (n e he).2).2))]
  norm_num

lemma limit (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (ny : Y.card=r+Z)
    (em : (mid D Y).card=k) (eh : (high D Y).card=h) (wc : Local N X Y r Z I) :
    ¬(0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h))) := by
  rintro ⟨ip,w⟩
  have c := wc.resolve_left ip.ne'
  have t := Pine.middle m M s ny mi k h em eh
  have y := sum_le_sum (s:=Y) fun i hi =>
    mul_le_mul_of_nonneg_right (cap m i) (excess_nn mi i (s hi))
  rw [em] at t
  rw [← mul_sum] at y
  have x : (2:ℝ)*I ≤ (k:ℝ)*((r+1-(Z+k+h):ℕ):ℝ) := by exact_mod_cast w
  linarith only [x,t,c,y]


open Sprig Pool
section
variable {p c B L M U : ℝ}

lemma exactWin [Fintype W] (b : Batch G Y F C δ B)
    (all : F∪C=Y) (q : Scatter D F C c)
    (v : (D.scale δ).Valid G Y (fun _ => δ) δ)
    (nw : Nonneg Y w) (eq : D.total=p)
    (lo : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ)) :
    Prize G Y w δ p (p^2+2*((F.card:ℝ)-p)*(L-p)) := by
  have n := ready b.pd v
  have ub (i) (hi : i ∈ Y) := Sprig.cap b.pd v hi
  have a := q.rebate n b.cl b.sc b.dis
  have z := scaled_total n nw ub b.pd (le_refl (1:ℝ))
  dsimp only at z
  rw [scaled_one,one_pow] at z
  refine ⟨_,inferInstance,_,v,?_,le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) z⟩
  · rw [scale_total,eq]
  let u i := 1-D.pay i
  have nu : Nonneg Y u := fun i hi => sub_nonneg.mpr (ub _ hi)
  have t : gone G Y u =
      missing G F F u+missing G F C u+(missing G C F u+missing G C C u) := by
    rw [gone_rows,← all]
    simp only [missing,sum_union b.dis,sum_add_distrib]
  rw [flip G C F] at t
  have k (i) (hi : i ∈ F) : u i*(L-p) ≤ ∑ j ∈ C,u i*u j*(1-G.hit i j) := by
    simp only [mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nu i (b.sf hi))
    rw [← eq]
    exact sub_le_iff_le_add.mpr ((lo i hi).trans (owed G n (q.back_sum b.dis) i))
  have l : ((F.card:ℝ)-p)*(L-p) ≤ missing G F C u := by
    have y := sum_le_sum k
    rw [← sum_mul,show (∑ i ∈ F,u i)=(F.card:ℝ)-p by
      simp only [u,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,q.front_sum b.dis,eq]] at y
    exact y
  have m : 0 ≤ ∑ i ∈ Y,u i*w i := sum_nonneg fun i hi => mul_nonneg (nu _ hi) (nw _ hi)
  rw [eq] at a
  unfold windfall
  change _ ≤ 1*D.returned G Y+gone G Y u+2*(∑ i ∈ Y,u i*w i)
  linarith only [a,t,l,missing_nn (G:=G) (nu.mono b.sf) (nu.mono b.sf),
    missing_nn (G:=G) (nu.mono b.sc) (nu.mono b.sc),m]

lemma win [Fintype V] (b : Batch G Y F C δ B)
    (ud : δ ≤ 1) (all : F∪C=Y) (nw : Nonneg Y w)
    (nl : 0 ≤ L) (lu : L ≤ U)
    (lo : ∀ i ∈ F,L ≤ ((Pool.holes G C i).card:ℝ))
    (hi : ∀ i ∈ F,((Pool.holes G C i).card:ℝ) ≤ U)
    (sum : M ≤ ∑ i ∈ F,((Pool.holes G C i).card:ℝ))
    (pp : 0 < p) (goal : p ≤ chord B F.card L U M) :
    Prize G Y w δ p (p^2+2*((F.card:ℝ)-p)*(L-p)) := by
  let E := outer G F C 1 B
  have h : E.scale δ = outer G F C δ B := by simp only [E,outer,scale,mul_one_div]
  have ok : (E.scale δ).Valid G Y (fun _ => δ) δ := h.symm ▸ b.valid
  have q : Scatter E F C 1 := ⟨fun _ he => (edges_mem he).1,fun _ he => (edges_mem he).2.1,
    fun _ hj => Sprig.cap b.pd ok (b.sc hj)⟩
  have f := fee b nl lu lo hi sum
  rw [← h,scale_total] at f
  have l := goal.trans (le_of_mul_le_mul_left f b.pd)
  let s := p/E.total
  have t := pp.trans_le l
  have u : s ≤ 1 := (div_le_one t).mpr l
  apply exactWin b all (q.cut (ready b.pd ok) s u) _ nw _ lo
  · rw [exchange]
    exact ok.scale_of ud (div_pos pp t) u
  rw [scale_total]
  exact div_mul_cancel₀ _ t.ne'

end

open Wall
variable {B L A U : ℕ} {o : Gem.State}

def base (Z h l : ℕ) :=
  let p := 0x186a0*Z+0x13e5c
  (p*p+2*(0x186a0*h-p)*(0x186a0*l-p))/0x186a0

def rescue (r Z k h I n : ℕ) (pay : Gate) :=
  let M := need r Z k h
  let L := max (near r Z k h I) (M-(h-1)*n)
  decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n M (0x186a0*Z+0x13e5c) && pay 0x13e5c (base Z h L)

lemma compute (h₀ : Z+1 ≤ h) (l₀ : Z+1 ≤ L) :
    unit (base Z h L) ≤ unit (0x186a0*Z+0x13e5c)^2+
      2*((h:ℝ)-unit (0x186a0*Z+0x13e5c))*((L:ℝ)-unit (0x186a0*Z+0x13e5c)) := by
  let p := 0x186a0*Z+0x13e5c
  have b : base Z h L*0x186a0 ≤ p*p+2*(0x186a0*h-p)*(0x186a0*L-p) := Nat.div_mul_le_self _ _
  rify [show p ≤ 0x186a0*h by dsimp [p]; omega,show p ≤ 0x186a0*L by dsimp [p]; omega] at b
  unfold p at b
  unfold unit
  push_cast at b ⊢
  linarith only [b]

lemma floor {F : Finset V} {f : V → ℕ} {M : ℕ}
    (s : F.card=h) (c : M ≤ ∑ i ∈ F,f i)
    (u : ∀ i ∈ F,f i ≤ n) (hi : i ∈ F) :
    M-(h-1)*n ≤ f i := by
  have v : (∑ j ∈ F.erase i,f j) ≤ (h-1)*n := by
    rw [← s,← card_erase_of_mem hi,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hj => u _ (mem_erase.mp hj).2
  have e := sum_erase_add _ f hi
  omega

lemma rescue_ok [Fintype V] (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ loadAt D (fromGraph N) Y i)
    (nw : Nonneg Y w) (stop : Stop (fromGraph N) Y w δ Z pay)
    (nz : 0 < Z) (fu : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ n)
    (ok : rescue r Z k h I n pay) : False := by
  let L := max (near r Z k h I) (need r Z k h-(h-1)*n)
  change (decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n (need r Z k h) (0x186a0*Z+0x13e5c) && pay 0x13e5c (base Z h L)) = true at ok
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
    max_le (lower i hi) (floor field.high field.cost fu hi)
  apply stop 0x13e5c _ go
  apply Prize.weaken _ (compute h₀ l₀)
  rw [← field.high]
  refine win b ud all nw (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl _ hi))
    (fun i hi => Nat.cast_le.mpr (fu _ hi)) (M:=(need r Z 0 h:ℝ)) ?_ (by unfold unit; positivity) ?_
  · have t := Nat.cast_le (α:=ℝ) |>.mpr field.cost
    rw [Nat.cast_sum] at t
    exact t
  rw [field.high]
  simpa using good

def done (r Z H k h A B I : ℕ) (pay : Gate) (o : State) : Bool :=
  let M := need r Z k h
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (0x186a0*Z+A) o ||
    (decide (B ≠ 0) && Gem.cover (r-1) k h o.L (if o.j=0 then o.c else n) M (0x186a0*Z+B)) ||
    rescue r Z k h I (if o.j=0 then o.c else n) pay

def walk (r Z H k h A B I : ℕ) (pay : Gate) : ℕ → State → Bool
  | 0,o => done r Z H k h A B I pay o
  | d+1,o => done r Z H k h A B I pay o ||
    children o (0x186a0*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B I pay d)

lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (Pine.raised r Z k h B))
    (lt : 0x186a0*D.total < (↑(0x186a0*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B I pay d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (0x186a0*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (need r Z k h) (0x186a0*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (0x186a0*Z+B) := by unfold unit; positivity
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (0x186a0*Z+B)*(unit (0x186a0*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (Pine.raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply Pine.wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(need r Z k h)) _ _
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
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    · exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
    exact rescue_ok pd ud rate field lower nw stop nz (s.upper field.m field.isolated field.size) aid
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  have top : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ r+Z-(k+h+1) := by
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  rcases run with (run|⟨ne,ok⟩)|aid
  case inr => exact rescue_ok pd ud rate field lower nw stop nz top aid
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
        (need r Z k h) (0x186a0*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay)

def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 0x30d40) && pay A (Pine.gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h)))) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))

def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data

lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Local N X Y r Z I)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (0x186a0*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (Pine.reservoir m M s ny mi pd ud nz uu.1 l)
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+8 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 0x30d40 := by exact_mod_cast uu.2
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+8 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (Pine.isolated_cost m M s ny nz za x.1)
  have q₀ := limit m M s mi ny rfl rfl wc
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩)
  have bound (L t : ℕ) (q : pay t (strictBonus r Z k h L t))
      (b : D.total ≤ unit (0x186a0*Z+L)) :
      D.total < unit (0x186a0*Z+t) := by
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
  have l' : 0x186a0*D.total < (↑(0x186a0*Z+A:ℕ):ℝ) := by unfold unit at l; linarith only [l]
  have field : Arena D N Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gb
  exact complete pd ud rate field (Pine.middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl mi wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z := by
  intro wc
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
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩


lemma clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact cluster P za ok hi j l

end Willow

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

namespace Reed
lemma test34z1 : Willow.Trial 34 1 3 0 (Tundra.gate 34 1) := by
  refine ⟨0x278d0,0x12688,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x119b4,0xec52,0xe65c,0),(0xebc0,0xb9e8,0xb38a,0),(0xc274,0x8cf1,0x8649,0)],
    [],
    [(0,0,0,0),(0x1111a,0x110d8,0x110d8,0),(0x111f6,0xeac2,0xe5bf,0),(0xeab8,0xba47,0xb440,0),(0xc251,0x8e66,0x881b,0)],
    [(0x103a2,0x10340,0x1033f,0),(0x104e9,0x1007a,0xffe8,0),(0x10032,0xd26f,0xccbe,0),(0xd5fc,0xa47e,0x9e80,0),(0xb031,0x7ba3,0x756e,0)],
    [(0xf7fe,0xf779,0xf779,0),(0xf9ad,0xe807,0xe5d4,0xfbf0),(0xea87,0xbb8e,0xb5de,0),(0xc2fe,0x90bb,0x8acb,0)],
    [(0xed4a,0xeca4,0xeca3,0),(0xef61,0xd19c,0xce01,0xf220),(0xd6a5,0xa6c1,0xa11b,0xf43d),(0xb1af,0x7ee3,0x7909,0)],
    [(0xe382,0xe2ba,0xe2ba,0),(0xe600,0xbd22,0xb850,0xe935),(0xc47b,0x93ed,0x8e57,0xebba)],
    [(0xdaa0,0xd13e,0xd022,0),(0xd821,0xa9e5,0xa495,0),(0xb3f9,0x82fb,0x7d7b,0)],
    [(0xd2a2,0xbdd6,0xbb72,0),(0xc6c7,0x97fb,0x92bd,0)],
    [(0xcb81,0xac3e,0xa8bd,0),(0xb710,0x87eb,0x82c3,0)],
    [(0xc53b,0x9c63,0x97ee,0)],
    [(0xbaf5,0x8db2,0x88e0,0)]],?_⟩
  decide +kernel

lemma test34z2 : Willow.Trial 34 2 4 0 (Tundra.gate 34 2) := by
  refine ⟨0x278d0,0x11f80,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11575,0xebef,0xe6fa,0),(0xec60,0xbf41,0xba00,0),(0xc7bb,0x97a6,0x922d,0),(0xa741,0x74bd,0x6f1e,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10c31,0x10be5,0x10be5,0),(0x10d0e,0xe923,0xe4fa,0),(0xea1f,0xbe45,0xb950,0),(0xc669,0x97c5,0x929e,0),(0xa6d0,0x75e3,0x7098,0)],
    [(0,0,0,0),(0xff58,0xfee4,0xfee4,0x1024d),(0x1009f,0xfc09,0xfb81,0),(0xfc8d,0xd2ec,0xce3c,0),(0xd729,0xaa8d,0xa5a4,0),(0xb5fb,0x86ec,0x81da,0),(0x98c3,0x67b6,0x6287,0)],
    [(0,0,0,0),(0xf451,0xf3b5,0xf3b5,0xf82c),(0xf602,0xe59b,0xe3c3,0xf9e1),(0xe8b7,0xbe35,0xb98b,0),(0xc5ea,0x98c8,0x93f0,0),(0xa72b,0x77e4,0x72eb,0)],
    [(0,0,0,0),(0xea3b,0xe976,0xe976,0xeef4),(0xec54,0xd125,0xce2c,0xf113),(0xd6a2,0xab7c,0xa6e0,0xf333),(0xb652,0x88df,0x841d,0),(0x99ed,0x6a99,0x65bd,0)],
    [(0,0,0,0),(0xe110,0xe023,0xe022,0xe6a1),(0xe390,0xbe91,0xbaa1,0xe929),(0xc63c,0x9aab,0x9621,0xebb2),(0xa853,0x7abd,0x7614,0)],
    [(0,0,0,0),(0xd8cc,0xcff1,0xcf01,0xdf2e),(0xd6ee,0xad4d,0xa8fd,0xe21f),(0xb777,0x8bac,0x8738,0),(0x9be1,0x6e50,0x69c4,0)],
    [(0,0,0,0),(0xd169,0xbe6d,0xbc77,0xd899),(0xc75f,0x9d6b,0x992d,0xdbf2),(0xaa47,0x7e6c,0x7a12,0)],
    [(0,0,0,0),(0xcae5,0xaead,0xabd6,0xd2e0),(0xb96b,0x8f52,0x8b2a,0xd6a0),(0x9e9e,0x72db,0x6e9d,0)],
    [(0,0,0,0),(0xc53b,0xa0a0,0x9d09,0xce00),(0xad06,0x82f1,0x7ee3,0)],
    [(0,0,0,0),(0xbc2d,0x93cf,0x8ff2,0),(0xa227,0x7838,0x7445,0)],
    [(0xb795,0xa38a,0xa1a1,0),(0xb093,0x884a,0x8486,0)],
    [(0xb408,0x980f,0x9575,0),(0xa67a,0x7e67,0x7abe,0)],
    [(0xb14b,0x8e23,0x8af3,0)],
    [(0xab9a,0x8568,0x8206,0)]],?_⟩
  decide +kernel

lemma test34z3 : Willow.Trial 34 3 7 0 (Tundra.gate 34 3) := by
  refine ⟨0x278d0,0x11d8c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x114c9,0xef91,0xeb92,0),(0xf08c,0xc87c,0xc445,0),(0xd08e,0xa624,0xa1c5,0),(0xb48f,0x883a,0x83bd,0),(0x9c5a,0x6e76,0x69e4,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ace,0x10a7b,0x10a7b,0),(0x10bac,0xeb81,0xe82b,0),(0xed05,0xc61d,0xc229,0),(0xcdfd,0xa4e6,0xa0cd,0),(0xb2e7,0x8808,0x83d4,0),(0x9b90,0x6f3e,0x6af7,0)],
    [(0,0,0,0),(0,0,0,0),(0xfe8a,0xfe0c,0xfe0c,0),(0xffd3,0xfb92,0xfb22,0),(0xfc66,0xd753,0xd395,0),(0xdbcc,0xb465,0xb07f,0),(0xbf39,0x95eb,0x91e7,0),(0xa678,0x7b9d,0x7783,0),(0x9158,0x653d,0x6115,0)],
    [(0,0,0,0),(0xf266,0xf1bb,0xf1bb,0xf7ee),(0xf419,0xf36f,0xf36f,0xf9a5),(0xf5cd,0xe718,0xe59f,0xfb5e),(0xea5b,0xc4b0,0xc0fd,0),(0xcc43,0xa490,0xa0bc,0),(0xb211,0x88b5,0x84c9,0),(0x9b92,0x70de,0x6ce0,0)],
    [(0,0,0,0),(0xe87d,0xe7a6,0xe7a5,0xef4a),(0xea99,0xe9c3,0xe9c2,0xf16d),(0xecb6,0xd489,0xd22d,0xf390),(0xda08,0xb3fb,0xb057,0),(0xbe5c,0x9689,0x92ca,0),(0xa676,0x7d32,0x7960,0),(0x9228,0x67bc,0x63dc,0)],
    [(0,0,0,0),(0xdf80,0xde7c,0xde7c,0xe78b),(0xe204,0xe101,0xe100,0xea18),(0xe489,0xc3ce,0xc0b4,0xeca6),(0xcb5e,0xa51d,0xa18c,0),(0xb20a,0x8a3e,0x8697,0),(0x9c5f,0x7354,0x6f9d,0)],
    [(0,0,0,0),(0xd76b,0xd63a,0xd639,0xe0ae),(0xda55,0xd26e,0xd1af,0xe3a4),(0xd91b,0xb476,0xb114,0xe69c),(0xbe50,0x9805,0x948a,0),(0xa741,0x7f9f,0x7c12,0),(0x93c2,0x6b0d,0x6773,0)],
    [(0,0,0,0),(0xd039,0xcedb,0xced9,0xdaaf),(0xd389,0xc2c3,0xc139,0xde0e),(0xcb4d,0xa68b,0xa33c,0xe170),(0xb2d2,0x8ca0,0x893d,0),(0x9df8,0x769e,0x732d,0)],
    [(0,0,0,0),(0xc9e7,0xc85a,0xc858,0xd58c),(0xcd9b,0xb4d0,0xb29a,0xd954),(0xbf15,0x9a5c,0x9723,0xdd1f),(0xa8d9,0x82e2,0x7f98,0),(0x9625,0x6f2f,0x6bda,0)],
    [(0,0,0,0),(0xc46f,0xc2b5,0xc2a6,0xd142),(0xc888,0xa888,0xa5c0,0xd573),(0xb469,0x8fdb,0x8cb9,0),(0xa05c,0x7abb,0x778c,0)],
    [(0,0,0,0),(0xbfd0,0xb5d8,0xb4fb,0xcdd1),(0xc0aa,0x9d8d,0x9a94,0xd26b),(0xab3d,0x86f9,0x83f0,0),(0x9952,0x7422,0x710f,0)],
    [(0,0,0,0),(0xbc07,0xaa84,0xa90c,0xcb37),(0xb6cd,0x93eb,0x9109,0),(0xa38b,0x7faa,0x7cbc,0)],
    [(0,0,0,0),(0xb910,0xa0c6,0x9ec9,0xc972),(0xae6e,0x8be3,0x8919,0),(0x9d4a,0x79e5,0x7711,0)],
    [(0,0,0,0),(0xb6ec,0x9892,0x9626,0),(0xa786,0x856b,0x82ba,0)],
    [(0xaf8f,0xa4ad,0xa3d1,0),(0xb26d,0x91a1,0x8f13,0),(0xa20c,0x8078,0x7de1,0)],
    [(0xaea5,0x9d5d,0x9c09,0),(0xac4d,0x8bfc,0x8987,0)],
    [(0xae88,0x978a,0x95d0,0),(0xa79b,0x87da,0x857e,0)],
    [(0xaf37,0x932d,0x911f,0)],
    [(0xadf8,0x900e,0x8dea,0)]],?_⟩
  decide +kernel

lemma test34z4 : Willow.Trial 34 4 15 0 (Tundra.gate 34 4) := by
  refine ⟨0x278d0,0x11f1c,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x117c2,0xf733,0xf418,0),(0xf85e,0xd59d,0xd25b,0),(0xdd0d,0xb87e,0xb51f,0),(0xc59b,0x9f94,0x9c1f,0),(0xb1d7,0x8aa4,0x871f,0),(0xa19b,0x797a,0x75ea,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d04,0x10cad,0x10cad,0),(0x10de4,0xf1d4,0xef42,0x111ab),(0xf383,0xd1d3,0xceca,0),(0xd92f,0xb5d7,0xb2b4,0),(0xc2ac,0x9dfc,0x9ac5,0),(0xafcc,0x8a09,0x86c5,0),(0xa06b,0x79d2,0x7683,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1014e,0x100c9,0x100c9,0),(0x1029a,0xff08,0xfeb5,0),(0xffd2,0xdf9f,0xdcc1,0),(0xe402,0xc20d,0xbf13,0),(0xcc15,0xa8b2,0xa5a3,0),(0xb7dc,0x9352,0x9033,0),(0xa72e,0x81bc,0x7e91,0),(0x99eb,0x73c6,0x7094,0)],
    [(0,0,0,0),(0,0,0,0),(0xf5b6,0xf503,0xf502,0xfd02),(0xf76d,0xf6ba,0xf6ba,0xfebf),(0xf925,0xec76,0xeb57,0),(0xef8b,0xcf01,0xcc30,0),(0xd62d,0xb41e,0xb135,0),(0xc094,0x9d49,0x9a4f,0),(0xae94,0x8a4e,0x8748,0),(0xa00a,0x7b02,0x77f3,0)],
    [(0,0,0,0),(0xea3c,0xe959,0xe958,0xf335),(0xec5c,0xeb7a,0xeb79,0xf55d),(0xee7d,0xed9b,0xed9b,0xf786),(0xf09e,0xdbc1,0xd9f8,0),(0xe0f6,0xc041,0xbd80,0),(0xc9f6,0xa7f1,0xa51d,0),(0xb69e,0x938c,0x90aa,0),(0xa6ca,0x82e5,0x7ff9,0),(0x9a5a,0x75d4,0x72e1,0)],
    [(0,0,0,0),(0xe166,0xe054,0xe053,0xec09),(0xe3ef,0xe2dd,0xe2dc,0xee9c),(0xe678,0xe567,0xe566,0xf131),(0xe903,0xccd8,0xca80,0xf3c6),(0xd405,0xb34d,0xb09e,0),(0xbf50,0x9d78,0x9ab9,0),(0xae2c,0x8b6f,0x88a6,0),(0xa077,0x7d0a,0x7a39,0)],
    [(0,0,0,0),(0xd97a,0xd837,0xd836,0xe5c0),(0xdc6a,0xdb28,0xdb27,0xe8bd),(0xdf5a,0xd8ac,0xd820,0xebbd),(0xdec5,0xbf60,0xbcd6,0xeebe),(0xc8ac,0xa813,0xa578,0),(0xb633,0x94a4,0x91fd,0),(0xa735,0x84e6,0x8236,0),(0x9b94,0x78b6,0x75ff,0)],
    [(0,0,0,0),(0xd273,0xd0ff,0xd0fe,0xe055),(0xd5c8,0xd456,0xd454,0xe3bd),(0xd920,0xcad1,0xc9ac,0xe728),(0xd2b5,0xb362,0xb0ea,0),(0xbee0,0x9e85,0x9c00,0),(0xae94,0x8d69,0x8ada,0),(0xa1b1,0x7fe7,0x7d51,0)],
    [(0,0,0,0),(0xcc4b,0xcaa7,0xcaa5,0xdbc8),(0xd006,0xce64,0xce62,0xdf9b),(0xd3c4,0xbea7,0xbd02,0xe370),(0xc837,0xa915,0xa6b2,0),(0xb698,0x9696,0x9427,0),(0xa86d,0x87bd,0x8547,0),(0x9d9b,0x7c6a,0x79ee,0)],
    [(0,0,0,0),(0xc701,0xc52c,0xc52a,0xd816),(0xcb21,0xc94e,0xc94c,0xdc53),(0xcf44,0xb41f,0xb211,0xe094),(0xbf42,0xa06e,0x9e20,0),(0xafcb,0x903a,0x8de3,0),(0xa3b7,0x8397,0x813a,0)],
    [(0,0,0,0),(0xc290,0xc08b,0xc088,0xd53e),(0xc715,0xbeaf,0xbe0f,0xd9e6),(0xc896,0xaaf5,0xa8c7,0),(0xb7cd,0x9960,0x9728,0),(0xaa73,0x8b68,0x892a,0),(0xa06d,0x80f0,0x7ead,0)],
    [(0,0,0,0),(0xbef6,0xbcc1,0xbcbd,0xd33f),(0xc3e0,0xb51c,0xb40a,0xd852),(0xc075,0xa330,0xa117,0),(0xb1d0,0x93e0,0x91bf,0),(0xa689,0x8819,0x85f3,0)],
    [(0,0,0,0),(0xbc31,0xb9cc,0xb9c7,0xd218),(0xc180,0xad1a,0xaba9,0),(0xb9d1,0x9d00,0x9afc,0),(0xad45,0x8fe7,0x8ddd,0),(0xa40a,0x8647,0x8439,0)],
    [(0,0,0,0),(0xba3e,0xb719,0xb6e1,0xd1c9),(0xbff2,0xa69e,0xa4e1,0),(0xb4a3,0x985a,0x966d,0),(0xaa28,0x8d6d,0x8b7b,0)],
    [(0,0,0,0),(0xb91d,0xb000,0xaf62,0),(0xbca5,0xa175,0x9fa3,0),(0xb0e6,0x9537,0x9360,0),(0xa875,0x8c6e,0x8a93,0)],
    [(0,0,0,0),(0xb8cc,0xaa68,0xa976,0),(0xb845,0x9da7,0x9beb,0),(0xae95,0x9392,0x91d2,0)],
    [(0,0,0,0),(0xb94a,0xa64c,0xa515,0),(0xb555,0x9b59,0x99b3,0),(0xadae,0x9365,0x91bc,0)],
    [(0xb352,0xaf24,0xaee1,0),(0xba98,0xa3a4,0xa237,0),(0xb3d0,0x9a87,0x98f7,0)],
    [(0xb506,0xabe5,0xab57,0),(0xba93,0xa24d,0xa0d4,0),(0xb3b5,0x9b2d,0x99b2,0)],
    [(0xb789,0xaa1a,0xa94d,0),(0xb9db,0xa24e,0xa0ea,0)],
    [(0xbadb,0xa9bd,0xa8c0,0),(0xba8e,0xa3c6,0xa277,0)],
    [(0xbefe,0xaacd,0xa9ac,0)],
    [(0xc23a,0xad32,0xac0c,0)]],?_⟩
  decide +kernel

lemma test33z1 : Willow.Trial 33 1 3 0 (Tundra.gate 33 1) := by
  refine ⟨0x278d0,0x12818,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b32,0xec9d,0xe64d,0),(0xebfc,0xb8ae,0xb1ed,0),(0xc1ba,0x8a90,0x837f,0)],
    [],
    [(0,0,0,0),(0x1123c,0x111f6,0x111f6,0),(0x11327,0xeaef,0xe5a3,0),(0xeae2,0xb912,0xb2b1,0),(0xc195,0x8c1e,0x8574,0)],
    [(0x10453,0x103e9,0x103e9,0),(0x105af,0x10134,0x1009c,0),(0x100e3,0xd1e8,0xcbe5,0),(0xd5ab,0xa2c3,0x9c6b,0),(0xaf23,0x7908,0x7275,0)],
    [(0xf85b,0xf7ce,0xf7cd,0),(0xfa27,0xe80a,0xe5b8,0xfc91),(0xeaae,0xba6f,0xb46d,0),(0xc24d,0x8e9b,0x8855,0)],
    [(0xed64,0xecb3,0xecb3,0),(0xef9f,0xd10c,0xcd3d,0xf28d),(0xd65f,0xa52d,0x9f36,0xf4ce),(0xb0b9,0x7c7f,0x7651,0)],
    [(0xe369,0xe294,0xe294,0),(0xe611,0xbc1f,0xb70b,0xe97d),(0xc3e3,0x9205,0x8c21,0xec2d)],
    [(0xda63,0xd0b1,0xcf84,0),(0xd7f3,0xa887,0xa2ef,0),(0xb329,0x80de,0x7b13,0)],
    [(0xd24e,0xbcea,0xba63,0),(0xc656,0x9659,0x90d5,0)],
    [(0xcb25,0xab10,0xa760,0),(0xb674,0x8623,0x80b8,0)],
    [(0xc4e5,0x9b0f,0x9661,0)],
    [(0xba9a,0x8c4d,0x8740,0)]],?_⟩
  decide +kernel

lemma test33z2 : Willow.Trial 33 2 4 0 (Tundra.gate 33 2) := by
  refine ⟨0x278d0,0x12174,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11705,0xec8b,0xe754,0),(0xecfc,0xbeb9,0xb930,0),(0xc7aa,0x964f,0x908a,0),(0xa6c4,0x72e3,0x6cf5,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10d58,0x10d07,0x10d07,0),(0x10e44,0xe98c,0xe52e,0),(0xea94,0xbdaa,0xb874,0),(0xc641,0x9670,0x9104,0),(0xa64b,0x741d,0x6e8b,0)],
    [(0,0,0,0),(0x10016,0xff9a,0xff9a,0x1033f),(0x10173,0xfcd3,0xfc46,0),(0xfd58,0xd2c3,0xcdd8,0),(0xd73d,0xa98e,0xa465,0),(0xb59a,0x8561,0x800d,0),(0x982b,0x65e3,0x6071,0)],
    [(0,0,0,0),(0xf4c5,0xf41f,0xf41f,0xf8e4),(0xf694,0xe5cf,0xe3df,0xfab6),(0xe914,0xbd97,0xb8b4,0),(0xc5b9,0x9784,0x926f,0),(0xa6ac,0x7640,0x7109,0)],
    [(0,0,0,0),(0xea76,0xe9a4,0xe9a3,0xef81),(0xecb3,0xd0e4,0xcdc7,0xf1c4),(0xd6ad,0xaa8c,0xa5b7,0),(0xb5f7,0x8775,0x8279,0),(0x9968,0x68f8,0x63e0,0)],
    [(0,0,0,0),(0xe120,0xe024,0xe023,0xe711),(0xe3cc,0xbdfc,0xb9dd,0xe9c5),(0xc611,0x9987,0x94c7,0),(0xa7e8,0x794a,0x746a,0)],
    [(0,0,0,0),(0xd8c1,0xcfa7,0xceaa,0xdf91),(0xd6ff,0xac7c,0xa7fa,0xe2b4),(0xb730,0x8a72,0x85cb,0),(0x9b7d,0x6cf0,0x682f,0)],
    [(0,0,0,0),(0xd152,0xbde2,0xbbd4,0xd8fd),(0xc747,0x9c76,0x980a,0xdc90),(0xa9fd,0x7d39,0x78ae,0)],
    [(0,0,0,0),(0xcacf,0xadfd,0xab06,0xd353),(0xb945,0x8e57,0x8a03,0xd755),(0x9e69,0x71c8,0x6d5c,0)],
    [(0,0,0,0),(0xc535,0x9fe6,0x9c29,0xce90),(0xaceb,0x820b,0x7dd3,0)],
    [(0,0,0,0),(0xbc36,0x9321,0x8f1e,0),(0xa22d,0x7781,0x7367,0)],
    [(0xb786,0xa30f,0xa112,0),(0xb0b3,0x87bf,0x83d8,0)],
    [(0xb42a,0x97b3,0x9501,0),(0xa6ca,0x7e19,0x7a4f,0)],
    [(0xb1ac,0x8dff,0x8ab4,0)],
    [(0xac40,0x8591,0x8214,0)]],?_⟩
  decide +kernel

lemma test33z3 : Willow.Trial 33 3 7 0 (Tundra.gate 33 3) := by
  refine ⟨0x278d0,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x116ab,0xf0c9,0xec9d,0),(0xf1c9,0xc8ef,0xc488,0),(0xd168,0xa620,0xa18e,0),(0xb546,0x8804,0x8353,0),(0x9d27,0x6e4f,0x6988,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10c39,0x10be1,0x10be1,0),(0x10d26,0xec6f,0xe8f6,0),(0xee03,0xc664,0xc245,0),(0xceab,0xa4cb,0xa085,0),(0xb381,0x87cd,0x836c,0),(0x9c4e,0x6f23,0x6aae,0)],
    [(0,0,0,0),(0,0,0,0),(0xff94,0xff0e,0xff0d,0),(0x100f4,0xfcb3,0xfc40,0),(0xfd88,0xd7d1,0xd3ed,0),(0xdc85,0xb467,0xb059,0),(0xbfc9,0x95b7,0x9189,0),(0xa719,0x7b72,0x772e,0),(0x9240,0x6558,0x6104,0)],
    [(0,0,0,0),(0xf311,0xf25c,0xf25b,0xf8fb),(0xf4e2,0xf42d,0xf42d,0xfad1),(0xf6b4,0xe7c3,0xe63b,0),(0xeb2b,0xc4db,0xc104,0),(0xccd3,0xa46d,0xa072,0),(0xb29c,0x8885,0x8471,0),(0x9c50,0x70de,0x6cb8,0)],
    [(0,0,0,0),(0xe8f0,0xe80b,0xe80b,0xf035),(0xeb31,0xea4c,0xea4c,0xf27d),(0xed73,0xd4dd,0xd26b,0xf4c6),(0xdaa2,0xb3f4,0xb02e,0),(0xbedd,0x965e,0x927b,0),(0xa716,0x7d22,0x792b,0),(0x931d,0x6800,0x63fb,0)],
    [(0,0,0,0),(0xdfcc,0xdeb6,0xdeb5,0xe864),(0xe27b,0xe166,0xe165,0xeb1d),(0xe52b,0xc3ec,0xc0b5,0xedd8),(0xcbde,0xa502,0xa151,0),(0xb295,0x8a28,0x865f,0),(0x9d2c,0x737e,0x6fa5,0)],
    [(0,0,0,0),(0xd79e,0xd658,0xd657,0xe182),(0xdaba,0xd2ab,0xd1e5,0xe4ac),(0xd9a5,0xb476,0xb0f7,0xe7d8),(0xbed0,0x97f3,0x945a,0),(0xa7ef,0x7fb8,0x7c0c,0),(0x94d2,0x6b8a,0x67d1,0)],
    [(0,0,0,0),(0xd062,0xceeb,0xceea,0xdb8e),(0xd3ea,0xc2db,0xc143,0xdf28),(0xcbcc,0xa688,0xa31e,0xe2c5),(0xb36a,0x8cb3,0x8934,0),(0x9edf,0x7700,0x7372,0)],
    [(0,0,0,0),(0xca13,0xc86c,0xc86a,0xd683),(0xce07,0xb4e0,0xb298,0xda8e),(0xbfa2,0x9a72,0x9720,0),(0xa9a1,0x8332,0x7fcf,0),(0x975e,0x6ff2,0x6c84,0)],
    [(0,0,0,0),(0xc4ae,0xc2d7,0xc2ca,0xd262),(0xc90d,0xa8aa,0xa5ce,0xd6dc),(0xb51c,0x9024,0x8cec,0),(0xa16c,0x7b63,0x781d,0)],
    [(0,0,0,0),(0xc02f,0xb607,0xb524,0xcf26),(0xc152,0x9dd9,0x9acc,0xd412),(0xac2e,0x878f,0x8472,0),(0x9ac1,0x753a,0x7212,0)],
    [(0,0,0,0),(0xbc94,0xaad6,0xa953,0xccd0),(0xb7a9,0x9479,0x9186,0),(0xa4d1,0x80a6,0x7da6,0)],
    [(0,0,0,0),(0xb9d9,0xa153,0x9f4a,0),(0xaf96,0x8ccd,0x89f4,0),(0x9efd,0x7b5f,0x787c,0)],
    [(0,0,0,0),(0xb7fe,0x9973,0x96fb,0),(0xa910,0x86c8,0x840b,0)],
    [(0xb091,0xa58b,0xa4aa,0),(0xb3d8,0x92ec,0x9054,0),(0xa411,0x8261,0x7fc0,0)],
    [(0xb004,0x9e9e,0x9d43,0),(0xae29,0x8dc9,0x8b4c,0)],
    [(0xb052,0x9944,0x9785,0),(0xaa00,0x8a42,0x87e0,0)],
    [(0xb17a,0x9578,0x9366,0)],
    [(0xb0cb,0x9301,0x90db,0)]],?_⟩
  decide +kernel

lemma test33z4 : Willow.Trial 33 4 16 0 (Tundra.gate 33 4) := by
  refine ⟨0x278d0,0x121d8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a3b,0xf953,0xf61f,0),(0xfa82,0xd756,0xd3f9,0),(0xdf1e,0xba19,0xb69e,0),(0xc7d4,0xa153,0x9dc1,0),(0xb473,0x8cc5,0x8922,0),(0xa4d0,0x7c39,0x788a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10ef6,0x10e99,0x10e99,0),(0x10fe5,0xf392,0xf0ed,0x113f1),(0xf54f,0xd344,0xd025,0),(0xdafa,0xb73f,0xb404,0),(0xc4b0,0x9f9a,0x9c4c,0),(0xb243,0x8c1b,0x88be,0),(0xa38a,0x7c91,0x792a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x102e6,0x10259,0x10258,0),(0x10449,0x100c9,0x10076,0),(0x1018d,0xe10c,0xde1b,0),(0xe5a5,0xc35a,0xc04b,0),(0xcddd,0xaa1f,0xa6fa,0),(0xba01,0x951d,0x91e8,0),(0xa9e8,0x8420,0x80e0,0),(0x9d6f,0x76fc,0x73b4,0)],
    [(0,0,0,0),(0,0,0,0),(0xf6f6,0xf637,0xf637,0xfec7),(0xf8cc,0xf80d,0xf80d,0),(0xfaa2,0xedde,0xecba,0),(0xf111,0xd03d,0xcd5a,0),(0xd7c2,0xb564,0xb268,0),(0xc272,0x9ed8,0x9bcb,0),(0xb0f3,0x8c61,0x8948,0),(0xa321,0x7dd3,0x7ab0,0)],
    [(0,0,0,0),(0xeb27,0xea35,0xea35,0xf4c2),(0xed6c,0xec7b,0xec7b,0xf710),(0xefb3,0xeec2,0xeec2,0xf95f),(0xf1fa,0xdcf2,0xdb1e,0),(0xe262,0xc16b,0xbe99,0),(0xcb97,0xa94e,0xa669,0),(0xb8ad,0x9558,0x9265,0),(0xa97c,0x855a,0x825d,0),(0x9de4,0x792a,0x7626,0)],
    [(0,0,0,0),(0xe22b,0xe106,0xe105,0xed8c),(0xe4df,0xe3bc,0xe3bb,0xf04d),(0xe795,0xe672,0xe671,0xf30f),(0xea4d,0xcdef,0xcb8a,0),(0xd573,0xb482,0xb1c5,0),(0xc117,0x9f07,0x9c3a,0),(0xb083,0x8d93,0x8abb,0),(0xa394,0x7ffb,0x7d1b,0)],
    [(0,0,0,0),(0xda28,0xd8cf,0xd8ce,0xe748),(0xdd4a,0xdbf3,0xdbf1,0xea7b),(0xe06e,0xd9b4,0xd924,0xedb0),(0xe00a,0xc078,0xbde2,0),(0xca36,0xa970,0xa6c9,0),(0xb839,0x9680,0x93cc,0),(0xa9ed,0x877b,0x84be,0),(0x9f34,0x7c3b,0x7979,0)],
    [(0,0,0,0),(0xd318,0xd18c,0xd18a,0xe1f2),(0xd6a7,0xd51c,0xd51b,0xe597),(0xda39,0xcbd1,0xcaa7,0xe93e),(0xd40b,0xb496,0xb214,0),(0xc09f,0xa024,0x9d95,0),(0xb0f1,0x8fac,0x8d13,0),(0xa4e2,0x8306,0x8066,0)],
    [(0,0,0,0),(0xccf7,0xcb37,0xcb35,0xdd88),(0xd0f2,0xcf35,0xcf32,0xe19f),(0xd4f1,0xbfbb,0xbe10,0xe5b9),(0xc9b8,0xaa81,0xa816,0),(0xb8a4,0x9891,0x961b,0),(0xab39,0x8a81,0x8802,0),(0xa15d,0x802d,0x7daa,0)],
    [(0,0,0,0),(0xc7c1,0xc5ce,0xc5cb,0xda09),(0xcc29,0xca38,0xca35,0xde92),(0xd094,0xb561,0xb34e,0xe31f),(0xc107,0xa22c,0x9fd8,0),(0xb23c,0x92ac,0x904f,0),(0xa70b,0x86f4,0x8491,0)],
    [(0,0,0,0),(0xc373,0xc14c,0xc149,0xd772),(0xc847,0xbfd1,0xbf2f,0xdc6d),(0xca1d,0xac7f,0xaa4d,0),(0xb9ed,0x9b89,0x994d,0),(0xad62,0x8e69,0x8c26,0),(0xa460,0x8500,0x82b8,0)],
    [(0,0,0,0),(0xc00b,0xbdb0,0xbdac,0xd5c3),(0xc54a,0xb67d,0xb569,0xdb32),(0xc24e,0xa51c,0xa301,0),(0xb464,0x968f,0x946c,0),(0xaa0e,0x8bc2,0x899a,0)],
    [(0,0,0,0),(0xbd84,0xbaf7,0xbaf2,0xd4fb),(0xc330,0xaed2,0xad60,0),(0xbc14,0x9f66,0x9d62,0),(0xb065,0x9333,0x9129,0),(0xa83d,0x8ab1,0x88a3,0)],
    [(0,0,0,0),(0xbbdf,0xb8a9,0xb870,0xd51b),(0xc1f7,0xa8c6,0xa70a,0),(0xb768,0x9b54,0x9968,0),(0xadec,0x9170,0x8f80,0)],
    [(0,0,0,0),(0xbb18,0xb1f7,0xb158,0),(0xbf19,0xa426,0xa258,0),(0xb445,0x98de,0x970a,0),(0xacf5,0x9141,0x8f6a,0)],
    [(0,0,0,0),(0xbb30,0xacde,0xabed,0),(0xbb49,0xa0fa,0x9f43,0),(0xb2a6,0x97fe,0x9642,0)],
    [(0,0,0,0),(0xbc26,0xa959,0xa826,0),(0xb901,0x9f68,0x9dc8,0),(0xb28a,0x98b0,0x970d,0)],
    [(0xb632,0xb1f8,0xb1b4,0),(0xbdf9,0xa761,0xa5fa,0),(0xb83d,0x9f6a,0x9de1,0)],
    [(0xb872,0xaf5f,0xaed2,0),(0xbe9b,0xa6d2,0xa562,0),(0xb8fc,0xa0fd,0x9f8c,0)],
    [(0xbb8f,0xae51,0xad89,0),(0xbeb3,0xa7b6,0xa65c,0)],
    [(0xbf8b,0xaecb,0xadd5,0),(0xc04f,0xaa2b,0xa8e7,0)],
    [(0xc465,0xb0ca,0xafb3,0)],
    [(0xc884,0xb439,0xb320,0)]],?_⟩
  decide +kernel

lemma test32z1 : Willow.Trial 32 1 3 0 (Tundra.gate 32 1) := by
  refine ⟨0x278d0,0x12a70,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ccc,0xecf4,0xe642,0),(0xec41,0xb768,0xb03b,0),(0xc0ff,0x8815,0x8091,0)],
    [],
    [(0,0,0,0),(0x11372,0x11328,0x11327,0),(0x1146d,0xeb26,0xe58a,0),(0xeb15,0xb7d1,0xb10e,0),(0xc0d8,0x89bf,0x82ac,0)],
    [(0x1050f,0x1049e,0x1049e,0),(0x10683,0x101fd,0x1015f,0),(0x101a3,0xd15f,0xcb02,0),(0xd55c,0xa0f7,0x9a3e,0),(0xae12,0x7654,0x6f5c,0)],
    [(0xf8bf,0xf829,0xf828,0),(0xfaab,0xe812,0xe59d,0xfd41),(0xeadd,0xb947,0xb2eb,0),(0xc19d,0x8c69,0x85c5,0)],
    [(0xed83,0xecc6,0xecc6,0),(0xefe5,0xd07a,0xcc73,0xf307),(0xd61d,0xa38c,0x9d3e,0xf570),(0xafc4,0x7a0a,0x7381,0)],
    [(0xe352,0xe270,0xe26f,0),(0xe629,0xbb17,0xb5b9,0xe9d2),(0xc34e,0x9010,0x89d7,0xecb1)],
    [(0xda28,0xd023,0xcee3,0),(0xd7cd,0xa721,0xa13b,0),(0xb25f,0x7eb6,0x789a,0)],
    [(0xd1fe,0xbbfb,0xb94f,0),(0xc5eb,0x94b1,0x8ee1,0)],
    [(0xcad1,0xa9e0,0xa5fd,0),(0xb5e2,0x8458,0x7ea5,0)],
    [(0xc49b,0x99bd,0x94d2,0)],
    [(0xba50,0x8aef,0x85a3,0)]],?_⟩
  decide +kernel

lemma test32z2 : Willow.Trial 32 2 4 0 (Tundra.gate 32 2) := by
  refine ⟨0x278d0,0x12368,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118b7,0xed3e,0xe7c0,0),(0xedaf,0xbe3b,0xb864,0),(0xc7ad,0x94fd,0x8ee5,0),(0xa65e,0x7110,0x6acd,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10e98,0x10e41,0x10e41,0),(0x10f94,0xea07,0xe570,0),(0xeb1c,0xbd17,0xb79b,0),(0xc62c,0x9520,0x8f6a,0),(0xa5dc,0x7260,0x6c82,0)],
    [(0,0,0,0),(0x100e5,0x10061,0x10061,0x10448),(0x1025b,0xfdb1,0xfd1f,0),(0xfe37,0xd2a6,0xcd7b,0),(0xd762,0xa894,0xa327,0),(0xb54e,0x83de,0x7e43,0),(0x97ae,0x6421,0x5e66,0)],
    [(0,0,0,0),(0xf547,0xf495,0xf495,0xf9b0),(0xf735,0xe60f,0xe408,0xfba3),(0xe981,0xbd02,0xb7e0,0),(0xc59a,0x9647,0x90f1,0),(0xa645,0x74aa,0x6f2e,0)],
    [(0,0,0,0),(0xeabb,0xe9dc,0xe9db,0xf021),(0xed20,0xd0ad,0xcd68,0xf28d),(0xd6c8,0xa9a3,0xa492,0),(0xb5b1,0x8617,0x80dc,0),(0x9901,0x676d,0x6215,0)],
    [(0,0,0,0),(0xe13c,0xe02d,0xe02c,0xe796),(0xe416,0xbd70,0xb91f,0xea7a),(0xc5f8,0x986e,0x9374,0),(0xa796,0x77e9,0x72ce,0)],
    [(0,0,0,0),(0xd8c2,0xcf67,0xce5c,0xe00b),(0xd71f,0xabb6,0xa6ff,0xe367),(0xb6ff,0x8949,0x846b,0),(0x9b3a,0x6baa,0x66b2,0)],
    [(0,0,0,0),(0xd149,0xbd62,0xbb3a,0xd97d),(0xc743,0x9b91,0x96f2,0xdd4f),(0xa9cf,0x7c1e,0x7760,0)],
    [(0,0,0,0),(0xcacc,0xad5c,0xaa43,0xd3e7),(0xb939,0x8d73,0x88f0,0xd830),(0x9e5a,0x70d9,0x6c3d,0)],
    [(0,0,0,0),(0xc546,0x9f41,0x9b5d,0xcf49),(0xacf1,0x8145,0x7ce1,0)],
    [(0,0,0,0),(0xbc5d,0x9292,0x8e67,0),(0xa25f,0x76f6,0x72b4,0)],
    [(0xb793,0xa2b1,0xa09f,0),(0xb0fb,0x875e,0x8352,0)],
    [(0xb472,0x977f,0x94b3,0),(0xa74c,0x7e02,0x7a17,0)],
    [(0xb23d,0x8e10,0x8aa8,0)],
    [(0xad23,0x85fe,0x8266,0)]],?_⟩
  decide +kernel

lemma test32z3 : Willow.Trial 32 3 8 0 (Tundra.gate 32 3) := by
  refine ⟨0x278d0,0x121d8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118bd,0xf22d,0xedd3,0),(0xf332,0xc98a,0xc4f1,0),(0xd275,0xa649,0xa181,0),(0xb639,0x8807,0x831e,0),(0x9e40,0x6e70,0x6971,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10dc8,0x10d6a,0x10d6a,0),(0x10ec6,0xed82,0xe9e5,0),(0xef28,0xc6ce,0xc283,0),(0xcf85,0xa4d9,0xa065,0),(0xb454,0x87ca,0x8338,0),(0x9d58,0x6f51,0x6aab,0)],
    [(0,0,0,0),(0,0,0,0),(0x100bb,0x1002c,0x1002b,0),(0x10234,0xfdf7,0xfd82,0),(0xfecb,0xd86f,0xd464,0),(0xdd64,0xb48e,0xb055,0),(0xc089,0x95b2,0x9158,0),(0xa7f9,0x7b88,0x7716,0),(0x937c,0x65c9,0x6147,0)],
    [(0,0,0,0),(0xf3d3,0xf311,0xf311,0xfa2a),(0xf5c5,0xf504,0xf503,0xfc21),(0xf7b8,0xe88c,0xe6f5,0),(0xec1b,0xc527,0xc12a,0),(0xcd8b,0xa472,0xa050,0),(0xb35e,0x888c,0x8450,0),(0x9d59,0x712a,0x6cdb,0)],
    [(0,0,0,0),(0xe979,0xe884,0xe883,0xf142),(0xebe2,0xeaed,0xeaed,0xf3b4),(0xee4c,0xd54f,0xd2c5,0xf626),(0xdb5f,0xb410,0xb026,0),(0xbf8c,0x9663,0x925c,0),(0xa7f6,0x7d54,0x7937,0),(0x9469,0x689f,0x6474,0)],
    [(0,0,0,0),(0xe02b,0xdf03,0xdf02,0xe95f),(0xe30a,0xe1e3,0xe1e1,0xec4a),(0xe5ea,0xc429,0xc0d5,0xef37),(0xcc86,0xa511,0xa13f,0),(0xb356,0x8a4b,0x8661,0),(0x9e43,0x73f7,0x6ffc,0)],
    [(0,0,0,0),(0xd7e5,0xd689,0xd688,0xe27d),(0xdb39,0xd303,0xd235,0xe5e1),(0xda51,0xb49b,0xb0fd,0xe946),(0xbf7e,0x9813,0x945b,0),(0xa8dd,0x8017,0x7c4c,0),(0x963c,0x6c67,0x688e,0)],
    [(0,0,0,0),(0xd0a2,0xcf12,0xcf10,0xdc98),(0xd469,0xc313,0xc16d,0xe074),(0xcc71,0xa6b1,0xa32b,0xe453),(0xb43a,0x8d03,0x8968,0),(0xa015,0x77b7,0x740d,0)],
    [(0,0,0,0),(0xca5b,0xc898,0xc895,0xd7ae),(0xce95,0xb517,0xb2bc,0xdc02),(0xc05e,0x9abe,0x9753,0),(0xaaae,0x83ce,0x8052,0),(0x98f5,0x711d,0x6d95,0)],
    [(0,0,0,0),(0xc50e,0xc317,0xc30f,0xd3bc),(0xc9bb,0xa8fc,0xa60c,0xd889),(0xb609,0x90b0,0x8d62,0),(0xa2cf,0x7c67,0x790b,0)],
    [(0,0,0,0),(0xc0b7,0xb661,0xb576,0xd0c0),(0xc22c,0x9e61,0x9b41,0),(0xad68,0x8878,0x8548,0),(0x9c94,0x76c1,0x7386,0)],
    [(0,0,0,0),(0xbd52,0xab5e,0xa9d1,0xceba),(0xb8c4,0x9552,0x924e,0),(0xa670,0x8207,0x7ef6,0)],
    [(0,0,0,0),(0xbadd,0xa224,0xa010,0),(0xb10c,0x8e12,0x8b2b,0),(0xa11b,0x7d52,0x7a61,0)],
    [(0,0,0,0),(0xb957,0x9aa7,0x9824,0),(0xaafb,0x8895,0x85cc,0)],
    [(0xb1db,0xa6b5,0xa5cf,0),(0xb59a,0x949c,0x91fc,0),(0xa68a,0x84d1,0x8227,0)],
    [(0xb1b8,0xa03c,0x9edc,0),(0xb06f,0x9011,0x8d8e,0)],
    [(0xb280,0x9b70,0x99ac,0),(0xace3,0x8d3c,0x8ad6,0)],
    [(0xb432,0x984b,0x9637,0)],
    [(0xb428,0x9696,0x9471,0)]],?_⟩
  decide +kernel

lemma test32z4 : Willow.Trial 32 4 15 12 (Tundra.gate 32 4) := by
  refine ⟨0x278d0,0x12494,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11cf9,0xfbbd,0xf871,0x12a69),(0xfcf1,0xd960,0xd5e9,0x12a69),(0xe186,0xbc13,0xb87b,0x12a69),(0xca79,0xa385,0x9fd5,0x12a69),(0xb793,0x8f73,0x8bb3,0x12a69),(0xa8a9,0x7fa6,0x7bd9,0)]],?_⟩
  decide +kernel

lemma test31z1 : Willow.Trial 31 1 3 0 (Tundra.gate 31 1) := by
  refine ⟨0x278d0,0x12c64,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11e85,0xed58,0xe63c,0),(0xec92,0xb615,0xae71,0),(0xc045,0x857f,0x7d7e,0)],
    [],
    [(0,0,0,0),(0x114be,0x1146e,0x1146e,0),(0x115cb,0xeb66,0xe574,0),(0xeb50,0xb685,0xaf56,0),(0xc01b,0x8749,0x7fc4,0)],
    [(0x105d8,0x1055f,0x1055f,0),(0x10767,0x102d7,0x10233,0x1098d),(0x10273,0xd0d5,0xca16,0),(0xd512,0x9f1a,0x97f7,0),(0xad01,0x7389,0x6c23,0)],
    [(0xf92c,0xf88b,0xf88a,0),(0xfb3b,0xe820,0xe585,0xfe01),(0xeb14,0xb815,0xb158,0),(0xc0ef,0x8a24,0x8319,0)],
    [(0xeda7,0xecdd,0xecdc,0),(0xf034,0xcfe6,0xcba1,0xf390),(0xd5e0,0xa1de,0x9b31,0),(0xaed2,0x7783,0x7097,0)],
    [(0xe340,0xe24d,0xe24c,0),(0xe649,0xba09,0xb45d,0xea35),(0xc2be,0x8e0e,0x8779,0)],
    [(0xd9f1,0xcf94,0xce3f,0),(0xd7ae,0xa5b5,0x9f7b,0),(0xb19b,0x7c85,0x7611,0)],
    [(0xd1b5,0xbb09,0xb836,0),(0xc58a,0x9304,0x8ce4,0)],
    [(0xca86,0xa8b0,0xa497,0),(0xb55e,0x828f,0x7c8f,0)],
    [(0xc45f,0x9870,0x9344,0)],
    [(0xba1c,0x899e,0x840f,0)]],?_⟩
  decide +kernel

lemma test31z2 : Willow.Trial 31 2 4 0 (Tundra.gate 31 2) := by
  refine ⟨0x278d0,0x1255c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a8f,0xee0e,0xe843,0),(0xee7e,0xbdcb,0xb79f,0),(0xc7c9,0x93b4,0x8d43,0),(0xa615,0x6f4a,0x68aa,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10ff3,0x10f96,0x10f95,0),(0x11101,0xea98,0xe5c4,0),(0xebbb,0xbc8f,0xb6c7,0),(0xc62c,0x93d9,0x8dd4,0),(0xa58b,0x70b2,0x6a82,0)],
    [(0,0,0,0),(0x101c7,0x1013a,0x1013a,0x1056a),(0x10359,0xfea7,0xfe10,0),(0xff2d,0xd297,0xcd27,0),(0xd79c,0xa7a3,0xa1ed,0),(0xb519,0x8266,0x7c7f,0),(0x9754,0x6275,0x5c6d,0)],
    [(0,0,0,0),(0xf5d8,0xf51a,0xf519,0xfa94),(0xf7ea,0xe660,0xe43e,0xfcab),(0xea02,0xbc76,0xb712,0),(0xc590,0x9515,0x8f78,0),(0xa5fb,0x7326,0x6d62,0)],
    [(0,0,0,0),(0xeb0e,0xea1f,0xea1e,0xf0d9),(0xed9f,0xd082,0xcd13,0xf372),(0xd6f6,0xa8c5,0xa374,0),(0xb584,0x84c8,0x7f4a,0),(0x98bf,0x65fd,0x6061,0)],
    [(0,0,0,0),(0xe163,0xe042,0xe041,0xe834),(0xe472,0xbcef,0xb869,0xeb4e),(0xc5f5,0x9763,0x922d,0),(0xa764,0x76a1,0x7147,0)],
    [(0,0,0,0),(0xd8d1,0xcf32,0xce19,0xe0a1),(0xd754,0xaafd,0xa60f,0xe43b),(0xb6ea,0x8835,0x831e,0),(0x9b21,0x6a89,0x6556,0)],
    [(0,0,0,0),(0xd150,0xbcef,0xbaad,0xda1c),(0xc758,0x9ac0,0x95ed,0xde36),(0xa9c6,0x7b23,0x762f,0)],
    [(0,0,0,0),(0xcade,0xaccd,0xa991,0xd4a2),(0xb94c,0x8cab,0x87f7,0),(0x9e78,0x7016,0x6b48,0)],
    [(0,0,0,0),(0xc574,0x9eb7,0x9aaa,0xd030),(0xad20,0x80a8,0x7c17,0)],
    [(0,0,0,0),(0xbca9,0x9228,0x8dd4,0),(0xa2c7,0x76a3,0x7237,0)],
    [(0xb7c5,0xa277,0xa04f,0),(0xb174,0x8730,0x82ff,0)],
    [(0xb4e8,0x977b,0x9496,0),(0xa80e,0x7e30,0x7a22,0)],
    [(0xb308,0x8e60,0x8add,0)],
    [(0xae4e,0x86bd,0x830a,0)]],?_⟩
  decide +kernel

lemma test31z3 : Willow.Trial 31 3 7 0 (Tundra.gate 31 3) := by
  refine ⟨0x278d0,0x12430,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b04,0xf3c6,0xef3b,0),(0xf4d0,0xca58,0xc589,0),(0xd3bb,0xa6a8,0xa1a8,0),(0xb774,0x884d,0x832a,0),(0x9fb4,0x6eeb,0x69b0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10f80,0x10f1b,0x10f1b,0),(0x11090,0xeec0,0xeafd,0),(0xf079,0xc763,0xc2ea,0),(0xd094,0xa51a,0xa075,0),(0xb56b,0x8809,0x8345,0),(0x9ebb,0x6fda,0x6b01,0)],
    [(0,0,0,0),(0,0,0,0),(0x10204,0x1016a,0x1016a,0),(0x10399,0xff63,0xfeec,0),(0x10036,0xd935,0xd501,0),(0xde71,0xb4e1,0xb07c,0),(0xc183,0x95e7,0x915f,0),(0xa927,0x7bec,0x774c,0),(0x9520,0x66a3,0x61f2,0)],
    [(0,0,0,0),(0xf4b0,0xf3e1,0xf3e0,0xfb80),(0xf6c6,0xf5f7,0xf5f7,0xfd9c),(0xf8dd,0xe978,0xe7d2,0),(0xed33,0xc59a,0xc176,0),(0xce75,0xa4aa,0xa05f,0),(0xb463,0x88d8,0x8471,0),(0x9ebc,0x71d3,0x6d58,0)],
    [(0,0,0,0),(0xea1a,0xe913,0xe912,0xf277),(0xecaf,0xebaa,0xeba9,0xf517),(0xef46,0xd5e4,0xd342,0xf7b7),(0xdc46,0xb458,0xb049,0),(0xc073,0x96a3,0x9276,0),(0xa923,0x7dd7,0x7994,0),(0x961d,0x69ac,0x6559,0)],
    [(0,0,0,0),(0xe0a3,0xdf66,0xdf65,0xea85),(0xe3b7,0xe27b,0xe279,0xeda7),(0xe6cd,0xc48b,0xc119,0xf0cb),(0xcd5c,0xa553,0xa15e,0),(0xb459,0x8ab5,0x86a8,0),(0x9fb6,0x74d2,0x70b3,0)],
    [(0,0,0,0),(0xd847,0xd6d2,0xd6d1,0xe3a7),(0xdbd8,0xd37c,0xd2a7,0xe74a),(0xdb23,0xb4eb,0xb12f,0xeaf0),(0xc063,0x9871,0x949a,0),(0xaa1a,0x80cc,0x7ce1,0),(0x9811,0x6db8,0x69c0,0)],
    [(0,0,0,0),(0xd0ff,0xcf53,0xcf51,0xddd8),(0xd50c,0xc371,0xc1bd,0xe1fc),(0xcd46,0xa70f,0xa36e,0),(0xb54d,0x8d9e,0x89e7,0),(0xa1a9,0x78d6,0x750f,0)],
    [(0,0,0,0),(0xcac6,0xc8e2,0xc8e0,0xd915),(0xcf4e,0xb57c,0xb30f,0xddbb),(0xc154,0x9b4c,0x97c9,0),(0xac0c,0x84c6,0x8132,0),(0x9afc,0x72c4,0x6f23,0)],
    [(0,0,0,0),(0xc598,0xc37d,0xc379,0xd55c),(0xca9a,0xa987,0xa684,0xda84),(0xb73e,0x918e,0x8e2b,0),(0xa495,0x7ddb,0x7a6a,0)],
    [(0,0,0,0),(0xc170,0xb6ef,0xb5fd,0xd2ac),(0xc342,0x9f31,0x9bff,0),(0xaef8,0x89c4,0x8682,0),(0x9ede,0x78ce,0x7581,0)],
    [(0,0,0,0),(0xbe4c,0xac26,0xaa8f,0xd103),(0xba2a,0x9684,0x9371,0),(0xa879,0x83e1,0x80c1,0)],
    [(0,0,0,0),(0xbc28,0xa345,0xa127,0),(0xb2df,0x8fc5,0x8cd2,0),(0xa3b9,0x7fd8,0x7cdb,0)],
    [(0,0,0,0),(0xbb04,0x9c3e,0x99b2,0),(0xad57,0x8ae6,0x8814,0)],
    [(0xb37a,0xa83b,0xa74f,0),(0xb7c0,0x96c6,0x941f,0),(0xa98c,0x87df,0x852f,0)],
    [(0xb3d3,0xa249,0xa0e5,0),(0xb330,0x92ec,0x9064,0)],
    [(0xb526,0x9e23,0x9c5d,0),(0xb05b,0x90e5,0x8e7d,0)],
    [(0xb775,0x9bbf,0x99ac,0)],
    [(0xb828,0x9aea,0x98c8,0)]],?_⟩
  decide +kernel

lemma test31z4 : Willow.Trial 31 4 14 12 (Tundra.gate 31 4) := by
  refine ⟨0x278d0,0x127b4,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12005,0xfe7f,0xfb1b,0x12da6),(0xffb7,0xdbcb,0xd838,0x12da6),(0xe456,0xbe7e,0xbac9,0x12da6),(0xcd9b,0xa640,0xa274,0x12da6),(0xbb50,0x92cb,0x8eed,0),(0xad44,0x83e4,0x7ffa,0)]],?_⟩
  decide +kernel

lemma test30z1 : Willow.Trial 30 1 3 0 (Tundra.gate 30 1) := by
  refine ⟨0x278d0,0x12ebc,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1205f,0xedcc,0xe63c,0),(0xecf1,0xb4b7,0xac90,0),(0xbf8e,0x82cd,0x7a42,0)],
    [],
    [(0,0,0,0),(0x11622,0x115cc,0x115cc,0),(0x11743,0xebb1,0xe561,0),(0xeb97,0xb52d,0xad88,0),(0xbf61,0x84ba,0x7cb8,0)],
    [(0x106b0,0x1062e,0x1062e,0),(0x1085c,0x103c5,0x1031a,0x10aad),(0x10354,0xd04a,0xc920,0),(0xd4cd,0x9d2a,0x9594,0),(0xabf3,0x70a6,0x68c8,0)],
    [(0xf9a2,0xf8f5,0xf8f5,0),(0xfbd8,0xe834,0xe571,0xfed4),(0xeb57,0xb6da,0xafb4,0),(0xc044,0x87cc,0x8051,0)],
    [(0xedd0,0xecf8,0xecf7,0),(0xf08d,0xcf50,0xcac9,0xf42a),(0xd5aa,0xa023,0x990f,0),(0xade5,0x74ec,0x6d95,0)],
    [(0xe332,0xe22e,0xe22d,0),(0xe675,0xb8f6,0xb2f4,0xeaab),(0xc236,0x8c01,0x8509,0)],
    [(0xd9c0,0xcf05,0xcd9a,0),(0xd79b,0xa444,0x9daf,0),(0xb0e3,0x7a4e,0x737b,0)],
    [(0xd174,0xba18,0xb719,0),(0xc536,0x9155,0x8ade,0)],
    [(0xca48,0xa783,0xa32f,0),(0xb4eb,0x80ca,0x7a77,0)],
    [(0xc436,0x972c,0x91ba,0)],
    [(0xba01,0x885f,0x8288,0)]],?_⟩
  decide +kernel

lemma test30z2 : Willow.Trial 30 2 4 0 (Tundra.gate 30 2) := by
  refine ⟨0x278d0,0x127b4,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11c92,0xeefe,0xe8e0,0),(0xef6d,0xbd6d,0xb6e5,0),(0xc804,0x9279,0x8ba7,0),(0xa5f1,0x6d97,0x6694,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1116c,0x11109,0x11109,0),(0x1128f,0xeb43,0xe62d,0),(0xec74,0xbc15,0xb5fc,0),(0xc648,0x92a0,0x8c45,0),(0xa55d,0x6f1a,0x6891,0)],
    [(0,0,0,0),(0x102c0,0x10229,0x10228,0),(0x1046f,0xffb9,0xff1d,0),(0x1003f,0xd29a,0xcce1,0),(0xd7ee,0xa6bf,0xa0ba,0),(0xb503,0x8101,0x7ac8,0),(0x9725,0x60e8,0x5a8d,0)],
    [(0,0,0,0),(0xf67b,0xf5af,0xf5ae,0xfb93),(0xf8b5,0xe6c4,0xe486,0xfdd3),(0xea9a,0xbbf9,0xb64d,0),(0xc5a1,0x93f3,0x8e0b,0),(0xa5d6,0x71bc,0x6bab,0)],
    [(0,0,0,0),(0xeb71,0xea70,0xea6f,0xf1ac),(0xee33,0xd066,0xccca,0xf477),(0xd73c,0xa7f6,0xa261,0),(0xb576,0x8390,0x7dcb,0),(0x98ac,0x64b4,0x5ecf,0)],
    [(0,0,0,0),(0xe19b,0xe064,0xe063,0xe8ef),(0xe4e3,0xbc7d,0xb7bf,0xec45),(0xc60c,0x966d,0x90f5,0),(0xa759,0x757a,0x6fdd,0)],
    [(0,0,0,0),(0xd8f1,0xcf0d,0xcde5,0xe158),(0xd7a0,0xaa58,0xa52f,0xe537),(0xb6f6,0x873f,0x81ea,0),(0x9b3a,0x6996,0x6424,0)],
    [(0,0,0,0),(0xd16e,0xbc8e,0xba30,0xdae3),(0xc789,0x9a09,0x94ff,0xdf4b),(0xa9e8,0x7a51,0x7524,0)],
    [(0,0,0,0),(0xcb0b,0xac57,0xa8f6,0xd58c),(0xb985,0x8c09,0x8722,0),(0x9ed0,0x6f8c,0x6a8a,0)],
    [(0,0,0,0),(0xc5c3,0x9e50,0x9a19,0xd150),(0xad81,0x803f,0x7b7f,0)],
    [(0xbbbf,0xaf2f,0xadd8,0),(0xbd21,0x91ee,0x8d70,0),(0xa370,0x7695,0x71fe,0)],
    [(0xb822,0xa269,0xa02b,0),(0xb226,0x8743,0x82eb,0)],
    [(0xb595,0x97b4,0x94b4,0),(0xa91a,0x7eb1,0x7a81,0)],
    [(0xb418,0x8eff,0x8b5f,0)],
    [(0xafd0,0x87df,0x8412,0)]],?_⟩
  decide +kernel

lemma test30z3 : Willow.Trial 30 3 7 0 (Tundra.gate 30 3) := by
  refine ⟨0x278d0,0x126ec,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11d89,0xf59d,0xf0df,0),(0xf6ab,0xcb61,0xc659,0),(0xd548,0xa74c,0xa210,0),(0xb905,0x88e9,0x8388,0),(0xa197,0x6fd3,0x6a59,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11166,0x110fa,0x110fa,0),(0x1128c,0xf030,0xec46,0),(0xf1fe,0xc82d,0xc384,0),(0xd1e2,0xa59b,0xa0c4,0),(0xb6d4,0x889c,0x83a4,0),(0xa08a,0x70d1,0x6bc2,0)],
    [(0,0,0,0),(0,0,0,0),(0x10374,0x102cf,0x102cf,0),(0x10527,0x100fe,0x10086,0),(0x101ce,0xda2a,0xd5cb,0),(0xdfb3,0xb56c,0xb0d9,0),(0xc2c3,0x9664,0x91ad,0),(0xaab2,0x7cb0,0x77df,0),(0x973f,0x67fe,0x631c,0)],
    [(0,0,0,0),(0xf5ad,0xf4ce,0xf4cd,0xfd04),(0xf7ec,0xf70d,0xf70c,0xff49),(0xfa2b,0xea8f,0xe8da,0),(0xee77,0xc63e,0xc1f0,0),(0xcf9a,0xa520,0xa0aa,0),(0xb5b7,0x8978,0x84e5,0),(0xa08a,0x72ed,0x6e46,0)],
    [(0,0,0,0),(0xead8,0xe9be,0xe9bd,0xf3db),(0xed9f,0xec87,0xec86,0xf6ae),(0xf069,0xd6a3,0xd3e8,0xf982),(0xdd5d,0xb4d5,0xb0a1,0),(0xc19d,0x972c,0x92d7,0),(0xaaad,0x7ebe,0x7a53,0),(0x984f,0x6b3f,0x66c4,0)],
    [(0,0,0,0),(0xe139,0xdfe4,0xdfe2,0xebdd),(0xe488,0xe334,0xe332,0xef3d),(0xe7d9,0xc51c,0xc18c,0xf29e),(0xce6b,0xa5d3,0xa1bc,0),(0xb5ac,0x8b77,0x8746,0),(0xa196,0x7624,0x71e1,0)],
    [(0,0,0,0),(0xd8c8,0xd738,0xd736,0xe508),(0xdc9d,0xd41e,0xd341,0xe8f3),(0xdc24,0xb571,0xb197,0),(0xc18c,0x991a,0x9524,0),(0xabb6,0x81ea,0x7ddf,0),(0x9a68,0x6f96,0x6b7e,0)],
    [(0,0,0,0),(0xd180,0xcfb4,0xcfb2,0xdf55),(0xd5da,0xc3fe,0xc23c,0xe3cc),(0xce52,0xa7ae,0xa3f3,0),(0xb6b2,0x8e95,0x8ac3,0),(0xa3ae,0x7a72,0x7690,0)],
    [(0,0,0,0),(0xcb5a,0xc953,0xc950,0xdac3),(0xd039,0xb61a,0xb39c,0xdfc5),(0xc28e,0x9c2a,0x9890,0),(0xadcd,0x862e,0x8282,0),(0x9d8b,0x7501,0x7148,0)],
    [(0,0,0,0),(0xc653,0xc410,0xc40c,0xd750),(0xcbb5,0xaa5a,0xa744,0),(0xb8c6,0x92cf,0x8f58,0),(0xa6d1,0x7fd6,0x7c50,0)],
    [(0,0,0,0),(0xc264,0xb7bb,0xb6c2,0xd4f8),(0xc4a1,0xa058,0x9d16,0),(0xb0f0,0x8b8a,0x8837,0),(0xa1b7,0x7b7e,0x7820,0)],
    [(0,0,0,0),(0xbf8c,0xad3d,0xab9d,0),(0xbbea,0x9822,0x9502,0),(0xab00,0x864d,0x8320,0)],
    [(0,0,0,0),(0xbdc8,0xa4c7,0xa2a0,0),(0xb521,0x91fc,0x8eff,0),(0xa6ef,0x830c,0x8005,0)],
    [(0,0,0,0),(0xbd15,0x9e4c,0x9bba,0),(0xb03b,0x8dd8,0x8aff,0)],
    [(0xb581,0xaa2d,0xa93f,0),(0xba60,0x9981,0x96d6,0),(0xad33,0x8bac,0x88f8,0)],
    [(0xb667,0xa4dd,0xa376,0),(0xb685,0x9675,0x93ec,0)],
    [(0xb85a,0xa177,0x9fb0,0),(0xb486,0x955d,0x92f7,0)],
    [(0xbb5c,0x9ff4,0x9de4,0)],
    [(0xbcea,0xa021,0x9e05,0)]],?_⟩
  decide +kernel

lemma test30z4 : Willow.Trial 30 4 13 12 (Tundra.gate 30 4) := by
  refine ⟨0x278d0,0x12b38,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1236e,0x101a9,0xfe2d,0x1313e),(0x102e5,0xdea8,0xdafb,0x1313e),(0xe7a0,0xc170,0xbda0,0x1313e),(0xd156,0xa9a2,0xa5b8,0x1313e),(0xbfc8,0x96f0,0x92f5,0),(0xb2c8,0x8920,0x8518,0)]],?_⟩
  decide +kernel

lemma test29z1 : Willow.Trial 29 1 3 0 (Tundra.gate 29 1) := by
  refine ⟨0x278d0,0x13178,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12261,0xee54,0xe643,0),(0xed60,0xb34c,0xaa96,0),(0xbedb,0x8000,0x76db,0)],
    [],
    [(0,0,0,0),(0x117a2,0x11746,0x11745,0),(0x118d9,0xec0b,0xe554,0),(0xebeb,0xb3ca,0xaba4,0),(0xbeac,0x8212,0x7987,0)],
    [(0x10798,0x1070d,0x1070d,0),(0x10965,0x104c8,0x10416,0x10be6),(0x1044a,0xcfc0,0xc821,0),(0xd490,0x9b2a,0x9315,0),(0xaae9,0x6dac,0x654a,0)],
    [(0xfa23,0xf969,0xf968,0),(0xfc84,0xe850,0xe560,0xffbc),(0xeba6,0xb597,0xadfe,0),(0xbfa0,0x8562,0x7d6c,0)],
    [(0xee01,0xed18,0xed17,0),(0xf0f4,0xceba,0xc9eb,0xf4d9),(0xd57e,0x9e5e,0x96da,0),(0xad02,0x7248,0x6a7c,0)],
    [(0xe32b,0xe213,0xe211,0),(0xe6ac,0xb7e0,0xb181,0xeb37),(0xc1b8,0x89ea,0x8286,0)],
    [(0xd996,0xce78,0xccf4,0),(0xd794,0xa2d0,0x9bd9,0),(0xb039,0x7814,0x70da,0)],
    [(0xd13d,0xb929,0xb5fa,0),(0xc4f2,0x8fa8,0x88d2,0)],
    [(0xca19,0xa65c,0xa1c9,0),(0xb48f,0x7f10,0x7863,0)],
    [(0xc425,0x95f6,0x9039,0)],
    [(0xba07,0x873a,0x8116,0)]],?_⟩
  decide +kernel

lemma test29z2 : Willow.Trial 29 2 4 0 (Tundra.gate 29 2) := by
  refine ⟨0x278d0,0x12a70,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ec6,0xf016,0xe99f,0),(0xf082,0xbd26,0xb63a,0),(0xc864,0x9153,0x8a17,0),(0xa5fc,0x6c00,0x6490,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1130a,0x1129f,0x1129f,0),(0x11444,0xec0c,0xe6af,0),(0xed4d,0xbbb0,0xb53f,0),(0xc686,0x917b,0x8ac3,0),(0xa55d,0x6da0,0x66b8,0)],
    [(0,0,0,0),(0x103d3,0x10330,0x1032f,0),(0x105a4,0x100eb,0x1004b,0),(0x10170,0xd2b3,0xccab,0),(0xd85e,0xa5ee,0x9f94,0),(0xb514,0x7fb6,0x7925,0),(0x972d,0x5f87,0x58d1,0)],
    [(0,0,0,0),(0xf733,0xf657,0xf656,0xfcb3),(0xf999,0xe73f,0xe4e3,0xff20),(0xeb4e,0xbb8f,0xb597,0),(0xc5d2,0x92e7,0x8caf,0),(0xa5de,0x7076,0x6a12,0)],
    [(0,0,0,0),(0xebe7,0xead2,0xead1,0xf29f),(0xeedf,0xd05d,0xcc92,0xf5a3),(0xd79e,0xa73c,0xa15d,0),(0xb58f,0x8277,0x7c67,0),(0x98d1,0x639d,0x5d6b,0)],
    [(0,0,0,0),(0xe1e5,0xe097,0xe096,0xe9cd),(0xe56f,0xbc20,0xb727,0xed66),(0xc645,0x9591,0x8fd5,0),(0xa77f,0x747e,0x6e9a,0)],
    [(0,0,0,0),(0xd927,0xcefb,0xcdc3,0xe237),(0xd80a,0xa9cc,0xa466,0xe664),(0xb72d,0x866e,0x80da,0),(0x9b91,0x68df,0x632c,0)],
    [(0,0,0,0),(0xd1a5,0xbc45,0xb9ca,0xdbd8),(0xc7e0,0x9975,0x9431,0),(0xaa40,0x79b4,0x744c,0)],
    [(0,0,0,0),(0xcb59,0xac02,0xa87a,0xd6ad),(0xb9ed,0x8b97,0x867b,0),(0x9f6e,0x6f4a,0x6a11,0)],
    [(0,0,0,0),(0xc63d,0x9e15,0x99b2,0xd2b4),(0xae20,0x8017,0x7b26,0)],
    [(0xbc07,0xaf26,0xadbf,0),(0xbdd0,0x91f0,0x8d47,0),(0xa468,0x76dd,0x721a,0)],
    [(0xb8b4,0xa293,0xa03e,0),(0xb320,0x87a4,0x8326,0)],
    [(0xb687,0x9836,0x951c,0),(0xaa81,0x7f98,0x7b46,0)],
    [(0xb57d,0x8ffd,0x8c42,0)],
    [(0xb1bb,0x897a,0x8595,0)]],?_⟩
  decide +kernel

lemma test29z3 : Willow.Trial 29 3 7 0 (Tundra.gate 29 3) := by
  refine ⟨0x278d0,0x129a8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12056,0xf7be,0xf2ca,0),(0xf8d0,0xccb3,0xc770,0),(0xd728,0xa843,0xa2c8,0),(0xbafe,0x89ec,0x844a,0),(0xa400,0x7143,0x6b87,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11384,0x11310,0x11310,0),(0x114c1,0xf1dd,0xedca,0),(0xf3c1,0xc937,0xc45b,0),(0xd37d,0xa66b,0xa15e,0),(0xb89f,0x8995,0x8466,0),(0xa2db,0x7250,0x6d0a,0)],
    [(0,0,0,0),(0,0,0,0),(0x10512,0x10460,0x10460,0),(0x106e8,0x102d1,0x10257,0),(0x1039c,0xdb58,0xd6cd,0),(0xe136,0xb63a,0xb178,0),(0xc457,0x9739,0x9251,0),(0xacad,0x7deb,0x78e9,0),(0x99f5,0x69f7,0x64e3,0)],
    [(0,0,0,0),(0xf6cf,0xf5df,0xf5de,0xfebe),(0xf93b,0xf84b,0xf84b,0x10132),(0xfba8,0xebd8,0xea13,0),(0xeff2,0xc71b,0xc2a5,0),(0xd105,0xa5e2,0xa140,0),(0xb76b,0x8a7e,0x85bf,0),(0xa2da,0x7493,0x6fbf,0)],
    [(0,0,0,0),(0xebb9,0xea8a,0xea89,0xf576),(0xeeb9,0xed8a,0xed89,0xf883),(0xf1ba,0xd795,0xd4c1,0),(0xdeb0,0xb594,0xb139,0),(0xc319,0x980e,0x9392,0),(0xaca7,0x8020,0x7b8c,0),(0x9b18,0x6d76,0x68d3,0)],
    [(0,0,0,0),(0xe1f1,0xe082,0xe080,0xed71),(0xe583,0xe415,0xe413,0xf116),(0xe917,0xc5e4,0xc236,0),(0xcfbd,0xa6a0,0xa266,0),(0xb75f,0x8ca3,0x884e,0),(0xa3fb,0x7807,0x73a0,0)],
    [(0,0,0,0),(0xd96f,0xd7c0,0xd7be,0xe6aa),(0xdd91,0xd4f0,0xd40b,0xeae6),(0xdd5d,0xb639,0xb242,0),(0xc306,0x9a20,0x960c,0),(0xadc4,0x8387,0x7f5e,0),(0x9d5a,0x7221,0x6dea,0)],
    [(0,0,0,0),(0xd22c,0xd03d,0xd03a,0xe11e),(0xd6dd,0xc4c5,0xc2f5,0xe5f0),(0xcfa2,0xa89e,0xa4c9,0),(0xb878,0x8ffd,0x8c10,0),(0xa63c,0x7ca8,0x78ab,0)],
    [(0,0,0,0),(0xcc21,0xc9f2,0xc9ef,0xdcc8),(0xd161,0xb6fd,0xb46e,0xe232),(0xc41b,0x9d6b,0x99ba,0),(0xb004,0x881f,0x845c,0),(0xa0bb,0x77f6,0x7426,0)],
    [(0,0,0,0),(0xc74a,0xc4db,0xc4d6,0xd9a7),(0xcd18,0xab82,0xa85b,0),(0xbab6,0x9489,0x90ff,0),(0xa99d,0x8275,0x7edd,0)],
    [(0,0,0,0),(0xc3a1,0xb8d4,0xb7d4,0xd7b9),(0xc657,0xa1ea,0x9e99,0),(0xb365,0x8de3,0x8a82,0),(0xa53b,0x7ef2,0x7b85,0)],
    [(0,0,0,0),(0xc123,0xaeb2,0xad0b,0),(0xbe18,0x9a43,0x9718,0),(0xae1f,0x896b,0x8633,0)],
    [(0,0,0,0),(0xbfcd,0xa6bf,0xa491,0),(0xb7e9,0x94d2,0x91ce,0),(0xaadb,0x8715,0x8407,0)],
    [(0xb79e,0xb350,0xb2f2,0),(0xbf9f,0xa0eb,0x9e54,0),(0xb3c3,0x9189,0x8ead,0)],
    [(0xb804,0xaca4,0xabb2,0),(0xbd91,0x9ceb,0x9a3f,0),(0xb19d,0x905e,0x8da9,0)],
    [(0xb98c,0xa811,0xa6a9,0),(0xba8b,0x9acf,0x9849,0)],
    [(0xbc39,0xa58c,0xa3c8,0),(0xb985,0x9acf,0x986e,0)],
    [(0xc009,0xa50e,0xa305,0)],
    [(0xc294,0xa667,0xa456,0)]],?_⟩
  decide +kernel

lemma test29z4 : Willow.Trial 29 4 15 5 (Tundra.gate 29 4) := by
  refine ⟨0x278d0,0x12f20,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12742,0x1054e,0x101bb,0),(0x1068c,0xe20f,0xde49,0),(0xeb7e,0xc506,0xc11b,0),(0xd5c6,0xadcc,0xa9c6,0),(0xc523,0x9c0e,0x97f6,0),(0xb964,0x8f8d,0x8b6a,0)]],?_⟩
  decide +kernel

lemma test28z1 : Willow.Trial 28 1 3 0 (Tundra.gate 28 1) := by
  refine ⟨0x278d0,0x13434,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1248e,0xeef2,0xe654,0),(0xede2,0xb1d6,0xa881,0),(0xbe31,0x7d16,0x7349,0)],
    [],
    [(0,0,0,0),(0x11940,0x118dd,0x118dd,0),(0x11a90,0xec75,0xe54d,0),(0xec50,0xb25c,0xa9a7,0),(0xbdfe,0x7f53,0x7631,0)],
    [(0x10893,0x107fd,0x107fd,0),(0x10a85,0x105e5,0x1052c,0x10d3b),(0x10558,0xcf37,0xc719,0),(0xd45d,0x9919,0x9079,0),(0xa9e9,0x6a9e,0x61ab,0)],
    [(0xfab0,0xf9e7,0xf9e6,0),(0xfd42,0xe876,0xe556,0x100bd),(0xec04,0xb44d,0xac35,0),(0xbf06,0x82e7,0x7a6c,0)],
    [(0xee3b,0xed40,0xed3f,0),(0xf16a,0xce26,0xc908,0xf5a0),(0xd55f,0x9c8f,0x9490,0),(0xac2b,0x6f98,0x674c,0)],
    [(0xe32b,0xe1fd,0xe1fb,0),(0xe6f4,0xb6c8,0xb005,0xebdc),(0xc147,0x87cd,0x7ff4,0)],
    [(0xd976,0xcdf0,0xcc51,0),(0xd79f,0xa15c,0x99fa,0),(0xafa3,0x75dc,0x6e32,0)],
    [(0xd114,0xb83e,0xb4dd,0),(0xc4c3,0x8e01,0x86c5,0)],
    [(0xc9ff,0xa540,0xa068,0),(0xb450,0x7d66,0x765a,0)],
    [(0xc431,0x94d5,0x8ec8,0)],
    [(0xba35,0x8636,0x7fc2,0)]],?_⟩
  decide +kernel

lemma test28z2 : Willow.Trial 28 2 4 0 (Tundra.gate 28 2) := by
  refine ⟨0x278d0,0x12d2c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12134,0xf15e,0xea85,0),(0xf1c5,0xbcfd,0xb5a5,0),(0xc8f3,0x9049,0x889b,0),(0xa641,0x6a91,0x62aa,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x114d1,0x1145d,0x1145d,0),(0x11624,0xecf9,0xe750,0),(0xee4d,0xbb64,0xb494,0),(0xc6ee,0x9072,0x8956,0),(0xa595,0x6c51,0x6502,0)],
    [(0,0,0,0),(0x10504,0x10454,0x10453,0),(0x106fa,0x10244,0x1019e,0),(0x102c6,0xd2e7,0xcc8b,0),(0xd8f4,0xa536,0x9e82,0),(0xb553,0x7e8f,0x779f,0),(0x9779,0x5e5e,0x5748,0)],
    [(0,0,0,0),(0xf804,0xf717,0xf716,0xfdf9),(0xfa9b,0xe7d6,0xe55a,0x10099),(0xec24,0xbb3e,0xb4f4,0),(0xc62b,0x91fa,0x8b6c,0),(0xa620,0x6f61,0x68a5,0)],
    [(0,0,0,0),(0xec73,0xeb48,0xeb47,0xf3b9),(0xefa9,0xd06d,0xcc6f,0xf6fc),(0xd824,0xa69d,0xa071,0),(0xb5d8,0x8188,0x7b27,0),(0x993e,0x62c8,0x5c43,0)],
    [(0,0,0,0),(0xe247,0xe0df,0xe0dd,0xead5),(0xe619,0xbbde,0xb6a5,0xeeb9),(0xc6a8,0x94db,0x8ed6,0),(0xa7e3,0x73bb,0x6d8c,0)],
    [(0,0,0,0),(0xd978,0xcf03,0xcdb9,0xe345),(0xd898,0xa962,0xa3ba,0xe7ca),(0xb797,0x85d0,0x7ff8,0),(0x9c36,0x6875,0x627d,0)],
    [(0,0,0,0),(0xd1fd,0xbc1c,0xb981,0xdd06),(0xc863,0x990e,0x938e,0),(0xaadb,0x795c,0x73b6,0)],
    [(0,0,0,0),(0xcbd0,0xabd5,0xa825,0xd813),(0xba8f,0x8b62,0x860f,0),(0xa062,0x6f63,0x69f2,0)],
    [(0,0,0,0),(0xc6eb,0x9e12,0x9981,0),(0xaf0a,0x8041,0x7b1e,0)],
    [(0xbc82,0xaf51,0xadda,0),(0xbec1,0x923c,0x8d68,0),(0xa5c1,0x7791,0x72a2,0)],
    [(0xb988,0xa303,0xa097,0),(0xb470,0x8868,0x83c4,0)],
    [(0xb7cb,0x9914,0x95e0,0),(0xac56,0x80fe,0x7c8a,0)],
    [(0xb747,0x9170,0x8d9b,0)],
    [(0xb425,0x8ba9,0x87ad,0)]],?_⟩
  decide +kernel

lemma test28z3 : Willow.Trial 28 3 7 0 (Tundra.gate 28 3) := by
  refine ⟨0x278d0,0x12d2c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12377,0xfa36,0xf50a,0),(0xfb4b,0xce5e,0xc8dc,0),(0xd96f,0xa9a1,0xa3e4,0),(0xbd77,0x8b72,0x858c,0),(0xa70b,0x735b,0x6d59,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x115e3,0x11565,0x11565,0),(0x1173a,0xf3d3,0xef96,0),(0xf5cf,0xca90,0xc580,0),(0xd574,0xa79c,0xa258,0),(0xbae4,0x8b0d,0x85a6,0),(0xa5cc,0x7477,0x6ef8,0)],
    [(0,0,0,0),(0,0,0,0),(0x106e6,0x10627,0x10626,0),(0x108e3,0x104e5,0x1046b,0),(0x105a9,0xdccc,0xd813,0),(0xe306,0xb75c,0xb269,0),(0xc652,0x987d,0x9362,0),(0xaf32,0x7fb9,0x7a83,0),(0x9d60,0x6cb4,0x676c,0)],
    [(0,0,0,0),(0xf81d,0xf71a,0xf719,0x100b8),(0xfabc,0xf9ba,0xf9b9,0x10362),(0xfd5d,0xed5e,0xeb8a,0),(0xf1ad,0xc841,0xc3a1,0),(0xd2c7,0xa702,0xa234,0),(0xb995,0x8c05,0x8718,0),(0xa5c9,0x76e4,0x71e2,0)],
    [(0,0,0,0),(0xecc5,0xeb7d,0xeb7c,0xf754),(0xf003,0xeebd,0xeebc,0xfaa2),(0xf344,0xd8c5,0xd5d8,0),(0xe04a,0xb6a4,0xb222,0),(0xc4f9,0x995f,0x94ba,0),(0xaf2a,0x8217,0x7d5b,0),(0x9e9a,0x7077,0x6bab,0)],
    [(0,0,0,0),(0xe2d5,0xe149,0xe147,0xef4c),(0xe6b1,0xe527,0xe525,0xf33f),(0xea91,0xc6f2,0xc326,0),(0xd163,0xa7cc,0xa370,0),(0xb986,0x8e52,0x89db,0),(0xa700,0x7a9c,0x7612,0)],
    [(0,0,0,0),(0xda45,0xd874,0xd871,0xe89d),(0xdebd,0xd5fe,0xd512,0xed33),(0xdeda,0xb752,0xb33e,0),(0xc4e2,0x9b98,0x9766,0),(0xb05d,0x85c2,0x817b,0),(0xa10a,0x757f,0x712a,0)],
    [(0,0,0,0),(0xd30d,0xd0f7,0xd0f3,0xe341),(0xd820,0xc5d1,0xc3f4,0xe87b),(0xd145,0xa9f0,0xa602,0),(0xbab5,0x91ee,0x8de8,0),(0xa96f,0x7f9a,0x7b84,0)],
    [(0,0,0,0),(0xcd26,0xcacb,0xcac6,0xdf36),(0xd2d3,0xb836,0xb597,0),(0xc60d,0x9f25,0x9b5f,0),(0xb2cb,0x8ab6,0x86de,0),(0xa4b1,0x7bc9,0x77e6,0)],
    [(0,0,0,0),(0xc88a,0xc5ea,0xc5e5,0xdc78),(0xced1,0xad13,0xa9dd,0),(0xbd20,0x96d5,0x933b,0),(0xad16,0x85dc,0x8234,0)],
    [(0,0,0,0),(0xc534,0xba4a,0xb943,0xdb07),(0xc876,0xa3fe,0xa0a1,0),(0xb672,0x90ef,0x8d82,0),(0xa98f,0x8354,0x7fdc,0)],
    [(0,0,0,0),(0xc321,0xb09c,0xaeee,0),(0xc0c8,0x9d04,0x99d1,0),(0xb1f6,0x8d60,0x8a20,0)],
    [(0,0,0,0),(0xc24f,0xa946,0xa713,0),(0xbb54,0x986b,0x9562,0),(0xafa5,0x8c1d,0x890c,0)],
    [(0xba11,0xb5af,0xb54e,0),(0xc2ba,0xa438,0xa1a0,0),(0xb810,0x9624,0x9347,0)],
    [(0xbb1c,0xafba,0xaec7,0),(0xc171,0xa128,0x9e7f,0),(0xb6f5,0x9625,0x9374,0)],
    [(0xbd62,0xac06,0xaaa0,0),(0xbf65,0xa027,0x9da8,0)],
    [(0xc0e4,0xaa8a,0xa8cb,0),(0xbf84,0xa16c,0x9f16,0)],
    [(0xc5a2,0xab3d,0xa93f,0)],
    [(0xc953,0xadf2,0xabf1,0)]],?_⟩
  decide +kernel

lemma test27z1 : Willow.Trial 27 1 3 0 (Tundra.gate 27 1) := by
  refine ⟨0x278d0,0x13754,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126ee,0xefac,0xe672,0),(0xee7c,0xb056,0xa650,0),(0xbd92,0x7a10,0x6f87,0)],
    [],
    [(0,0,0,0),(0x11b02,0x11a96,0x11a96,0),(0x11c6e,0xecf4,0xe54f,0),(0xecc8,0xb0e5,0xa793,0),(0xbd5b,0x7c7e,0x72b5,0)],
    [(0x109a3,0x10901,0x10901,0),(0x10bc0,0x1071f,0x1065f,0x10eb1),(0x10681,0xceb3,0xc608,0),(0xd439,0x96f9,0x8dc0,0),(0xa8f5,0x677d,0x5dea,0)],
    [(0xfb4b,0xfa72,0xfa71,0),(0xfe14,0xe8a9,0xe554,0x101dc),(0xec76,0xb2fd,0xaa5b,0),(0xbe79,0x805f,0x7750,0)],
    [(0xee80,0xed70,0xed6e,0),(0xf1f1,0xcd95,0xc820,0xf683),(0xd54f,0x9ab8,0x9234,0),(0xab67,0x6ce2,0x640a,0)],
    [(0xe335,0xe1ef,0xe1ed,0),(0xe74e,0xb5b2,0xae80,0xeca1),(0xc0ea,0x85ad,0x7d54,0)],
    [(0xd962,0xcd6e,0xcbb2,0),(0xd7be,0x9fec,0x9817,0),(0xaf27,0x73ab,0x6b89,0)],
    [(0xd0fe,0xb75c,0xb3c3,0),(0xc4ae,0x8c65,0x84bc,0)],
    [(0xca00,0xa434,0x9f12,0),(0xb437,0x7bd6,0x7462,0)],
    [(0xc462,0x93d1,0x8d6e,0)],
    [(0xba97,0x8561,0x7e96,0)]],?_⟩
  decide +kernel

lemma test27z2 : Willow.Trial 27 2 4 0 (Tundra.gate 27 2) := by
  refine ⟨0x278d0,0x1304c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x123e5,0xf2de,0xeb9c,0),(0xf33f,0xbcfc,0xb52e,0),(0xc9bc,0x8f66,0x873b,0),(0xa6cf,0x6957,0x60f0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x116c7,0x1164a,0x1164a,0),(0x11838,0xee14,0xe818,0),(0xef7b,0xbb3b,0xb404,0),(0xc78b,0x8f90,0x8807,0),(0xa613,0x6b3c,0x637d,0)],
    [(0,0,0,0),(0x10658,0x10599,0x10599,0),(0x10879,0x103ca,0x10320,0),(0x10448,0xd33f,0xcc88,0),(0xd9b6,0xa4a1,0x9d8b,0),(0xb5cf,0x7d98,0x7642,0),(0x981a,0x5d80,0x5602,0)],
    [(0,0,0,0),(0xf8f2,0xf7f2,0xf7f1,0xff6c),(0xfbc2,0xe890,0xe5f3,0),(0xed22,0xbb0d,0xb46b,0),(0xc6b7,0x9138,0x8a4d,0),(0xa6ab,0x6e8c,0x6771,0)],
    [(0,0,0,0),(0xed1b,0xebd7,0xebd6,0xf502),(0xf096,0xd09d,0xcc68,0xf88c),(0xd8d5,0xa625,0x9fa6,0),(0xb65e,0x80d0,0x7a19,0),(0x9a05,0x6248,0x5b6b,0)],
    [(0,0,0,0),(0xe2c6,0xe13f,0xe13d,0xec10),(0xe6ea,0xbbbe,0xb642,0xf049),(0xc73e,0x9455,0x8e02,0),(0xa892,0x7342,0x6cc4,0)],
    [(0,0,0,0),(0xd9ea,0xcf2b,0xcdcf,0xe48f),(0xd952,0xa923,0xa337,0),(0xb842,0x8573,0x7f54,0),(0x9d3c,0x686e,0x622d,0)],
    [(0,0,0,0),(0xd27d,0xbc19,0xb95e,0xde7a),(0xc91d,0x98e1,0x9322,0),(0xabc9,0x795b,0x7374,0)],
    [(0,0,0,0),(0xcc7a,0xabdd,0xa803,0xd9cd),(0xbb7a,0x8b7c,0x85ef,0),(0xa1bf,0x6fef,0x6a44,0)],
    [(0,0,0,0),(0xc7d8,0x9e55,0x9997,0),(0xb051,0x80d2,0x7b7d,0)],
    [(0xbd3d,0xafbd,0xae35,0),(0xc004,0x92e7,0x8de7,0),(0xa791,0x78ca,0x73af,0)],
    [(0xbaad,0xa3ca,0xa147,0),(0xb629,0x89a7,0x84dc,0)],
    [(0xb974,0x9a63,0x9715,0),(0xaeb3,0x82ff,0x7e6c,0)],
    [(0xb98e,0x9374,0x8f87,0)],
    [(0xb728,0x8e8d,0x8a7c,0)]],?_⟩
  decide +kernel

lemma test27z3 : Willow.Trial 27 3 7 0 (Tundra.gate 27 3) := by
  refine ⟨0x278d0,0x130b0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126fd,0xfd19,0xf7b3,0),(0xfe2f,0xd076,0xcab3,0),(0xdc30,0xab80,0xa57d,0),(0xc08b,0x8d9a,0x876b,0),(0xaadd,0x7643,0x6ff8,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1188e,0x11806,0x11806,0),(0x11a03,0xf61f,0xf1b8,0),(0xf836,0xcc49,0xc703,0),(0xd7db,0xa945,0xa3c8,0),(0xbdbd,0x8d24,0x8782,0),(0xa980,0x776f,0x71b5,0)],
    [(0,0,0,0),(0,0,0,0),(0x108fb,0x1082c,0x1082b,0),(0x10b24,0x10747,0x106cf,0),(0x10802,0xde93,0xd9ad,0),(0xe534,0xb8e5,0xb3c1,0),(0xc8c9,0x9a49,0x94fb,0),(0xb260,0x823e,0x7cd4,0),(0xa1ab,0x7061,0x6ae5,0)],
    [(0,0,0,0),(0xf9a1,0xf889,0xf888,0x10300),(0xfc7a,0xfb62,0xfb61,0x105e6),(0xff55,0xef2e,0xed4b,0),(0xf3b7,0xc9c0,0xc4f5,0),(0xd4f1,0xa898,0xa39d,0),(0xbc4e,0x8e2a,0x890f,0),(0xa97b,0x7a0a,0x74da,0)],
    [(0,0,0,0),(0xee04,0xeca1,0xec9f,0xf982),(0xf18a,0xf028,0xf027,0xfd1b),(0xf512,0xda42,0xd73c,0),(0xe23a,0xb817,0xb370,0),(0xc751,0x9b38,0x966c,0),(0xb254,0x84ca,0x7fe6,0),(0xa2fd,0x7470,0x6f7c,0)],
    [(0,0,0,0),(0xe3ee,0xe240,0xe23e,0xf17f),(0xe81e,0xe673,0xe671,0xf5ca),(0xec53,0xc856,0xc46d,0),(0xd36d,0xa96d,0xa4f0,0),(0xbc3c,0x90a4,0x8c0b,0),(0xaaca,0x7e0d,0x7962,0)],
    [(0,0,0,0),(0xdb54,0xd95c,0xd959,0xeaf0),(0xe02e,0xd756,0xd663,0xefee),(0xe0a9,0xb8d0,0xb4a1,0),(0xc737,0x9d9e,0x994f,0),(0xb3a0,0x88bf,0x845c,0),(0xa5a2,0x79e0,0x756f,0)],
    [(0,0,0,0),(0xd42f,0xd1ec,0xd1e8,0xe5d2),(0xd9b1,0xc734,0xc54b,0xeb82),(0xd34b,0xabbc,0xa7b8,0),(0xbd84,0x948a,0x906d,0),(0xad6d,0x8373,0x7f47,0)],
    [(0,0,0,0),(0xce76,0xcbea,0xcbe4,0xe222),(0xd4a0,0xb9d8,0xb72c,0),(0xc87a,0xa173,0x9d9c,0),(0xb641,0x8e1a,0x8a31,0),(0xa997,0x80af,0x7cba,0)],
    [(0,0,0,0),(0xca24,0xc74d,0xc747,0xdfdc),(0xd0f5,0xaf26,0xabe3,0),(0xc023,0x99d7,0x9631,0),(0xb163,0x8a39,0x8685,0)],
    [(0,0,0,0),(0xc733,0xbc32,0xbb27,0),(0xcb16,0xa6b1,0xa34c,0),(0xba37,0x94d5,0x9160,0),(0xaedf,0x88d9,0x855a,0)],
    [(0,0,0,0),(0xc59f,0xb314,0xb161,0),(0xc419,0xa088,0x9d51,0),(0xb6ad,0x925b,0x8f19,0)],
    [(0,0,0,0),(0xc566,0xac7c,0xaa48,0),(0xbf83,0x9cef,0x99e8,0),(0xb57b,0x925d,0x8f4e,0)],
    [(0xbd1f,0xb8ac,0xb849,0),(0xc686,0xa85a,0xa5c5,0),(0xbd4b,0x9bd9,0x9902,0)],
    [(0xbeea,0xb392,0xb29f,0),(0xc626,0xa666,0xa3c5,0),(0xbd6d,0x9d3c,0x9a95,0)],
    [(0xc20d,0xb0e7,0xaf84,0),(0xc542,0xa6b1,0xa43e,0)],
    [(0xc687,0xb0a1,0xaeec,0),(0xc6b9,0xa974,0xa72e,0)],
    [(0xcc5a,0xb2ba,0xb0cc,0)],
    [(0xd164,0xb707,0xb51c,0)]],?_⟩
  decide +kernel

lemma test26z1 : Willow.Trial 26 1 3 0 (Tundra.gate 26 1) := by
  refine ⟨0x278d0,0x13a74,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12987,0xf088,0xe6a1,0),(0xef31,0xaecd,0xa404,0),(0xbd04,0x76f0,0x6b96,0)],
    [],
    [(0,0,0,0),(0x11ceb,0x11c77,0x11c76,0),(0x11e78,0xed8b,0xe55d,0),(0xed57,0xaf66,0xa566,0),(0xbcc9,0x7994,0x6f12,0)],
    [(0x10acc,0x10a1c,0x10a1c,0),(0x10d17,0x1087b,0x107b5,0x1104e),(0x107c9,0xce36,0xc4ef,0),(0xd426,0x94cb,0x8aea,0),(0xa816,0x644d,0x5a0b,0)],
    [(0xfbf7,0xfb0b,0xfb0b,0),(0xfefd,0xe8eb,0xe55c,0x1031c),(0xecfe,0xb1ab,0xa871,0),(0xbdff,0x7dcb,0x741b,0)],
    [(0xeed1,0xedaa,0xeda8,0),(0xf28f,0xcd0b,0xc737,0xf789),(0xd555,0x98de,0x8fc7,0),(0xaabd,0x6a2a,0x60ba,0)],
    [(0xe34d,0xe1eb,0xe1e9,0),(0xe7c0,0xb4a1,0xacf7,0xed8b),(0xc0a6,0x8390,0x7aac,0)],
    [(0xd95f,0xccf7,0xcb1a,0),(0xd7f9,0x9e86,0x9633,0),(0xaecf,0x718a,0x68e5,0)],
    [(0xd0fe,0xb688,0xb2b3,0),(0xc4bc,0x8ade,0x82be,0)],
    [(0xca22,0xa33f,0x9dce,0),(0xb44c,0x7a6a,0x7288,0)],
    [(0xc4c2,0x92f4,0x8c35,0)],
    [(0xbb38,0x84c8,0x7da2,0)]],?_⟩
  decide +kernel

lemma test26z2 : Willow.Trial 26 2 4 0 (Tundra.gate 26 2) := by
  refine ⟨0x278d0,0x133d0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126e3,0xf4a3,0xecef,0),(0xf4fb,0xbd2d,0xb4df,0),(0xcacc,0x8eb9,0x8605,0),(0xa7b8,0x6866,0x5f73,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x118f6,0x1186f,0x1186e,0),(0x11a88,0xef64,0xe910,0),(0xf0e0,0xbb3d,0xb398,0),(0xc869,0x8ee3,0x86e5,0),(0xa6eb,0x6a73,0x623c,0)],
    [(0,0,0,0),(0x107d5,0x10706,0x10706,0),(0x10a27,0x10585,0x104d8,0),(0x105fd,0xd3c3,0xccaa,0),(0xdab1,0xa43a,0x9cba,0),(0xb695,0x7ce2,0x751f,0),(0x9926,0x5d05,0x5517,0)],
    [(0,0,0,0),(0xfa05,0xf8ee,0xf8ed,0x10115),(0xfd14,0xe975,0xe6b3,0),(0xee52,0xbb07,0xb408,0),(0xc782,0x90ad,0x895f,0),(0xa78f,0x6e0c,0x668b,0)],
    [(0,0,0,0),(0xede5,0xec85,0xec84,0xf683),(0xf1ae,0xd0f4,0xcc86,0xfa5e),(0xd9bb,0xa5dd,0x9f06,0),(0xb731,0x8061,0x794e,0),(0x9b3b,0x6236,0x5afd,0)],
    [(0,0,0,0),(0xe369,0xe1c0,0xe1be,0xed88),(0xe7e9,0xbbcb,0xb609,0xf223),(0xc814,0x940e,0x8d6a,0),(0xa9a1,0x732a,0x6c59,0)],
    [(0,0,0,0),(0xda85,0xcf7c,0xce0d,0xe61f),(0xda43,0xa91d,0xa2ea,0),(0xb93e,0x856a,0x7f01,0),(0x9eb9,0x68e4,0x6258,0)],
    [(0,0,0,0),(0xd330,0xbc4a,0xb96c,0xe042),(0xca1d,0x98fe,0x92ff,0),(0xad1f,0x79c9,0x73a0,0)],
    [(0,0,0,0),(0xcd62,0xac28,0xa824,0),(0xbcbd,0x8bf8,0x8632,0),(0xa3a1,0x710c,0x6b26,0)],
    [(0,0,0,0),(0xc915,0x9ef2,0x9a06,0),(0xb20b,0x81e6,0x7c5e,0)],
    [(0xbe46,0xb07c,0xaee3,0),(0xc1ac,0x9407,0x8edd,0),(0xa9f4,0x7aab,0x7564,0)],
    [(0xbc37,0xa4fe,0xa264,0),(0xb865,0x8b7d,0x868f,0)],
    [(0xbb9a,0x9c3f,0x98da,0),(0xb1b5,0x85c2,0x8111,0)],
    [(0xbc6e,0x962b,0x9228,0)],
    [(0xbae8,0x9250,0x8e2e,0)]],?_⟩
  decide +kernel

lemma test26z3 : Willow.Trial 26 3 6 70 (Tundra.gate 26 3) := by
  refine ⟨0x2a3c8,0x13308,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x13032,0x1012d,0xfaf2,0),(0x106a1,0xd3bc,0xcd23,0),(0xe477,0xae9e,0xa7c8,0),(0xc930,0x9125,0x8a26,0),(0xb462,0x7ac4,0x73ab,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ba1,0x11b00,0x11b00,0),(0x11d3a,0xf8d8,0xf444,0),(0xffc5,0xcf0e,0xc910,0),(0xdf68,0xac13,0xa5e0,0),(0xc5ce,0x9089,0x8a33,0),(0xb295,0x7bf0,0x7585,0)],
    [(0,0,0,0),(0,0,0,0),(0x10b72,0x10a7c,0x10a7b,0),(0x10dce,0x10a0b,0x10993,0),(0x10f59,0xe151,0xdbbf,0),(0xec58,0xbb78,0xb5aa,0),(0xd043,0x9d43,0x974d,0),(0xbab0,0x8626,0x8017,0),(0xab4d,0x75b7,0x6f99,0)],
    [(0,0,0,0),(0xfb81,0xfa35,0xfa34,0x105a6),(0xfe9c,0xfd51,0xfd50,0x108cf),(0x101b8,0xf15c,0xef67,0x10bfb),(0xfa88,0xcc30,0xc6c7,0),(0xdbe9,0xab3d,0xa5a8,0),(0xc3ef,0x918f,0x8bdb,0),(0xb242,0x7eaf,0x78e9,0)],
    [(0,0,0,0),(0xefa2,0xee00,0xedfe,0xfc12),(0xf379,0xf1d9,0xf1d7,0x10000),(0xf754,0xdc20,0xd8ff,0),(0xe8c7,0xba80,0xb549,0),(0xce59,0x9e30,0x98d8,0),(0xba56,0x88d5,0x8366,0),(0xac73,0x7a0c,0x7491,0)],
    [(0,0,0,0),(0xe56d,0xe375,0xe372,0xf41b),(0xe9fe,0xe808,0xe805,0xf8cb),(0xee93,0xca27,0xc61e,0),(0xd9f2,0xac10,0xa711,0),(0xc38e,0x942b,0x8f13,0),(0xb364,0x82f8,0x7dd0,0)],
    [(0,0,0,0),(0xdcd5,0xda87,0xda83,0xedba),(0xe21f,0xd90d,0xd810,0xf32d),(0xe6c2,0xbb34,0xb68e,0),(0xcdf0,0xa0b8,0x9bf5,0),(0xbb74,0x8d10,0x883a,0),(0xaf0b,0x7fe5,0x7b04,0)],
    [(0,0,0,0),(0xd5d2,0xd32d,0xd328,0xe8ea),(0xdbd2,0xc908,0xc70e,0xef21),(0xd980,0xae80,0xaa11,0),(0xc4a8,0x9857,0x93d2,0),(0xb5fa,0x88c6,0x8434,0)],
    [(0,0,0,0),(0xd05a,0xcd60,0xcd5a,0xe5a9),(0xd712,0xbc03,0xb946,0),(0xcf03,0xa4d1,0xa09d,0),(0xbe08,0x92d2,0x8e8d,0),(0xb315,0x873c,0x82ee,0)],
    [(0,0,0,0),(0xcc68,0xc919,0xc911,0xe3f4),(0xd3d6,0xb1de,0xae8e,0),(0xc739,0x9e0b,0x9a12,0),(0xba04,0x9014,0x8c10,0)],
    [(0,0,0,0),(0xc9f5,0xbeae,0xbd99,0),(0xd192,0xaa76,0xa6c7,0),(0xc211,0x9a15,0x9659,0),(0xb891,0x9010,0x8c4c,0)],
    [(0,0,0,0),(0xc8ff,0xb641,0xb486,0),(0xcb42,0xa542,0xa1cd,0),(0xbf81,0x98df,0x9560,0)],
    [(0,0,0,0),(0xc982,0xb08f,0xae57,0),(0xc790,0xa2d7,0x9f9b,0),(0xbf82,0x9a5e,0x971b,0)],
    [(0,0,0,0),(0xcb7d,0xad87,0xaaf5,0),(0xc674,0xa325,0xa023,0)],
    [(0xc3ee,0xb85f,0xb767,0),(0xce86,0xad14,0xaa50,0),(0xc7e9,0xa625,0xa35c,0)],
    [(0xc819,0xb6ee,0xb58c,0),(0xcee0,0xaee5,0xac57,0)],
    [(0xcdbd,0xb817,0xb669,0),(0xd1cc,0xb366,0xb10d,0)],
    [(0xd4dc,0xbbd5,0xb9f6,0)],
    [(0xdd2f,0xc221,0xc030,0)]],?_⟩
  decide +kernel

lemma test25z1 : Willow.Trial 25 1 3 0 (Tundra.gate 25 1) := by
  refine ⟨0x278d0,0x13df8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12c62,0xf18c,0xe6e6,0),(0xf00a,0xad3f,0xa19a,0),(0xbc8d,0x73b7,0x6774,0)],
    [],
    [(0,0,0,0),(0x11f03,0x11e84,0x11e84,0),(0x120b4,0xee41,0xe57b,0),(0xee04,0xade1,0xa320,0),(0xbc4d,0x7699,0x6b4a,0)],
    [(0x10c11,0x10b52,0x10b51,0),(0x10e92,0x109ff,0x10933,0),(0x10937,0xcdc3,0xc3d1,0),(0xd42b,0x9293,0x87f7,0),(0xa752,0x6114,0x560f,0)],
    [(0xfcb7,0xfbb6,0xfbb5,0),(0x10004,0xe942,0xe572,0x10486),(0xeda2,0xb059,0xa678,0),(0xbd9f,0x7b32,0x70d0,0)],
    [(0xef33,0xedf1,0xedf0,0),(0xf347,0xcc8c,0xc64f,0xf8b8),(0xd575,0x9705,0x8d4c,0),(0xaa36,0x677b,0x5d62,0)],
    [(0xe375,0xe1f3,0xe1f1,0),(0xe84e,0xb399,0xab6c,0xeea3),(0xc082,0x817d,0x7801,0)],
    [(0xd972,0xcc90,0xca8f,0),(0xd856,0x9d30,0x9454,0),(0xaea5,0x6f86,0x6651,0)],
    [(0xd11d,0xb5c9,0xb1b2,0),(0xc4f6,0x8975,0x80d5,0)],
    [(0xca6e,0xa26d,0x9ca6,0),(0xb49f,0x7932,0x70da,0)],
    [(0xc55d,0x924d,0x8b2d,0)],
    [(0xbc29,0x847f,0x7cf9,0)]],?_⟩
  decide +kernel

lemma test25z2 : Willow.Trial 25 2 4 0 (Tundra.gate 25 2) := by
  refine ⟨0x278d0,0x13754,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12a3e,0xf6bd,0xee8d,0),(0xf709,0xbda1,0xb4c7,0),(0xcc36,0x8e53,0x850a,0),(0xa914,0x67d7,0x5e4a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11b67,0x11ad3,0x11ad3,0),(0x11d1e,0xf0f6,0xea44,0),(0xf28a,0xbb7a,0xb35d,0),(0xc999,0x8e7c,0x85ff,0),(0xa834,0x6a10,0x6157,0)],
    [(0,0,0,0),(0x10985,0x108a3,0x108a3,0),(0x10c0e,0x10782,0x106d2,0),(0x107f1,0xd47e,0xccfd,0),(0xdbf2,0xa411,0x9c20,0),(0xb7ba,0x7c83,0x744a,0),(0x9ab9,0x5d0b,0x54a6,0)],
    [(0,0,0,0),(0xfb42,0xfa12,0xfa11,0x10300),(0xfe9a,0xea8e,0xe7a6,0),(0xefbe,0xbb38,0xb3d5,0),(0xc89c,0x906c,0x88b5,0),(0xa8e6,0x6dfa,0x660d,0)],
    [(0,0,0,0),(0xeed8,0xed59,0xed57,0xf848),(0xf2fb,0xd17e,0xccd3,0),(0xdae4,0xa5d6,0x9ea3,0),(0xb863,0x8051,0x78de,0),(0x9cfe,0x62b4,0x5b18,0)],
    [(0,0,0,0),(0xe437,0xe269,0xe266,0xef4d),(0xe922,0xbc12,0xb606,0),(0xc93b,0x941a,0x8d21,0),(0xab27,0x738e,0x6c65,0)],
    [(0,0,0,0),(0xdb54,0xd002,0xce7f,0xe808),(0xdb77,0xa95f,0xa2e2,0),(0xbaa0,0x85ce,0x7f18,0),(0xa0cd,0x69fc,0x6322,0)],
    [(0,0,0,0),(0xd422,0xbcbd,0xb9bc,0xe272),(0xcb73,0x997c,0x933a,0),(0xaef6,0x7ac6,0x7459,0)],
    [(0,0,0,0),(0xce99,0xacca,0xa89a,0),(0xbe70,0x8cf3,0x86f3,0),(0xa627,0x72e0,0x6cbf,0)],
    [(0,0,0,0),(0xcab3,0xa001,0x9ae7,0),(0xb455,0x839e,0x7de4,0)],
    [(0xbfb2,0xb1a4,0xaffa,0),(0xc3d2,0x95bd,0x9069,0),(0xad0e,0x7d5e,0x77ed,0)],
    [(0xbe3c,0xa6ba,0xa40b,0),(0xbb43,0x8e13,0x8903,0)],
    [(0xbe59,0x9ecb,0x9b50,0),(0xb584,0x8975,0x84ab,0)],
    [(0xc009,0x99bf,0x95aa,0)],
    [(0xbf8f,0x9725,0x92f9,0)]],?_⟩
  decide +kernel

lemma test25z3 : Willow.Trial 25 3 7 37 (Tundra.gate 25 3) := by
  refine ⟨0x2a3c8,0x137b8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x134dc,0x10538,0xfeb7,0),(0x10abc,0xd70c,0xd026,0),(0xe8a8,0xb1ef,0xaac7,0),(0xce0c,0x951f,0x8dcc,0),(0xba78,0x8002,0x7895,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11f16,0x11e66,0x11e66,0),(0x120d6,0xfc11,0xf752,0),(0x10332,0xd1db,0xcba0,0),(0xe318,0xaf17,0xa8a5,0),(0xca52,0x9465,0x8dce,0),(0xb879,0x813b,0x7a8f,0)],
    [(0,0,0,0),(0,0,0,0),(0x10e34,0x10d28,0x10d27,0),(0x110ca,0x10d40,0x10ccc,0),(0x1128d,0xe406,0xde42,0),(0xef97,0xbe29,0xb827,0),(0xd424,0xa095,0x9a69,0),(0xbfbe,0x8ab1,0x846b,0),(0xb212,0x7c10,0x75ba,0)],
    [(0,0,0,0),(0xfd97,0xfc2e,0xfc2c,0x108bd),(0x100fe,0xff95,0xff94,0),(0x10467,0xf3f5,0xf1f3,0),(0xfd72,0xceaa,0xc916,0),(0xdf3f,0xae21,0xa85d,0),(0xc842,0x9576,0x8f94,0),(0xb819,0x842e,0x7e3a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xebac,0xbd0f,0xb7b3,0),(0xd208,0xa18e,0x9c0f,0),(0xbf58,0x8d95,0x8801,0),(0xb350,0x80c1,0x7b20,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc7d4,0x9847,0x9311,0),(0xb953,0x88d4,0x838e,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb624,0x871c,0x8225,0)]],?_⟩
  decide +kernel

lemma test24z1 : Willow.Trial 24 1 3 0 (Tundra.gate 24 1) := by
  refine ⟨0x278d0,0x14244,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12f8b,0xf2c3,0xe746,0),(0xf10c,0xabaf,0x9f14,0),(0xbc37,0x706a,0x6321,0)],
    [],
    [(0,0,0,0),(0x12150,0x120c5,0x120c5,0),(0x1232b,0xef1c,0xe5ae,0),(0xeed4,0xac5c,0xa0c4,0),(0xbbf0,0x7391,0x675e,0)],
    [(0x10d78,0x10ca6,0x10ca5,0),(0x11036,0x10bb4,0x10ae2,0),(0x10ad1,0xcd60,0xc2b1,0),(0xd44f,0x9056,0x84ea,0),(0xa6b5,0x5ddb,0x51fe,0)],
    [(0xfd8f,0xfc76,0xfc75,0),(0x1012c,0xe9b2,0xe59c,0x10620),(0xee69,0xaf0e,0xa472,0),(0xbd62,0x789b,0x6d74,0)],
    [(0xefa9,0xee49,0xee47,0),(0xf41f,0xcc1b,0xc56b,0xfa19),(0xd5b8,0x9534,0x8aca,0),(0xa9de,0x64dd,0x5a0c,0)],
    [(0xe3b3,0xe20d,0xe20a,0),(0xe901,0xb2a2,0xa9e5,0xeff4),(0xc08b,0x7f7f,0x755c,0)],
    [(0xd9a0,0xcc3e,0xca17,0),(0xd8de,0x9bf4,0x9284,0),(0xaeb7,0x6dab,0x63dc,0)],
    [(0xd163,0xb529,0xb0ca,0),(0xc569,0x8838,0x7f0e,0)],
    [(0xcaf1,0xa1ca,0x9ba7,0),(0xb540,0x7842,0x6f6a,0)],
    [(0xc643,0x91ee,0x8a67,0)],
    [(0xbd7e,0x849f,0x7cb5,0)]],?_⟩
  decide +kernel

lemma test24z2 : Willow.Trial 24 2 4 0 (Tundra.gate 24 2) := by
  refine ⟨0x278d0,0x13ba0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12e07,0xf93f,0xf088,0),(0xf97a,0xbe6a,0xb4f6,0),(0xce10,0x8e4d,0x8461,0),(0xab03,0x67cb,0x5d95,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11e27,0x11d86,0x11d85,0),(0x1200a,0xf2db,0xebc2,0),(0xf488,0xbc01,0xb364,0),(0xcb31,0x8e73,0x856d,0),(0xaa0b,0x6a34,0x60ee,0)],
    [(0,0,0,0),(0x10b70,0x10a7a,0x10a79,0),(0x10e3a,0x109cd,0x1091c,0),(0x10a31,0xd581,0xcd8f,0),(0xdd8a,0xa439,0x9bce,0),(0xb957,0x7c97,0x73e0,0),(0x9cf6,0x5dbb,0x54d5,0)],
    [(0,0,0,0),(0xfcb5,0xfb68,0xfb67,0x1053a),(0x10060,0xebea,0xe8da,0),(0xf174,0xbbb1,0xb3e5,0),(0xca1b,0x908e,0x8867,0),(0xaacd,0x6e7b,0x661b,0)],
    [(0,0,0,0),(0xefff,0xee5c,0xee59,0xfa61),(0xf488,0xd249,0xcd5e,0),(0xdc61,0xa625,0x9e8f,0),(0xba0f,0x80bf,0x78e6,0),(0x9f72,0x63eb,0x5be8,0)],
    [(0,0,0,0),(0xe53e,0xe344,0xe341,0xf16f),(0xeaa2,0xbca5,0xb64b,0),(0xcac8,0x9493,0x8d41,0),(0xad45,0x7495,0x6d11,0)],
    [(0,0,0,0),(0xdc63,0xd0cb,0xcf34,0xea5e),(0xdd01,0xaa01,0xa338,0),(0xbc82,0x86bf,0x7fbb,0),(0xa39e,0x6be2,0x64b8,0)],
    [(0,0,0,0),(0xd563,0xbd83,0xba5f,0xe525),(0xcd34,0x9a76,0x93f1,0),(0xb171,0x7c7a,0x75c9,0)],
    [(0,0,0,0),(0xd033,0xadda,0xa97f,0),(0xc0ae,0x8e91,0x8857,0),(0xa97b,0x759e,0x6f42,0)],
    [(0xc416,0xc0c2,0xc06e,0),(0xcccd,0xa1a1,0x9c5b,0),(0xb752,0x8628,0x803e,0)],
    [(0xc19b,0xb351,0xb197,0),(0xc693,0x982e,0x92b4,0),(0xb10b,0x811a,0x7b82,0)],
    [(0xc0dd,0xa924,0xa661,0),(0xbeea,0x919a,0x8c6d,0)],
    [(0xc1d9,0xa234,0x9ea7,0),(0xba52,0x8e56,0x8978,0)],
    [(0xc48e,0x9e69,0x9a48,0)],
    [(0xc556,0x9d52,0x9922,0)]],?_⟩
  decide +kernel

lemma test24z3 : Willow.Trial 24 3 8 20 (Tundra.gate 24 3) := by
  refine ⟨0x2a3c8,0x13d30,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x13a34,0x10a05,0x1033f,0),(0x10f97,0xdb2f,0xd3fc,0),(0xedc1,0xb640,0xaec5,0),(0xd412,0x9a5d,0x92b5,0),(0xc20f,0x86e3,0x7f20,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12310,0x12250,0x1224f,0),(0x124fe,0xffea,0xfb01,0x12b89),(0x10742,0xd563,0xceed,0),(0xe79b,0xb30a,0xac5a,0),(0xcff1,0x997c,0x92a6,0),(0xbfd4,0x8825,0x813a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd8f2,0xa4f7,0x9e96,0),(0xc60f,0x90a8,0x8a2c,0),(0xba84,0x8447,0x7dbd,0)]],?_⟩
  decide +kernel
end Reed

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Birch
variable {C L F : Finset V} {B m n K D p q u : ℕ}

lemma card_sum {T : Type} {P : Finset T} {U : V → Finset T}
    (sub : ∀ i ∈ X,U i ⊆ P)
    (sep : ∀ i ∈ X,∀ j ∈ X,i ≠ j → ∀ c ∈ U i, c ∈ U j → ∀ d ∈ U i,d ∈ U j → c=d) :
    (∑ i ∈ X,(U i).card*((U i).card-1)) ≤ P.card*(P.card-1) := by
  classical
  have dis : Set.PairwiseDisjoint (↑X:Set V) (fun i => (U i).offDiag) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    obtain ⟨a,b,c⟩ := mem_offDiag.mp ei
    obtain ⟨d,f,_⟩ := mem_offDiag.mp ej
    exact c (sep i hi j hj ne _ a d _ b f)
  have le : X.biUnion (fun i => (U i).offDiag) ⊆ P.offDiag := by
    intro e he
    obtain ⟨i,hi,k⟩ := mem_biUnion.mp he
    exact offDiag_mono (sub i hi) k
  have h := card_le_card le
  rw [card_biUnion dis] at h
  simpa only [Nat.mul_sub_left_distrib,mul_one,offDiag_card] using h

lemma pair_cover (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (out : x ∉ C) (dj : Disjoint C X) (abs : x ∉ X) :
    (∑ i ∈ X,(deg G C i-1)*(deg G C i-2)) ≤
      (C.card-deg G C x)*((C.card-deg G C x)-1) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega
  let D i := W i \ W x
  have l (i) (hi : i ∈ X) : deg G C i-1 ≤ (D i).card := by
    have u : (W i ∩ W x).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have v := disjoint_right.mp dj hi
      have e : i ≠ x := fun g => abs (g ▸ hi)
      exact unique i x _ _
        (edge _ v _ out e _ (mem_inter.mp hy).1 (mem_inter.mp hy).2)
        (edge _ v _ out e _ (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    have t := card_sdiff_add_card_inter (W i) (W x)
    have a := ext i (disjoint_right.mp dj hi)
    unfold D
    omega
  have t := card_sum (P:=A\W x) (X:=X) (U:=D) (fun _ _ =>
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)) (by
      intro i hi j hj ne a ai aj b bi bj
      have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
      exact unique i j _ _ (g _ (mem_sdiff.mp ai).1 (mem_sdiff.mp aj).1)
        (g _ (mem_sdiff.mp bi).1 (mem_sdiff.mp bj).1))
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul (l i hi) (show deg G C i-2 ≤ (D i).card-1 by
    have := l i hi;omega)) (le_trans t ?_)
  have h := ext _ out
  unfold G at h
  have q := card_sdiff_add_card_eq_card (show W x ⊆ A from filter_subset ..)
  apply Nat.mul_le_mul <;> omega


lemma affine (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (lc : L ⊆ C) (hi : x ∈ X\C)
    (size : ∀ j ∈ L,(block G X j\C).card=K)
    (floor : ∀ j ∈ L,s ≤ cnt G (block G X j\C) C)
    (ok : ∀ t ≤ C.card,(p*t-q)*t ≤ u*(t-1)*(t-2)) :
    L.card*(p*s-q*K) ≤ u*(C.card-deg G C x)*((C.card-deg G C x)-1)+
      min L.card (deg G C x)*(p*deg G C x-q) := by
  let R := X\C
  let w i := p*deg G C i-q
  have row (j : V) (hj : j ∈ L) : p*s-q*K ≤ ∑ i ∈ block G X j\C,w i := by
    apply Nat.sub_le_iff_le_add.mpr
    have a := Nat.mul_le_mul_left p (floor j hj)
    apply a.trans
    rw [cnt,mul_sum,← size j hj,Nat.mul_comm q,← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    unfold w
    omega
  have equal (j : V) (hj : j ∈ L) : block G X j\C = R.filter (G.Adj j) := by
    ext i
    simp only [block,mem_sdiff,mem_insert,mem_filter,R]
    constructor
    · rintro ⟨e|⟨a,b⟩,g⟩
      · exact False.elim (g (e ▸ lc hj))
      exact ⟨⟨a,g⟩,b⟩
    rintro ⟨⟨a,g⟩,b⟩
    exact ⟨Or.inr ⟨a,b⟩,g⟩
  have sum : L.card*(p*s-q*K) ≤ ∑ i ∈ R,deg G L i*w i := by
    rw [← smul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum row) ?_
    rw [sum_congr rfl (fun j hj => by rw [equal j hj,sum_filter]),sum_comm]
    apply sum_le_sum
    intro i _
    rw [deg,← smul_eq_mul,← sum_const,sum_filter]
    exact le_of_eq (sum_congr rfl fun j _ => by simp only [adj_comm (G:=G) (v:=j)])
  have l (i : V) : deg G L i ≤ min L.card (deg G C i) := by
    exact le_min (card_filter_le ..) (card_le_card (filter_subset_filter _ lc))
  have b := pair_cover (X:=R.erase x) pal cl n (mem_sdiff.mp hi).2
    (disjoint_sdiff_self_right.mono_right (erase_subset ..)) (notMem_erase _ _)
  rw [← add_sum_erase R _ hi,add_comm] at sum
  apply sum.trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (l _))
  refine le_trans ?_ (show u*((∑ i ∈ R.erase x,(deg G C i-1)*(deg G C i-2))) ≤ _
    from (Nat.mul_le_mul_left u b).trans_eq (mul_assoc ..).symm)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right (w i) (le_trans (l i) (min_le_right ..))).trans
    ((Nat.mul_comm _ _).le.trans (ok _ (card_filter_le ..)))

end Birch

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

namespace Willow
open Local617 Quartz Gem
variable {N : SimpleGraph V} {Z H I : ℕ} {pay : Gate}

theorem rich_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I := by
  intro wc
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
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)


lemma rich_clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact rich_cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact rich_cluster P za ok hi j l


end Willow

namespace Maple
open Local617 Quartz Gem Cedar
variable {N : SimpleGraph V} {Z H I m n T d E S : ℕ} {pay : Gate} {i : V}

def Economy (r Z I H S T d E : ℕ) : Prop :=
  H ≤ d ∧ d < r-1 ∧ d+T=r-1 ∧ (I=0 ∨ E<I) ∧
    T+Z ≤ S ∧ S ≤ (Z+1)*T ∧ 2*S ≤ 2*(r-1)+Z*(Z+1) ∧
    (d ≤ E ∨ 2*S ≤ 2*d+(Z+1)*(Z+2)) ∧
    ∀ n, n ≤ max 1 (r-1-E) → ∀ p q u : ℕ,
      (∀ t ≤ r-1,(p*t-q)*t ≤ u*(t-1)*(t-2)) →
      n*(p*S-q*(Z+1)) ≤ u*d*(d-1)+min n T*(p*T-q)

lemma orbit_sum (O : Orbit N X C Y F r Z H) : cnt N F C + miss N C F=(r-1)*(Z+1) := by
  rw [cnt,miss,← sum_add_distrib,← O.count,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [show Gem.holes N C i = deg Nᶜ C i from Pool.card_holes ..,
    deg_compl N (disjoint_left.mp O.sides hi)]
  have := O.size
  omega

lemma tax_eq (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z) :
    ↑(∑ j ∈ C,Willow.tax N X r Z j) = ∑ j ∈ C,excess N X r Z j := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [Willow.tax,excess,Nat.cast_sub (P.mi j (A.sub hj))]
  push_cast
  rfl

theorem harvest (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z)
    (cheap : Willow.Local N X C r Z I) :
    ∃ Y F i S T d,∃ E : ℕ,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay ∧
      i ∈ F ∧ Gem.holes N C i=d ∧ (∀ j ∈ F,d ≤ Gem.holes N C j) ∧
      (E:ℝ) = ∑ j ∈ C,excess N X r Z j ∧ S = cnt N F C ∧ Economy r Z I H S T d E := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  have best : Best N X C (block N X i) (block N X i\C) r Z H := by
    refine ⟨O,?_⟩
    intro j hj
    let D := Pool.holes (fromGraph N) C j
    have dc : D ⊆ C := filter_subset ..
    by_cases f : ∀ k ∈ D,(1:ℝ) ≤ excess N X r Z k
    · left
      change (D.card:ℝ) ≤ _
      have u : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,excess N X r Z k := sum_le_sum f
      simp only [sum_const,nsmul_eq_mul,mul_one] at u
      exact u.trans (sum_le_sum_of_subset_of_nonneg dc fun k hk _ => excess_nn P.mi k (A.sub hk))
    push Not at f
    obtain ⟨k,hk,w⟩ := f
    have kc := dc hk
    have u : (block N X k).card=r+Z := by
      rw [block_card]
      have lo := P.mi k (A.sub kc)
      unfold excess at w
      have d : deg N X k+1 < 1+(r+Z) := by exact_mod_cast (sub_lt_iff_lt_add.mp w)
      omega
    have no : j ∉ block N X k := by
      rw [← fromGraph_row N (A.sub kc)]
      exact fun h => (mem_filter.mp hk).2 ((fromGraph N).sym (mem_filter.mp h).2)
    have up := added P (orbit P A kc u) no
    have t := top k (mem_filter.mpr ⟨kc,u⟩)
    right
    omega

  let F := block N X i\C
  let E := ∑ j ∈ C,Willow.tax N X r Z j
  have count : F.card = Z+1 := O.count
  have sz := O.size
  have sum := orbit_sum O
  have e : (E:ℝ) = ∑ j ∈ C,excess N X r Z j := tax_eq P A
  obtain ⟨x,hx,minx⟩ := F.exists_min_image (Gem.holes N C) (card_pos.mp (by omega))
  have f (j) (hj : j ∈ F) : deg N C j + Gem.holes N C j=C.card := by
    rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,
      deg_compl N (disjoint_left.mp O.sides hj)]
  have h := f x hx
  refine ⟨_,_,x,_,deg N C x,_,E,best,P.stop _ (A.sub ic) s,hx,rfl,minx,e,rfl,
    O.small _ hx,by have := O.large _ hx; omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact cheap.imp_right (fun w => Nat.cast_lt.mp (e.trans_lt w))
  · change _ ≤ ∑ j ∈ F,deg N C j
    rw [← add_sum_erase F _ hx]
    apply Nat.add_le_add_left
    have p : Z=(F.erase x).card := by have := card_erase_add_one hx; omega
    rw [p,← mul_one (F.erase x).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have g := (mem_erase.mp hj).2
    have := f j g
    have := O.large _ g
    omega
  · rw [← O.count,← smul_eq_mul,← sum_const,cnt]
    apply sum_le_sum
    intro j hj
    have := f j hj
    have := minx j hj
    omega
  · have g := O.amount
    unfold miss at sum
    linarith only [g,sum]
  · rcases best.gain _ hx with a|a
    · exact Or.inl (Nat.cast_le.mp (a.trans_eq e.symm))
    right
    linarith only [sum,a]
  intro n hn p q u ok
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := P.mi _ (A.sub c)
    unfold Willow.tax
    omega
  have nl : n ≤ L.card := by
    have := card_sdiff_add_card_eq_card lc
    have := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨R,rl,rr⟩ := L.exists_subset_card_eq nl
  have aux (j) (hj : j ∈ R) := orbit P A (lc (rl hj)) (mem_filter.mp (rl hj)).2
  rw [← rr,← show C.card-deg N C x=Gem.holes N C x by omega]
  apply Birch.affine P.core.pal (fun i hi j hj ne => (A.cl _ hi _ hj).resolve_left ne)
    A.size (rl.trans lc) (mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩)
    (fun j hj => (aux j hj).count) _ (by rw [show C.card=r-1 by omega]; exact ok)
  intro j hj
  have := orbit_sum (aux j hj)
  have := top j (rl hj)
  omega


def Offer (r Z H S d E : ℕ) (pay : Gate) : Prop :=
  ∀ {V : Type} [Fintype V] {N : SimpleGraph V} {X C Y F : Finset V}
    {a : ℕ} {δ : ℝ} {i : V},
    Pivot N X r Z H a δ pay → Orbit N X C Y F r Z H →
    Stop (fromGraph N) Y (excess N X r Z) δ Z pay →
    i ∈ F → Gem.holes N C i=d → (∀ j ∈ F,d ≤ Gem.holes N C j) →
    (E:ℝ) = ∑ j ∈ C,excess N X r Z j → S = cnt N F C → False

variable {L M e : ℕ}

lemma afford (l : L ≤ d) (ms : M+S ≤ (r-1)*(Z+1)) (le : e ≤ E)
    (ok : Elm.Flat r Z H L M e pay) : Offer r Z H S d E pay := by
  intro V _ N X C Y F a δ i P O s _ _ lo fund sum
  have h := orbit_sum O
  exact Elm.flat P O s (fun j hj => l.trans (lo j hj)) (by omega)
    ((Nat.cast_le.mpr le).trans_eq fund) ok

lemma spear (le : e ≤ E) (ok : Elm.Single r Z H d e pay) :
    Offer r Z H S d E pay := by
  intro V _ N X C Y F a δ i P O s hi eq _ fund _
  exact Elm.single P O s hi eq ((Nat.cast_le.mpr le).trans_eq fund) ok

def line (r Z n d m p q u : ℕ) : Bool :=
  (List.range r).all (fun t => decide ((p*t-q)*t ≤ u*(t-1)*(t-2))) &&
  decide (u*d*(d-1)+min n (r-1-d)*(p*(r-1-d)-q) < n*(p*(m+1)-q*(Z+1)))

lemma crop {p q u : ℕ} (b : Economy r Z I H S T d E)
    (l : n ≤ max 1 (r-1-E)) (v : line r Z n d m p q u) : S ≤ m := by
  rw [line,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  obtain ⟨_,f,h,_,_,_,_,_,bound⟩ := b
  rw [show r-1-d=T by omega] at v
  have g := bound n l p q u (fun t ht => of_decide_eq_true (v.1 _ (List.mem_range.mpr (by omega))))
  by_contra! z
  exact v.2.not_ge ((Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left p z) _)).trans g)

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Willow.Trial r Z H I pay ∧ Willow.choice r Z I ∧
    (Elm.Close r Z H pay ∨ ∀ S T d E, Economy r Z I H S T d E → Offer r Z H S d E pay)

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h,l⟩ := Willow.rich_clump P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,lo,b,t,e⟩ := harvest P h l
  rcases c with c|c
  · exact c P o s
  exact c S T d E e P o.toOrbit s hi di lo b t


open Elm (old basic twins special)

lemma plan34 (p : 1 ≤ Z) (q : Z*(Z+3) < 34) : Plan 34 Z (Tundra.gate 34 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test34z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xb77) (n:=505) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test34z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xac2) (n:=478) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test34z3,by decide +kernel,?_⟩
    left
    exact basic (M:=93) (by decide) ⟨0x11796,0xdf37,0x9ce,464,0x2a2240,by decide +kernel⟩
  · refine ⟨15,0,Or.inr (by decide +kernel),Reed.test34z4,by decide +kernel,?_⟩
    left
    exact basic (M:=122) (by decide) ⟨0x11a59,0x8236,0x8b8,287,0x340889,by decide +kernel⟩

lemma plan33 (p : 1 ≤ Z) (q : Z*(Z+3) < 33) : Plan 33 Z (Tundra.gate 33 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test33z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xbd0) (n:=522) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test33z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb01) (n:=502) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test33z3,by decide +kernel,?_⟩
    left
    exact basic (M:=90) (by decide) ⟨0x119ba,0xdf37,0x993,522,0x28ef36,by decide +kernel⟩
  · refine ⟨16,0,Or.inr (by decide +kernel),Reed.test33z4,by decide +kernel,?_⟩
    left
    exact basic (M:=118) (by decide) ⟨0x11d14,0x7a12,0x76b,384,0x32d995,by decide +kernel⟩

lemma plan32 (p : 1 ≤ Z) (q : Z*(Z+3) < 32) : Plan 32 Z (Tundra.gate 32 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test32z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xc2e) (n:=540) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test32z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb31) (n:=535) (by decide +kernel)
  · refine ⟨8,0,Or.inr (by decide +kernel),Reed.test32z3,by decide +kernel,?_⟩
    left
    exact basic (M:=87) (by decide) ⟨0x11c15,0xc350,0xa0d,473,0x27bcb9,by decide +kernel⟩
  · refine ⟨15,12,Or.inr (by decide +kernel),Reed.test32z4,by decide +kernel,?_⟩
    left
    exact twins (M:=114) (m:=117) (by decide) (by decide)
      ⟨0x10a6c,0x8236,0x919,325,0x51bdc4,by decide +kernel⟩
      ⟨0x1201d,0x8236,0x9ae,301,0x31aca7,by decide +kernel⟩

lemma plan31 (p : 1 ≤ Z) (q : Z*(Z+3) < 31) : Plan 31 Z (Tundra.gate 31 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test31z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xc92) (n:=560) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test31z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb45) (n:=578) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test31z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 9 ≤ d
    · exact afford (e:=0) (L:=9) (M:=84) (by omega) (by omega) (by omega) ⟨0x11eb0,0xad9d,0xa42,454,0x268ad6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 20
      · have red := crop (m:=34) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=86) (by omega) (by omega) (by omega) ⟨0x11eb0,0xdf37,0xa89,548,0x268ad6,by decide +kernel⟩
      exact afford (e:=21) (L:=7) (M:=84) (by omega) (by omega) (by omega) ⟨0x10b20,0xdf37,0xa94,533,0x41d84a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 21
      · have red := crop (m:=35) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=85) (by omega) (by omega) (by omega) ⟨0x11eb0,0xc350,0xa7a,491,0x268ad6,by decide +kernel⟩
      exact afford (e:=22) (L:=8) (M:=84) (by omega) (by omega) (by omega) ⟨0x10683,0xc350,0xa94,497,0x48583e,by decide +kernel⟩
  · refine ⟨14,12,Or.inr (by decide +kernel),Reed.test31z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 23 ≤ d
    · exact afford (e:=0) (L:=23) (M:=115) (by omega) (by omega) (by omega) ⟨0x1237e,0x54ec,0xad9,132,0x30828c,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=14) (M:=121) (by omega) (by omega) (by omega) ⟨0x1237e,0x8b83,0xd90,248,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=15) (M:=120) (by omega) (by omega) (by omega) ⟨0x1237e,0x8236,0xd05,239,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=16) (M:=119) (by omega) (by omega) (by omega) ⟨0x1237e,0x7a12,0xc85,232,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=17) (M:=118) (by omega) (by omega) (by omega) ⟨0x1237e,0x72e4,0xc0e,227,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=18) (M:=117) (by omega) (by omega) (by omega) ⟨0x1237e,0x6c82,0xba0,223,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=19) (M:=116) (by omega) (by omega) (by omega) ⟨0x1237e,0x66cc,0xb39,216,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=20) (M:=115) (by omega) (by omega) (by omega) ⟨0x1237e,0x61a8,0xad9,213,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=21) (M:=114) (by omega) (by omega) (by omega) ⟨0x1237e,0x5d02,0xa80,219,0x30828c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=36) (n:=22) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=22) (M:=114) (by omega) (by omega) (by omega) ⟨0x1237e,0x58c8,0xa80,189,0x30828c,by decide +kernel⟩
      exact afford (e:=9) (L:=22) (M:=113) (by omega) (by omega) (by omega) ⟨0x1131d,0x58c8,0xa2c,190,0x46ec04,by decide +kernel⟩

lemma plan30 (p : 1 ≤ Z) (q : Z*(Z+3) < 30) : Plan 30 Z (Tundra.gate 30 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test30z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x126ec) (m:=0xcfd) (n:=587) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test30z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xae7) (n:=648) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test30z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · exact afford (e:=0) (L:=10) (M:=81) (by omega) (by omega) (by omega) ⟨0x12195,0x9c40,0xa07,474,0x2559c9,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 17
      · have red := crop (m:=32) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=84) (by omega) (by omega) (by omega) ⟨0x12195,0xdf37,0xb09,565,0x2559c9,by decide +kernel⟩
      exact afford (e:=18) (L:=7) (M:=81) (by omega) (by omega) (by omega) ⟨0x10f5c,0xdf37,0xad0,552,0x3ce51a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=33) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=83) (by omega) (by omega) (by omega) ⟨0x12195,0xc350,0xae1,514,0x2559c9,by decide +kernel⟩
      exact afford (e:=19) (L:=8) (M:=81) (by omega) (by omega) (by omega) ⟨0x10ae6,0xc350,0xadc,508,0x42b502,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=34) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=9) (M:=82) (by omega) (by omega) (by omega) ⟨0x12195,0xad9d,0xa90,483,0x2559c9,by decide +kernel⟩
      exact afford (e:=19) (L:=9) (M:=81) (by omega) (by omega) (by omega) ⟨0x10835,0xad9d,0xadc,473,0x463a2e,by decide +kernel⟩
  · refine ⟨13,12,Or.inr (by decide +kernel),Reed.test30z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 23 ≤ d
    · exact afford (e:=0) (L:=23) (M:=115) (by omega) (by omega) (by omega) ⟨0x12748,0x54ec,0xcee,143,0x2f5bb0,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=13) (M:=117) (by omega) (by omega) (by omega) ⟨0x12748,0x963e,0xe0e,252,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=14) (M:=116) (by omega) (by omega) (by omega) ⟨0x12748,0x8b83,0xd78,246,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=15) (M:=115) (by omega) (by omega) (by omega) ⟨0x12748,0x8236,0xcee,243,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=16) (M:=114) (by omega) (by omega) (by omega) ⟨0x12748,0x7a12,0xc6f,242,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=17) (M:=113) (by omega) (by omega) (by omega) ⟨0x12748,0x72e4,0xbf9,238,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=18) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x6c82,0xad8,286,0x2f5bb0,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=33) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=19) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x66cc,0xb3d,254,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=9) (L:=19) (M:=111) (by omega) (by omega) (by omega) ⟨0x1166d,0x66cc,0xb25,211,0x44ac9a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · have red := crop (m:=33) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=20) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x61a8,0xb8a,224,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=8) (L:=20) (M:=110) (by omega) (by omega) (by omega) ⟨0x11802,0x61a8,0xac6,188,0x42a9b9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · have red := crop (m:=33) (n:=23) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=21) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x5d02,0xb8b,211,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=7) (L:=21) (M:=109) (by omega) (by omega) (by omega) ⟨0x119af,0x5d02,0xa6d,164,0x4088a4,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=33) (n:=25) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=22) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x58c8,0xb8b,165,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=5) (L:=22) (M:=110) (by omega) (by omega) (by omega) ⟨0x11d67,0x58c8,0xac6,142,0x3bd176,by decide +kernel⟩

lemma plan29 (p : 1 ≤ Z) (q : Z*(Z+3) < 29) : Plan 29 Z (Tundra.gate 29 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test29z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=27) (by omega) (by omega) (by omega) ⟨0x1296b,0x9c40,0xd6f,618,0x171cbd,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x127f8,0x6459,0x1818d,0x18e30b,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x1280c,0x506d,0x16cf8,0x18cac2,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test29z2,by decide +kernel,?_⟩
    left
    exact old (L:=7) (A:=0x124f8) (m:=0xc74) (n:=508) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test29z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 12 ≤ d
    · exact afford (e:=0) (L:=12) (M:=78) (by omega) (by omega) (by omega) ⟨0x124d0,0x8236,0x981,488,0x2429da,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=30) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=82) (by omega) (by omega) (by omega) ⟨0x124d0,0xdf37,0xb7d,589,0x2429da,by decide +kernel⟩
      by_cases cost14 : E ≤ 20
      · have red := crop (m:=33) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=14) (L:=7) (M:=79) (by omega) (by omega) (by omega) ⟨0x11553,0xdf37,0xab3,621,0x369dd7,by decide +kernel⟩
      exact afford (e:=21) (L:=7) (M:=78) (by omega) (by omega) (by omega) ⟨0x10dd1,0xdf37,0xaea,595,0x3fa493,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=31) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=81) (by omega) (by omega) (by omega) ⟨0x124d0,0xc350,0xb36,544,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=8) (M:=78) (by omega) (by omega) (by omega) ⟨0x10ffb,0xc350,0xb29,519,0x3d0911,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=32) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=9) (M:=80) (by omega) (by omega) (by omega) ⟨0x124d0,0xad9d,0xa94,531,0x2429da,by decide +kernel⟩
      exact afford (e:=17) (L:=9) (M:=78) (by omega) (by omega) (by omega) ⟨0x10c18,0xad9d,0xb29,485,0x41b860,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=32) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=10) (M:=80) (by omega) (by omega) (by omega) ⟨0x124d0,0x9c40,0xba4,424,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=10) (M:=78) (by omega) (by omega) (by omega) ⟨0x10b89,0x9c40,0xb29,450,0x42644d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=33) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=79) (by omega) (by omega) (by omega) ⟨0x124d0,0x8e0c,0xaf1,431,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=11) (M:=78) (by omega) (by omega) (by omega) ⟨0x109ed,0x8e0c,0xb29,417,0x4456c5,by decide +kernel⟩
  · refine ⟨15,5,Or.inr (by decide +kernel),Reed.test29z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 22 ≤ d
    · exact afford (e:=0) (L:=22) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x58c8,0xcd5,101,0x2e3923,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=15) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x8236,0x8da,469,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=27) (n:=24) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=16) (M:=113) (by omega) (by omega) (by omega) ⟨0x12b8b,0x7a12,0xe95,200,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=28) (n:=24) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=17) (M:=112) (by omega) (by omega) (by omega) ⟨0x12b8b,0x72e4,0xdf3,201,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=28) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=18) (M:=112) (by omega) (by omega) (by omega) ⟨0x12b8b,0x6c82,0xdf3,187,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=29) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=19) (M:=111) (by omega) (by omega) (by omega) ⟨0x12b8b,0x66cc,0xd5e,195,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=30) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=20) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x61a8,0xc7c,236,0x2e3923,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=30) (n:=26) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=21) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x5d02,0xcd5,202,0x2e3923,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=31) (n:=25) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=3) (L:=21) (M:=109) (by omega) (by omega) (by omega) ⟨0x12528,0x5d02,0xc57,145,0x35a19a,by decide +kernel⟩
      have red := crop (m:=32) (n:=24) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
      exact afford (e:=4) (L:=21) (M:=108) (by omega) (by omega) (by omega) ⟨0x1230a,0x5d02,0xbe2,186,0x38187d,by decide +kernel⟩

lemma checked (hr : 29 ≤ r) (ur : r < 35) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  interval_cases r
  · exact plan29 p q
  · exact plan30 p q
  · exact plan31 p q
  · exact plan32 p q
  · exact plan33 p q
  · exact plan34 p q

theorem impossible (c₄ : Tundra.Four) (c₅ : Tundra.Five) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 29 ≤ r) (ur : r < 35) : False := by
  have lo := M.lo
  have rp : (29:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (Tundra.certify c₄ c₅) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem twentyNine (c₄ : Tundra.Four) (c₅ : Tundra.Five) (r : ℕ) (hr : 29 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible c₄ c₅ M hr ur


end Maple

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

namespace Ash
open Local617 Quartz Gem Sprig Maple Wall Flower
variable {N : SimpleGraph V} {Z H I m n T d E S b h U M : ℕ} {pay : Gate} {i : V}

structure Lines where
  x : ℕ
  dx : ℕ
  y : ℕ
  dy : ℕ
  z : ℕ
  dz : ℕ

def atRow (b f k m : ℕ) (l : Lines) : Bool :=
  let h := 0x186a0*k
  let t := b-f
  let u := l.x+l.dx*(k*t)-l.dx*m
  let r := h*b+(b*u-h)*f
  decide (f ≤ b ∧ l.dx*m ≤ l.x+l.dx*(k*t) ∧ h ≤ b*u ∧
    h*h*t+l.dy*m*r ≤ (l.y+l.dy*(k*t))*r ∧
    h*b*u+l.dz*m*r ≤ (l.z+l.dz*(k*t))*r)

def evalLine (k m v w t : ℕ) : ℝ :=
  (↑v+(w:ℝ)*((k:ℝ)*t-m))/(0x186a0*k)

lemma row_valid {f : ℕ} {l : Lines} (pb : 0 < (b:ℝ)) (pk : 0 < k)
    (test : atRow b f k m l) :
    let y := evalLine k m l.x l.dx (b-f)
    1/(b:ℝ) ≤ y ∧ 1-(f:ℝ)*Flower.fee b f y ≤ evalLine k m l.y l.dy (b-f) ∧
      Flower.fee b f y ≤ evalLine k m l.z l.dz (b-f) := by
  unfold atRow at test
  obtain ⟨fb,j,x,y,z⟩ := of_decide_eq_true test
  rify [j,x] at y z
  rify [j] at x
  intro u
  have a : 1/(b:ℝ) ≤ u := by
    unfold u evalLine
    rw [div_le_div_iff₀ pb (by positivity)]
    linarith only [x]
  have t : 0 < 1+(u-1/b)*(f:ℝ) := by
    have := sub_nonneg.mpr a
    positivity
  refine ⟨a,?_,?_⟩
  · rw [sub_le_comm,Flower.fee,← mul_div_assoc,le_div_iff₀ t]
    unfold u evalLine
    rw [Nat.cast_sub fb] at y ⊢
    field_simp
    linarith only [y]
  rw [Flower.fee,div_le_iff₀ t]
  unfold u evalLine
  field_simp
  linarith only [z]

lemma sum_valid (v e : ℕ) {t : V → ℕ} (z : F.card=k) (pk : 0 < k)
    (t₁ : ∑ i ∈ F,t i ≤ m) :
    (∑ i ∈ F,evalLine k m v e (t i)) ≤ unit v := by
  simp only [evalLine,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,z,← Nat.cast_sum]
  rw [div_le_iff₀ (by positivity),unit]
  have g := Nat.cast_le (α:=ℝ) |>.mpr t₁
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (e:ℝ)*k by positivity)]


def depth (G : Web V) (C : Finset V) (i : V) := (Pool.holes G C i).card

lemma piece {l : Lines} (G : Web V) (C : Finset V) (pb : 0 < (C.card:ℝ))
    (z : F.card=k) (pk : 0 < k) (s : (∑ i ∈ F,(C.card-depth G C i)) ≤ m)
    (ok : ∀ i ∈ F,atRow C.card (depth G C i) k m l) :
    ∃ y : V → ℝ,(∀ i ∈ F,1/(C.card:ℝ) ≤ y i) ∧ (∑ i ∈ F,y i) ≤ unit l.x ∧
      (∑ i ∈ F,(1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (y i))) ≤ unit l.y ∧
      (∑ i ∈ F,Flower.fee C.card (depth G C i) (y i)) ≤ unit l.z := by
  have v (i) (hi : i ∈ F) := row_valid pb pk (ok i hi)
  exact ⟨fun i => evalLine k m l.x l.dx (C.card-depth G C i),fun i hi => (v i hi).1,
    sum_valid _ _ z pk s,
    (sum_le_sum fun i hi => (v i hi).2.1).trans (sum_valid _ _ z pk s),
    (sum_le_sum fun i hi => (v i hi).2.2).trans (sum_valid _ _ z pk s)⟩

lemma bunch [Fintype V] {u : V → ℝ} {c p : ℝ} (m : Weights G Y F C δ u)
    (amount : (∑ i ∈ F,(1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (u i))) ≤
      F.card-p)
    (load : (∑ i ∈ F,Flower.fee C.card (depth G C i) (u i)) ≤ c) :
    Bunch G Y F C δ c p := by
  have s : Scatter (Flower.batch G F C u) F C c := by
    refine ⟨fun _ h => (Pool.edges_mem h).1,fun _ h => (Pool.edges_mem h).2.1,?_⟩
    intro j hj
    rw [Arcs.pay,Arcs.both,Pi.add_apply]
    simp only [Flower.batch,Pool.left,Pool.right,ite_eq_left hj,
      ite_eq_right (disjoint_right.mp m.group.dis hj),zero_add]
    refine (sum_le_sum fun i hi => ?_).trans load
    unfold Pool.val
    split
    · have w := sub_nonneg.mpr (m.price i hi)
      exact div_nonneg (m.pos.nn i hi) (by positivity)
    exact le_rfl
  refine ⟨_,inferInstance,_,s,m.valid,?_⟩
  rw [← s.front_sum m.group.dis]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at amount
  rw [sum_congr rfl (fun i hi => m.pay_high hi)]
  unfold depth at amount
  linarith only [amount]


lemma tail (O : Orbit N X C Y F r Z H) (hi : i ∈ F) (eq : Gem.holes N C i=d)
    (sum : cnt N F C=S) (amt : S+d ≤ (r-1)+m) :
    (F.erase i).card=Z ∧ (∑ j ∈ F.erase i,(C.card-Gem.holes N C j)) ≤ m ∧
      ∀ j ∈ F,j ≠ i → C.card-Gem.holes N C j + Z ≤ m+1 := by
  let R := F.erase i
  let t j := C.card-Gem.holes N C j
  have card : R.card=Z := by
    have a := card_erase_add_one hi
    rw [O.count] at a
    unfold R
    omega
  have f (j) (hj : j ∈ F) : t j = deg N C j := by
    have w := deg_compl N (disjoint_left.mp O.sides hj)
    unfold t
    rw [show Gem.holes N C j = deg Nᶜ C j from Pool.card_holes ..]
    omega
  have q : (∑ j ∈ R,t j) ≤ m := by
    have h : (∑ j ∈ F,t j)=S := (sum_congr rfl f).trans sum
    rw [← add_sum_erase _ _ hi] at h
    change t i + (∑ j ∈ R,t j) = S at h
    have g : t i=C.card-d := by unfold t; rw [eq]
    have := O.size
    omega
  refine ⟨card,q,?_⟩
  intro j hj ne
  have jr : j ∈ R := mem_erase.mpr ⟨ne,hj⟩
  have k : (R.erase j).card ≤ ∑ v ∈ R.erase j,t v := by
    rw [← mul_one (R.erase j).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    have := O.large v (mem_erase.mp (mem_erase.mp hv).2).2
    unfold t
    omega
  rw [← add_sum_erase _ _ jr] at q
  change t j + Z ≤ m+1
  have := card_erase_add_one jr
  omega

lemma merge [Fintype V] (b : Pool.Batch G Y F C δ C.card)
    (hi : i ∈ F) {u v : V → ℝ} {p j c t : ℝ}
    (h : 1/(C.card:ℝ) ≤ v i)
    (a : 1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (v i) ≤ j)
    (l : Flower.fee C.card (depth G C i) (v i) ≤ t)
    (w : ∀ x ∈ F.erase i,1/(C.card:ℝ) ≤ u x)
    (s : (∑ x ∈ F.erase i,u x) ≤ 1-v i)
    (g : (∑ x ∈ F.erase i,(1-(depth G C x:ℝ)*Flower.fee C.card (depth G C x) (u x))) ≤
      F.card-p-j)
    (r : (∑ x ∈ F.erase i,Flower.fee C.card (depth G C x) (u x)) ≤ c-t) :
    Bunch G Y F C δ c p := by
  let y x := if x=i then v i else u x
  have yi : y i=v i := by simp [y]
  have yu (f : V → ℝ → ℝ) : (∑ x ∈ F,f x (y x)) =
      f i (v i) + ∑ x ∈ F.erase i,f x (u x) := by
    rw [← add_sum_erase _ _ hi,yi]
    exact congrArg (_ + ·) (sum_congr rfl fun x hx => by simp [y,(mem_erase.mp hx).1])
  have d : Weights G Y F C δ y := by
    refine ⟨b,?_,?_⟩
    · intro x hx
      by_cases e : x=i
      · rw [e,yi]; exact h
      rw [show y x=u x by simp [y,e]]
      exact w _ (mem_erase.mpr ⟨e,hx⟩)
    rw [yu (fun _ x => x)]
    linarith only [s]
  apply bunch d
  · rw [yu (fun x z => 1-(depth G C x:ℝ)*Flower.fee C.card (depth G C x) z)]
    linarith only [g,a]
  rw [yu (fun x z => Flower.fee C.card (depth G C x) z)]
  linarith only [r,l]


def data (r Z H d m e A U Q R J u : ℕ) (l : Lines) (pay : Gate) : Bool :=
  Elm.bill r Z H e A (R+l.z) J u pay && decide (Z+2 ≤ r ∧ U+l.x ≤ 0x186a0 ∧
    A+Q+l.y ≤ 0x186a0 ∧ (J=0 ∨ J+(R+l.z)*d ≤ 0x186a0*Z+A)) &&
  atRow (r-1) d 1 0 ⟨U,0,Q,0,R,0⟩ &&
  (List.range (r-1)).all fun f => decide (f < d ∨ d+f+1 < r-1 ∨ m+1 < r-1-f+Z) ||
    atRow (r-1) f Z m l

lemma head {Q R : ℕ} (pb : 0 < (b:ℝ)) (ok : atRow b d 1 0 ⟨U,0,Q,0,R,0⟩) :
    1/(b:ℝ) ≤ unit U ∧ 1-(d:ℝ)*Flower.fee b d (unit U) ≤ unit Q ∧
    Flower.fee b d (unit U) ≤ unit R := by
  simpa [evalLine,unit] using row_valid pb (by decide) ok

def Pass (r Z H d m e : ℕ) (pay : Gate) :=
  ∃ A U Q R J u l,data r Z H d m e A U Q R J u l pay

lemma best {e : ℕ} (amt : S+d ≤ (r-1)+m) (le : e ≤ E)
    (ok : Pass r Z H d m e pay) : Offer r Z H S d E pay := by
  obtain ⟨A,U,Q,R,J,u,l,test⟩ := ok
  simp only [data,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨⟨⟨bill,sz,uw,aq,j⟩,h0⟩,all⟩ := test
  intro V inst N X C Y F a δ i P O s hi eq lo fund sum
  refine Elm.stop P O s bill ?_ ((Nat.cast_le.mpr le).trans_eq fund)
    (j.imp id (fun g => ⟨i,hi,by rw [eq]; exact g⟩))
  have nz := P.nz
  have n := O.count
  have b := O.size
  have g := Oak.portion P O Subset.rfl Subset.rfl (by omega) (by omega)
  have bc : r-1=C.card := by omega
  rw [bc] at h0 all
  have di : depth (fromGraph N) C i=d := eq
  rw [← di] at h0
  obtain ⟨x,y,z⟩ := head g.pos h0
  obtain ⟨c,v,t⟩ := tail O hi eq sum.symm amt
  have good (j : V) (hj : j ∈ F.erase i) : atRow C.card (Gem.holes N C j) Z m l := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have u := all _ (List.mem_range.mpr (O.large j hj))
    rw [Bool.or_eq_true,decide_eq_true_eq] at u
    have := lo _ hj
    have := O.pair _ hi _ hj (Ne.symm ne)
    have := t _ hj ne
    exact u.resolve_left (by omega)
  obtain ⟨w,pwi,pw,pq,pr⟩ := piece (fromGraph N) C g.pos c nz v good
  apply merge g hi (v:=fun _ => unit U) x y z pwi (pw.trans _) (pq.trans _) (pr.trans _)
  · unfold unit
    rify at uw
    linarith only [uw]
  · rw [n]
    unfold unit
    rify at aq
    push_cast
    linarith only [aq]
  unfold unit
  push_cast
  linarith


open Elm (bill)
variable {B T R l A J u : ℕ}

def fork (B Z d l T R : ℕ) : Bool :=
  let a := B+(B-1)*d
  let c := Z*B+(B-Z)*l
  decide (0 < d ∧ 0 < l ∧ 0x186a0*B ≤ R*a ∧ 0x186a0*Z ≤ R*l ∧
    T*a*c ≤ 0x186a0*(B*d*c+Z*B*l*a))

lemma combine (p : 0 < Z) (u : Z ≤ B) (f : fork B Z d l T R)
    : 0 < d ∧ 0 < l ∧ 1 ≤ unit R*(1+(1-1/(B:ℝ))*d) ∧
      (Z:ℝ) ≤ unit R*l ∧ unit T ≤ star 1 B d+star Z B l := by
  unfold fork at f
  obtain ⟨pd,pl,i,j,g⟩ := of_decide_eq_true f
  have w : 1 ≤ B := by omega
  have z : 0 < (Z:ℝ) := by exact_mod_cast p
  have k : (Z:ℝ) ≤ B := by exact_mod_cast u
  have m : (1:ℝ) ≤ B := by exact_mod_cast w
  have pb : 0 < (B:ℝ) := z.trans_le k
  refine ⟨pd,pl,?_,?_,?_⟩
  · rify [w] at i
    unfold unit
    field_simp
    linarith only [i]
  · rify at j; unfold unit; linarith only [j]
  rify [u,w] at g
  have b := sub_nonneg.mpr k
  have h := sub_nonneg.mpr m
  have eq := Orchid.one_star (Z:=1) (l:=d) (by decide) w
  norm_num at eq
  rw [Orchid.one_star p u,eq,div_add_div,unit,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]
  all_goals positivity


def spike (r Z H d l E A R J u : ℕ) (pay : Gate) :=
   bill r Z H E A R J u pay && decide (Z+2 ≤ r ∧ (J=0 ∨ J+R*d ≤ 0x186a0*Z+A)) &&
   fork (r-1) Z d l (0x186a0*Z+A) R

def Single (r Z H d l E : ℕ) (pay : Gate) :=
  ∃ A R J u,spike r Z H d l E A R J u pay

lemma lone {e : ℕ} (amt : S+d ≤ (r-1)+m)
    (less : l+d+m+1 ≤ (r-1)+Z) (le : e ≤ E) (ok : Single r Z H d l e pay) :
    Offer r Z H S d E pay := by
  intro V inst N X C Y F a δ i P O s hi eq _ fund sum
  obtain ⟨A,R,J,u,t⟩ := ok
  rw [spike,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨g,sz,j⟩,v⟩ := t
  refine Elm.stop P O s g ?_ ((Nat.cast_le.mpr le).trans_eq fund) (j.imp id (fun y => ⟨i,hi,by rw [eq];exact y⟩))
  have b := O.size
  rw [show r-1=C.card by omega] at v
  obtain ⟨pd,pl,fc,sc,up⟩ := combine P.nz (by omega) v
  apply Oak.separate P O hi eq pd pl (by omega) _ fc sc up
  intro k hk ne
  have x := (tail O hi eq sum.symm amt).2.2 k hk ne
  omega


open Elm (old basic twins special)
lemma plan28 (p : 1 ≤ Z) (q : Z*(Z+3) < 28) : Plan 28 Z (Tundra.gate 28 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test28z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=26) (by omega) (by omega) (by omega) ⟨0x12c45,0x8236,0xde9,529,0x15e0d6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      exact spear (e:=3) (by omega) ⟨0x12466,0x6473,0x17dad,0x1eccd8,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12ac3,0x5083,0x16f57,0x1794a1,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12ad2,0x432e,0x1618c,0x17842d,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test28z2,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · exact afford (e:=0) (L:=7) (M:=51) (by omega) (by omega) (by omega) ⟨0x12705,0xa76a,0xc2c,594,0x1b739e,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x123fc,0x5083,0x2ef30,0x1ed499,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x1240a,0x432e,0x2e164,0x1ec4c0,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12414,0x39a3,0x2d782,0x1eb967,by decide +kernel⟩
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test28z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x12870,0x523d,0xbe2,151,0x22fb60,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 19
      · have red := crop (m:=32) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=12) (by omega) (by omega) ⟨0x1175f,0xd33c,0x3fef,0x2eac,0x305ff,0x372de3,⟨0xb364,0x5aa,0x2f52,805,0x3214,157⟩,by decide +kernel⟩
      exact best (e:=20) (m:=13) (by omega) (by omega) ⟨0x112fd,0xce8e,0x4124,0x2e80,0x2fe86,0x53b99b,⟨0xb812,0x546,0x327f,773,0x32b1,155⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=29) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=79) (by omega) (by omega) (by omega) ⟨0x12870,0xc350,0xb3b,595,0x22fb60,by decide +kernel⟩
      exact best (e:=12) (m:=14) (by omega) (by omega) ⟨0x1183a,0xc351,0x3a71,0x2986,0x2bdca,0x41f20b,⟨0xc34f,0x52d,0x33f5,768,0x3444,155⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=30) (n:=14) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=12) (by omega) (by omega) ⟨0x1289f,0xc5b0,0x31e1,0x25dd,0x29075,0x25866e,⟨0xc0f0,0x63a,0x2c20,745,0x345d,160⟩,by decide +kernel⟩
      exact afford (e:=14) (L:=9) (M:=75) (by omega) (by omega) (by omega) ⟨0x11225,0xad9d,0xb79,494,0x3b7a0a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · have red := crop (m:=31) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=14) (by omega) (by omega) ⟨0x12758,0xb632,0x2e76,0x226b,0x24124,0x255cbc,⟨0xd06e,0x5a0,0x30d2,718,0x3697,166⟩,by decide +kernel⟩
      exact afford (e:=15) (L:=10) (M:=75) (by omega) (by omega) (by omega) ⟨0x10e94,0x9c40,0xb79,465,0x3f6eab,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=31) (n:=14) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=77) (by omega) (by omega) (by omega) ⟨0x12870,0x8e0c,0x9f2,540,0x22fb60,by decide +kernel⟩
      exact afford (e:=14) (L:=11) (M:=75) (by omega) (by omega) (by omega) ⟨0x10eb9,0x8e0c,0xb79,431,0x3f4640,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=31) (n:=15) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=12) (M:=77) (by omega) (by omega) (by omega) ⟨0x12870,0x8236,0xb77,423,0x22fb60,by decide +kernel⟩
      exact afford (e:=13) (L:=12) (M:=75) (by omega) (by omega) (by omega) ⟨0x10f52,0x8236,0xb79,397,0x3e9b64,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · exact afford (e:=0) (L:=13) (M:=85) (by omega) (by omega) (by omega) ⟨0x12870,0x7832,0x1183,246,0x22fb60,by decide +kernel⟩
      exact afford (e:=13) (L:=13) (M:=75) (by omega) (by omega) (by omega) ⟨0x10e50,0x7832,0xb79,360,0x3fba36,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · exact afford (e:=0) (L:=14) (M:=84) (by omega) (by omega) (by omega) ⟨0x12870,0x6f9c,0x10a3,232,0x22fb60,by decide +kernel⟩
      exact afford (e:=14) (L:=14) (M:=75) (by omega) (by omega) (by omega) ⟨0x10b6e,0x6f9c,0xb79,313,0x42ef9e,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · exact afford (e:=0) (L:=15) (M:=83) (by omega) (by omega) (by omega) ⟨0x12870,0x682b,0xfd8,221,0x22fb60,by decide +kernel⟩
      exact afford (e:=15) (L:=15) (M:=75) (by omega) (by omega) (by omega) ⟨0x1088f,0x682b,0xb79,301,0x462345,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · exact afford (e:=0) (L:=16) (M:=82) (by omega) (by omega) (by omega) ⟨0x12870,0x61a8,0xf20,211,0x22fb60,by decide +kernel⟩
      exact afford (e:=16) (L:=16) (M:=75) (by omega) (by omega) (by omega) ⟨0x105b3,0x61a8,0xb79,313,0x495533,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · exact afford (e:=0) (L:=17) (M:=81) (by omega) (by omega) (by omega) ⟨0x12870,0x5bea,0xe77,202,0x22fb60,by decide +kernel⟩
      exact afford (e:=17) (L:=17) (M:=75) (by omega) (by omega) (by omega) ⟨0x102db,0x5bea,0xb79,326,0x4c850b,by decide +kernel⟩
    · by_cases cost0 : E ≤ 17
      · exact afford (e:=0) (L:=18) (M:=80) (by omega) (by omega) (by omega) ⟨0x12870,0x56cf,0xddd,193,0x22fb60,by decide +kernel⟩
      exact afford (e:=18) (L:=18) (M:=75) (by omega) (by omega) (by omega) ⟨0x10006,0x56cf,0xb79,338,0x4fb314,by decide +kernel⟩

lemma plan27 (p : 1 ≤ Z) (q : Z*(Z+3) < 27) : Plan 27 Z (Tundra.gate 27 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test27z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=25) (by omega) (by omega) (by omega) ⟨0x12f6a,0x8236,0xe6c,570,0x14a3c5,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      exact spear (e:=3) (by omega) ⟨0x126c7,0x648f,0x17fba,0x1da715,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12dc2,0x509b,0x171f6,0x165d88,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12dd1,0x4343,0x16422,0x164d29,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test27z2,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 8 ≤ d
    · exact afford (e:=0) (L:=8) (M:=49) (by omega) (by omega) (by omega) ⟨0x12a53,0x927c,0xc85,567,0x1a3f47,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=5) (l:=18) (by omega) (by omega) (by omega) ⟨0x126fe,0x509b,0x2f1d2,0x1da732,by decide +kernel⟩
      exact spear (e:=17) (by omega) ⟨0xfe72,0x509b,0x2c946,0x47d080,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=6) (l:=16) (by omega) (by omega) (by omega) ⟨0x1270e,0x4343,0x2e3ff,0x1d9727,by decide +kernel⟩
      exact spear (e:=17) (by omega) ⟨0xfca4,0x4343,0x2b995,0x49b861,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=28) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x12840,0xfe09,0x4054,0x3663,0x21d3a,0x1ca601,⟨0x8897,0x6a8,0x1e0c,764,0x22fe,158⟩,by decide +kernel⟩
      exact spear (e:=19) (by omega) ⟨0xf6ed,0x3c19,0x29b97,0x4fc66e,by decide +kernel⟩
    · exact best (e:=0) (m:=10) (by omega) (by omega) ⟨0x12a86,0xeaa3,0x39d7,0x2f8b,0x1eb80,0x1c23b9,⟨0x9bfd,0x5e7,0x2243,734,0x247f,174⟩,by decide +kernel⟩
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test27z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x12c88,0x523d,0xdc5,160,0x21cec5,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 16
      · have red := crop (m:=30) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=11) (by omega) (by omega) ⟨0x11917,0xd3b9,0x3f17,0x2ecb,0x2f4f5,0x35ecaa,⟨0xb2e7,0x645,0x2e72,825,0x34a3,154⟩,by decide +kernel⟩
      exact best (e:=17) (m:=13) (by omega) (by omega) ⟨0x10f9d,0xc9f7,0x41a0,0x2e6e,0x2eba5,0x4c4407,⟨0xbca9,0x562,0x3563,827,0x34fa,169⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 17
      · have red := crop (m:=31) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact best (e:=8) (m:=13) (by omega) (by omega) ⟨0x11957,0xc2ff,0x39b7,0x299e,0x2af3f,0x3802a2,⟨0xc3a1,0x5a5,0x3392,795,0x3621,170⟩,by decide +kernel⟩
      exact afford (e:=18) (L:=8) (M:=72) (by omega) (by omega) (by omega) ⟨0x110ac,0xc350,0xa8d,672,0x3de838,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=28) (n:=17) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x12a66,0xc5e5,0x30fe,0x25f6,0x286cf,0x249005,⟨0xc0bb,0x6eb,0x2b3c,761,0x3589,166⟩,by decide +kernel⟩
      exact best (e:=10) (m:=15) (by omega) (by omega) ⟨0x1189c,0xb3b7,0x3546,0x257c,0x2652a,0x3c597e,⟨0xd2e9,0x52e,0x38be,816,0x37c6,187⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=84) (by omega) (by omega) (by omega) ⟨0x12c88,0x9c40,0x14a8,291,0x21cec5,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=72) (by omega) (by omega) (by omega) ⟨0x1197d,0x9c40,0x93e,663,0x34f2a6,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=83) (by omega) (by omega) (by omega) ⟨0x12c88,0x8e0c,0x1371,272,0x21cec5,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=72) (by omega) (by omega) (by omega) ⟨0x1164c,0x8e0c,0xbcd,443,0x382f1f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · exact afford (e:=0) (L:=12) (M:=82) (by omega) (by omega) (by omega) ⟨0x12c88,0x8236,0x125c,254,0x21cec5,by decide +kernel⟩
      exact afford (e:=12) (L:=12) (M:=72) (by omega) (by omega) (by omega) ⟨0x1131f,0x8236,0xbcd,414,0x3b6967,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · exact afford (e:=0) (L:=13) (M:=81) (by omega) (by omega) (by omega) ⟨0x12c88,0x7832,0x1165,238,0x21cec5,by decide +kernel⟩
      exact afford (e:=13) (L:=13) (M:=72) (by omega) (by omega) (by omega) ⟨0x10ff6,0x7832,0xbcd,377,0x3ea1cc,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · exact afford (e:=0) (L:=14) (M:=80) (by omega) (by omega) (by omega) ⟨0x12c88,0x6f9c,0x1086,223,0x21cec5,by decide +kernel⟩
      exact afford (e:=14) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x10cd1,0x6f9c,0xbcd,324,0x41d824,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · exact afford (e:=0) (L:=15) (M:=79) (by omega) (by omega) (by omega) ⟨0x12c88,0x682b,0xfbd,208,0x21cec5,by decide +kernel⟩
      exact afford (e:=15) (L:=15) (M:=72) (by omega) (by omega) (by omega) ⟨0x109b0,0x682b,0xbcd,295,0x450c6a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · exact afford (e:=0) (L:=16) (M:=78) (by omega) (by omega) (by omega) ⟨0x12c88,0x61a8,0xf06,191,0x21cec5,by decide +kernel⟩
      exact afford (e:=16) (L:=16) (M:=72) (by omega) (by omega) (by omega) ⟨0x10692,0x61a8,0xbcd,311,0x483edb,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · exact afford (e:=0) (L:=17) (M:=77) (by omega) (by omega) (by omega) ⟨0x12c88,0x5bea,0xe5e,167,0x21cec5,by decide +kernel⟩
      exact afford (e:=17) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x10379,0x5bea,0xbcd,325,0x4b6f21,by decide +kernel⟩
    · by_cases cost0 : E ≤ 17
      · exact afford (e:=0) (L:=18) (M:=76) (by omega) (by omega) (by omega) ⟨0x12c88,0x56cf,0xdc5,160,0x21cec5,by decide +kernel⟩
      exact afford (e:=18) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x10064,0x56cf,0xbcd,339,0x4e9d65,by decide +kernel⟩
lemma checked (hr : 27 ≤ r) (ur : r < 35) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  by_cases a : 29 ≤ r
  · exact Maple.checked a ur p q
  interval_cases r
  · exact plan27 p q
  · exact plan28 p q

theorem impossible (c₄ : Tundra.Four) (c₅ : Tundra.Five) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 27 ≤ r) (ur : r < 35) : False := by
  have lo := M.lo
  have rp : (27:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (Tundra.certify c₄ c₅) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem twentySeven (c₄ : Tundra.Four) (c₅ : Tundra.Five) (r : ℕ) (hr : 27 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible c₄ c₅ M hr ur



end Ash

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
open Bloom
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}

lemma star (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (out : x ∉ C) (dj : Disjoint C X) (abs : x ∉ X) :
    (∑ i ∈ X,(deg G (insert x C) i-1)*(deg G (insert x C) i-2)) ≤
      (C.card-deg G C x)*((C.card-deg G C x)-1) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega
  let D i := W i \ W x
  have l (i) (hi : i ∈ X) : deg G (insert x C) i-1 ≤ (D i).card := by
    have u : (W i ∩ W x).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have v := disjoint_right.mp dj hi
      have e : i ≠ x := fun g => abs (g ▸ hi)
      exact unique i x _ _
        (edge _ v _ out e _ (mem_inter.mp hy).1 (mem_inter.mp hy).2)
        (edge _ v _ out e _ (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    have t := card_sdiff_add_card_inter (W i) (W x)
    have a := ext i (disjoint_right.mp dj hi)
    have v := disjoint_right.mp dj hi
    have e : i ≠ x := fun g => abs (g ▸ hi)
    unfold D
    by_cases b : G.Adj i x
    · have z : W i ∩ W x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨ki,kx⟩ := mem_inter.mp hk
        exact (mem_erase.mp (mem_filter.mp ki).1).1
          (unique i x _ _ (edge _ v _ out e _ ki kx) b)
      rw [z,card_empty] at t
      have y : deg G (insert x C) i = deg G C i+1 := by
        simp only [deg,filter_insert,b,ite_true]
        rw [card_insert_of_notMem (by simp [out])]
      omega
    have y : deg G (insert x C) i = deg G C i := by simp [deg,filter_insert,b]
    omega
  have t := Birch.card_sum (P:=A\W x) (X:=X) (U:=D) (fun _ _ =>
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)) (by
      intro i hi j hj ne a ai aj b bi bj
      have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
      exact unique i j _ _ (g _ (mem_sdiff.mp ai).1 (mem_sdiff.mp aj).1)
        (g _ (mem_sdiff.mp bi).1 (mem_sdiff.mp bj).1))
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul (l i hi) (show deg G (insert x C) i-2 ≤ (D i).card-1 by
    have := l i hi;omega)) (le_trans t ?_)
  have h := ext _ out
  unfold G at h
  have q := card_sdiff_add_card_eq_card (show W x ⊆ A from filter_subset ..)
  apply Nat.mul_le_mul <;> omega




open Packet617.Willow

structure Near (G : SimpleGraph V) (X C : Finset V) (r Z d : ℕ) (x : V) : Prop where
  sub : C ⊆ X
  cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j
  n : C.card+1=r
  out : x ∈ X\C
  count : deg Gᶜ C x=d
  pos : 1 ≤ d
  mi : ∀ i ∈ X,r+Z ≤ deg G X i+1
  bill : d ≤ ∑ j ∈ C,tax G X r Z j

lemma Near.small (N : Near G X C r Z d x) :
    mass Gᶜ (insert x C) ≤ 2*d := by
  rw [mass_insert _ (mem_sdiff.mp N.out).2,N.count]
  have h : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr (fun i hi j hj ne => N.cl _ hi _ hj ne))
  omega

lemma Near.inner (N : Near G X C r Z d x) (M : Core G r X a) :
    r ≤ (∑ j ∈ insert x C,tax G X r Z j)+2*Z+1 := by
  let B := C.filter (Gᶜ.Adj x)
  have bc : B ⊆ C := filter_subset ..
  have n : B.card=d := by simpa [B,deg] using N.count
  obtain ⟨y,hy,low⟩ := B.exists_min_image (tax G X r Z)
    (card_pos.mp (n.symm ▸ N.pos))
  have u : d * tax G X r Z y ≤ ∑ j ∈ C,tax G X r Z j := by
    rw [← n,← smul_eq_mul,← sum_const]
    exact (sum_le_sum low).trans (sum_le_sum_of_subset bc)
  have v := N.pos
  have b : d+tax G X r Z y ≤ (∑ j ∈ C,tax G X r Z j)+1 := by
    by_cases w : tax G X r Z y=0
    · have := N.bill
      omega
    nlinarith only [u,v,show 1 ≤ tax G X r Z y by omega]
  obtain ⟨hx,ox⟩ := mem_sdiff.mp N.out
  have ny := bc hy
  have nn : y ≠ x := by rintro rfl; contradiction
  have g := pair M (insert_subset_iff.mpr ⟨hx,N.sub⟩)
    ((card_insert_of_notMem ox).trans N.n) N.small (mem_insert_self x C)
    (mem_insert_of_mem ny) nn (mem_filter.mp hy).2.2
  rw [sum_insert ox]
  have i := N.mi _ hx
  have j := N.mi _ (N.sub ny)
  unfold tax at b ⊢
  omega

lemma Near.sq (N : Near G X C r Z d x) (M : Core G r X a) (sp : P ⊆ X\insert x C) :
    (∑ i ∈ P,(deg G (insert x C) i-1)*(deg G (insert x C) i-2)) ≤ d*(d-1) := by
  have out := (mem_sdiff.mp N.out).2
  have dj : Disjoint C P := disjoint_right.mpr fun _ hi h =>
    (mem_sdiff.mp (sp hi)).2 (mem_insert_of_mem h)
  have z : x ∉ P := fun hi => (mem_sdiff.mp (sp hi)).2 (mem_insert_self ..)
  have eq := deg_compl G out
  rw [N.count] at eq
  rw [← show C.card-deg G C x=d by omega]
  exact star M.pal N.cl N.n out dj z


def test (r d p q u v : ℕ) : Bool :=
  (List.range d).all fun j =>
    decide (p*(j+2+d/(j+1))+u*(j+1)+v ≤ p*r+q*((j+1)*j))

structure Count (r Z a d m : ℕ) : Prop where
  ma : m ≤ a
  bal : ∀ t : ℕ, 2*t*r+m ≤ 2*t*a+m^2+d*t*(t+1)
  dual : ∀ t : ℕ, 2*t*r ≤ 2*t*a+d*(d-1)+m*t*(t+1)
  fine : ∀ p q u v, test r d p q u v →
    p*(r+1)+u*r+v*m ≤ p*(limit r Z a+(a+2)*Z)+u*a+q*(d*(d-1))

lemma line (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A)
    (b : Base G X I) (f : first G X A I) (hi : i ∈ I) (x : 2 ≤ deg G A i)
    (ok : test r d p q u v) :
    p*(row G (X\A) I i).card+p*deg G A i+u*deg G A i+v ≤
      p*r+u+q*((deg G A i-1)*(deg G A i-2)) := by
  let R := (row G (X\A) I i).card
  have c := Bloom.charge M n small si b f hi
  have l := row_bound M n small si b f hi x
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have k : 0 < R := card_pos.mpr ⟨i,w.row_mem hi⟩
  change R * _ ≤ R + d at c
  change R + _ ≤ d + 2 at l
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le x
  rw [show deg G A i=j+2 by omega] at c l ⊢
  have h : R ≤ d/(j+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [c])
  rw [test,List.all_eq_true] at ok
  have a := of_decide_eq_true (ok j (List.mem_range.mpr (by omega)))
  rw [show j+2-1=j+1 by omega,show j+2-2=j by omega]
  change p*R+_+_+_ ≤ _
  linarith only [a,Nat.mul_le_mul_left p h]

lemma tangent (k t : ℕ) (x : 2 ≤ k) :
    2*t*k ≤ 2*t+(k-1)*(k-2)+t*(t+1) := by
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le x
  rw [show k=j+2 by omega,show j+2-1=j+1 by omega,show j+2-2=j by omega]
  rcases lt_or_ge j t with u|u
  · nlinarith [sq_nonneg ((t:ℤ)-j-1)]
  nlinarith


lemma pressure (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (si : I ⊆ X\A) (na : I.card=a) (b : Base G X I)
    (mi : ∀ i ∈ X,r+Z ≤ deg G X i+1)
    (inner : r ≤ (∑ j ∈ A,tax G X r Z j)+2*Z+1)
    (cover : r ≤ cnt G I A) :
    a*r+(r+1) ≤ (∑ i ∈ I,(row G (X\A) I i).card)+cnt G I A+
      (limit r Z a+(a+2)*Z) := by
  have hr := M.hr
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have o := row_total w
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,card_sdiff_of_subset sub,n,M.n] at o
  have fc : cnt G I (X\A) + cnt G I A = cnt G I X := by
    unfold cnt
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => deg_split G sub i)
  change 2*(a*r+1-r) ≤ (∑ i ∈ I, (row G (X\A) I i).card)+(cnt G I (X\A)+a) at o
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have sx : A∪I ⊆ X := union_subset sub b.sub
  have all := (sum_le_sum_of_subset (f:=tax G X r Z) sx).trans (Packet617.Willow.cost M mi)
  rw [sum_union dj] at all
  have y : (∑ i ∈ I,tax G X r Z i)+a*(r+Z)=cnt G I X+a := by
    rw [← na,← smul_eq_mul,← sum_const,← sum_add_distrib]
    calc
      _ = ∑ i ∈ I,(deg G X i+1) := sum_congr rfl fun i hi =>
        Nat.sub_add_cancel (mi i (b.sub hi))
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,cnt]
  have j := Nat.sub_add_cancel (show r ≤ a*r+1 by have := M.lo; nlinarith)
  linarith only [j,o,fc,all,inner,y,cover]


lemma Near.counted (N : Near G X C r Z d x) (M : Core G r X a) :
    ∃ m, Count r Z a d m := by
  let A := insert x C
  have n : A.card=r := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  have small : mass Gᶜ A ≤ 2*d := N.small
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
  have sq : (∑ i ∈ P,(deg G A i-1)*(deg G A i-2)) ≤ d*(d-1) := N.sq M (sp.trans si)
  refine ⟨P.card,by rw [← na]; exact card_le_card sp,?_,?_,?_⟩
  · intro t
    have dj : Disjoint A P :=
      disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si (sp hy))).2
    have g := M.pal.mixed dj (d:=0) (by omega) t
    linarith only [g,mass_upper Gᶜ P,Nat.mul_le_mul_left (4*t) l,
      Nat.mul_le_mul_right (t*(t+1)) small]
  · intro t
    have h := sum_le_sum (s:=P) (fun i hi => tangent (deg G A i) t (mem_filter.mp hi).2)
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul] at h
    unfold cnt at l
    linarith only [h,sq,Nat.mul_le_mul_left (2*t) l]
  intro p q u v ok
  let R := row G (X\A) I
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have main := sum_le_sum (s:=P) fun i hi => line M n small si b f (sp hi) (mem_filter.mp hi).2 ok
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at main
  have sf : (∑ i ∈ I\P,(R i).card) ≤ (I\P).card*(r-1) :=
    sum_le_card_nsmul _ _ _ (fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
      (w.row_cl (mem_sdiff.mp hi).1))
  have rs := sum_sdiff (f:=fun i => (R i).card) sp
  have nr : (I\P).card*(r-1)+(I\P).card = (I\P).card*r := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega)]
  have aux : (∑ i ∈ I\P,(R i).card)+cnt G (I\P) A ≤ (I\P).card*r := by omega
  have pr := pressure M sub n si na b N.mi (N.inner M) cover
  have e : (I\P).card+P.card=a := cn.trans na
  unfold R at rs aux
  unfold cnt at k l pr aux
  linarith only [Nat.mul_le_mul_left p pr,Nat.mul_le_mul_left p aux,
    congrArg (p * ·) rs,congrArg (p * ·) k,congrArg (· * (p*r)) e,
    main,Nat.mul_le_mul_left u l,Nat.mul_le_mul_left q sq]


def ban (r Z d p q u v : ℕ) : Bool :=
  test r d p q u v &&
  (List.range r).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a ∨ r ≤ 2*a) ||
    (List.range (a+1)).all fun m =>
      let t := (r-a)/d
      let s := (r-a)/max 1 m
      decide (2*t*a+m^2+d*t*(t+1)<2*t*r+m ∨ 2*s*a+d*(d-1)+m*s*(s+1)<2*s*r ∨
        p*(limit r Z a+(a+2)*Z)+u*a+q*(d*(d-1)) < p*(r+1)+u*r+v*m)

theorem Near.banned (N : Near G X C r Z d x) (M : Core G r X a)
    (za : Z*a < r) (ha : 2*a < r) (pa : Z+3 ≤ a) (ok : ban r Z d p q u v) : False := by
  obtain ⟨m,c⟩ := N.counted M
  rw [ban,Bool.and_eq_true,List.all_eq_true] at ok
  have x := ok.2 a (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at x
  have g := x.resolve_left (by omega) m (List.mem_range.mpr (by have := c.ma;omega))
  have y := of_decide_eq_true g
  exact y.elim (c.bal _).not_gt (fun z => z.elim (c.dual _).not_gt (c.fine _ _ _ _ ok.1).not_gt)


def marks (G : SimpleGraph V) (Y L : Finset V) :=
  Y.filter (fun j => ∃ y ∈ L,G.Adj y j)

lemma fixed (s : A ⊆ X) (M : Core G r X a)
    (l : L ⊆ A) (one : ∀ y ∈ L, deg G (X\A) y ≤ 1)
    (si : I ⊆ X\A) (na : I.card=a) (ind : G.IsIndepSet (I:Set V)) :
    marks G (X\A) L ⊆ I := by
  intro i hi
  obtain ⟨iy,y,hy,e⟩ := mem_filter.mp hi
  have u := M.cap.dominates (si.trans sdiff_subset) ind na
    (mem_sdiff.mpr ⟨s (l hy),fun h => (mem_sdiff.mp (si h)).2 (l hy)⟩)
  obtain ⟨j,hj⟩ := card_pos.mp u
  obtain ⟨ji,d⟩ := mem_filter.mp hj
  have ij := card_le_one.mp (one y hy) i (mem_filter.mpr ⟨iy,e⟩) j
    (mem_filter.mpr ⟨si ji,d⟩)
  exact ij.symm ▸ ji

lemma alone (si : I ⊆ X\A) (m : Base G X I) (hi : i ∈ I)
    (cap : IndepCap G ((X\A).erase i) (I.card-1)) : (row G (X\A) I i).card ≤ 1 := by
  have : Nonempty V := ⟨i⟩
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨i,?_⟩
  intro x hx
  rw [mem_singleton]
  by_contra ne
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
  have sub : insert x (I.erase i) ⊆ (X\A).erase i :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨ne,xx⟩,erase_subset_erase _ si⟩
  have a := cap _ sub p
  rw [card_insert_of_notMem nx,card_erase_add_one hi] at a
  have u := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
  omega

lemma forced (s : A ⊆ X) (M : Core G r X a)
    (l : L ⊆ A) (one : ∀ y ∈ L, deg G (X\A) y ≤ 1)
    (hi : i ∈ marks G (X\A) L) :
    IndepCap G ((X\A).erase i) (a-1) := by
  intro I hI ind
  have sy := hI.trans (erase_subset _ _)
  have u := M.cap I (sy.trans sdiff_subset) ind
  by_contra! n
  have m := fixed s M l one sy (by omega) ind hi
  exact (mem_erase.mp (hI m)).1 rfl

lemma Near.dual (N : Near G X C r Z d x) (M : Core G r X a) (sp : P ⊆ X\insert x C) :
    2*cnt G P (insert x C) ≤ 4*P.card+d*(d-1) := by
  have t (i : V) (hi : i ∈ P) :
      2*deg G (insert x C) i ≤ 4+(deg G (insert x C) i-1)*(deg G (insert x C) i-2) := by
    by_cases c : 2 ≤ deg G (insert x C) i
    · have := tangent _ 1 c; omega
    omega
  have y := sum_le_sum t
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
  unfold cnt
  linarith only [y,N.sq M sp]


lemma Near.mass_out (N : Near G X C 24 1 3 x) (M : Core G 24 X 11) :
    mass G (X\insert x C) ≤ 0x1788 := by
  let A := insert x C
  have n : A.card=24 := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  have e : (∑ i ∈ A,tax G X 24 1 i)+A.card*24=cnt G A X := by
    rw [← smul_eq_mul,← sum_const,cnt,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := N.mi _ (sub hi)
    unfold tax
    omega
  have u : 24 ≤ (∑ i ∈ A,tax G X 24 1 i)+2*1+1 := N.inner M
  have h := M.pay
  rw [M.n] at h
  have p : mass Gᶜ A=6 := by
    have c : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr
      (fun i hi j hj ne => N.cl _ hi _ hj ne))
    unfold A
    rw [mass_insert _ (mem_sdiff.mp N.out).2,N.count,c]
  have t := mass_compl G A
  rw [n] at t e
  have o := part_cnt G sub
  change mass G (X\A) ≤ _
  omega

lemma cap_sum (M : Core G 24 X 11) (s : Y ⊆ X) (n : Y.card=241)
    (b : mass G Y ≤ 0x1788) (si : I ⊆ Y) (ni : I.card=11)
    (ind : G.IsIndepSet (I:Set V)) (sj : J ⊆ I) (nj : J.card=8)
    (cap : ∀ j ∈ J, IndepCap G (Y.erase j) 10) :
    cnt G I Y ≤ 428 := by
  have t (j : V) (hj : j ∈ J) : deg G Y j ≤ 37 := by
    have h := Half.restricted M (by decide) (by decide : 10 < 11)
      ((erase_subset _ _).trans s) (cap _ hj)
    have hjy := si (sj hj)
    have x := card_erase_add_one hjy
    have v := mass_erase G hjy
    unfold Half.Bound at h
    omega
  obtain ⟨j,hj,top⟩ := J.exists_max_image (deg G Y) (card_pos.mp (by omega))
  have u := t _ hj
  have v (i : V) (hi : i ∈ I\J) : deg G Y i ≤ 81-deg G Y j := by
    obtain ⟨ii,ej⟩ := mem_sdiff.mp hi
    have ne : i ≠ j := by rintro rfl; contradiction
    have dj := si (sj hj)
    have di := mem_erase.mpr ⟨ne,si ii⟩
    have h := Half.restricted M (by decide) (by decide : 10 < 11)
      ((erase_subset _ _).trans ((erase_subset _ _).trans s)) ((cap _ hj).mono (erase_subset i _))
    have w := card_erase_add_one dj
    have z := card_erase_add_one di
    have f := mass_erase G dj
    have g := mass_erase G di
    have l : ¬G.Adj i j := ind ii (sj hj) ne
    have d : deg G (Y.erase j) i=deg G Y i := by
      unfold deg
      rw [filter_erase,erase_eq_of_notMem (by simp [l])]
    unfold Half.Bound at h
    omega
  have a := cnt_ub G J Y _ top
  have c := cnt_ub G (I\J) Y _ v
  have e := cnt_sdiff (G:=G) sj Y
  rw [nj] at a
  rw [card_sdiff_of_subset sj,ni,nj] at c
  omega


lemma near_rows (M : Core G 24 X 11) (n : A.card=24)
    (small : mass Gᶜ A ≤ 2*3)
    (si : I ⊆ X\A) (na : I.card=11) (b : Base G X I) (f : first G X A I)
    (sq : ∀ P ⊆ I,2*cnt G P A ≤ 4*P.card+6) (cover : 24 ≤ cnt G I A)
    (sj : J ⊆ I) (nj : J.card=8)
    (cap : ∀ j ∈ J,IndepCap G ((X\A).erase j) 10) :
    (∑ i ∈ I,(row G (X\A) I i).card) ≤ 37 := by
  let R i := (row G (X\A) I i).card
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have j : (∑ i ∈ J,R i) ≤ 8 := by
    rw [← nj,← mul_one J.card,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => alone si b (sj hi) (by rw [na];exact cap _ hi)
  let P := (I\J).filter (fun i => deg G A i ≤ 1)
  have sp : P ⊆ I\J := filter_subset ..
  have pi : P ⊆ I := sp.trans sdiff_subset
  have l : P.card ≤ 1 := by
    have m := cnt_ub G P A 1 (fun _ hi => (mem_filter.mp hi).2)
    have g := sq (I\P) sdiff_subset
    have h := cnt_sdiff (G:=G) pi A
    have k := card_sdiff_add_card_eq_card pi
    omega
  have s : (∑ i ∈ P,R i) ≤ P.card*23 :=
    sum_le_card_nsmul _ _ _ fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
      (w.row_cl (pi hi))
  have t : (∑ i ∈ (I\J)\P,R i) ≤ ((I\J)\P).card*3 := by
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hI,hP⟩ := mem_sdiff.mp hi
    have high : 2 ≤ deg G A i := by
      by_contra! low
      exact hP (mem_filter.mpr ⟨hI,by omega⟩)
    have v := row_bound M n small si b f (mem_sdiff.mp hI).1 high
    unfold R
    omega
  have e := sum_sdiff (f:=R) sp
  have g := sum_sdiff (f:=R) sj
  have q := card_sdiff_add_card_eq_card sp
  have u := card_sdiff_add_card_eq_card sj
  change (∑ i ∈ I,R i) ≤ _
  omega

theorem Near.small_case (N : Near G X C 24 1 3 x) (M : Core G 24 X a)
    (l : L ⊆ insert x C) (nl : 19 ≤ L.card)
    (one : ∀ y ∈ L,deg G (X\insert x C) y ≤ 1) : False := by
  let A := insert x C
  have n : A.card=24 := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have la : L ⊆ A := l
  have o : ∀ y ∈ L,deg G (X\A) y ≤ 1 := one
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have sq (P) (sp : P ⊆ I) : 2*cnt G P A ≤ 4*P.card+6 := N.dual M (sp.trans si)
  have ha := M.half17 (by decide)
  obtain rfl : a=11 := by have := sq I (Subset.refl _);omega
  let K := marks G (X\A) L
  have q : K ⊆ I := fixed sub M la o si na b.ind
  have u : 8 ≤ K.card := by
    have h : L.card ≤ cnt G L K := by
      rw [← mul_one L.card,← smul_eq_mul,← sum_const,cnt]
      refine sum_le_sum fun y hy => ?_
      have p := M.cap.dominates b.sub b.ind na
        (mem_sdiff.mpr ⟨sub (la hy),fun u => (mem_sdiff.mp (si u)).2 (la hy)⟩)
      obtain ⟨j,hj⟩ := card_pos.mp p
      obtain ⟨ji,e⟩ := mem_filter.mp hj
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨si ji,y,hy,e⟩,e⟩⟩
    rw [symm_cnt] at h
    have v := h.trans (sum_le_sum (s:=K) (fun i _ => show deg G L i ≤ deg G A i from
      card_le_card (filter_subset_filter _ la)))
    change L.card ≤ cnt G K A at v
    have := sq K q
    omega
  obtain ⟨J,jk,nj⟩ := K.exists_subset_card_eq u
  have sj := jk.trans q
  have cap (j) (hj : j ∈ J) : IndepCap G ((X\A).erase j) 10 := forced sub M la o (jk hj)
  have k := card_sdiff_add_card_eq_card sub
  have sz := M.n
  have ny : (X\A).card=241 := by omega
  have paid := cap_sum M (show X\A ⊆ X from sdiff_subset) ny (N.mass_out M)
    si na b.ind sj nj cap
  have low := near_rows M n N.small si na b f sq cover sj nj cap
  have e := row_total (show Base G (X\A) I from ⟨si,b.ind,b.cap.mono sdiff_subset⟩)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,ny] at e
  unfold cnt at paid
  omega


lemma mixed (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A) :
    2*cnt G I A ≤ I.card+I.card^2+2*d := by
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have hr := M.hr
  have g := M.pal.mixed dj (d:=0) (by omega) 1
  linarith only [g,mass_upper Gᶜ I,small]

lemma ten (M : Core G 24 X a) (za : 3*a < 24) (pa : 6 ≤ a)
    (sub : A ⊆ X) (n : A.card=24) (small : mass Gᶜ A ≤ 2*10)
    (mi : ∀ i ∈ X,24+3 ≤ deg G X i+1)
    (inner : 24 ≤ (∑ j ∈ A,tax G X 24 3 j)+2*3+1) : False := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have pr := pressure M sub n si na b mi inner cover
  have h : limit 24 3 a+(a+2)*3 ≤ 97 := by
    have : a=6 ∨ a=7 := by omega
    rcases this with rfl|rfl <;> decide
  let R i := (row G (X\A) I i).card + deg G A i
  have tot : 24*a ≤ (∑ i ∈ I,R i)+72 := by
    unfold R
    rw [sum_add_distrib]
    unfold cnt at pr
    omega
  let P := I.filter (fun i => 2 ≤ deg G A i)
  let Q := P.filter (fun i => 3 ≤ deg G A i)
  let U := Q.filter (fun i => 7 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have sq : Q ⊆ P := filter_subset ..
  have su : U ⊆ Q := filter_subset ..
  have low (i) (hi : i ∈ I\P) : deg G A i ≤ 1 := by
    by_contra! u
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have e : (∑ i ∈ I\P,R i) ≤ (I\P).card*24 := by
    apply sum_le_card_nsmul
    intro i hi
    have u := M.cl _ ((row_sub G _ _ _).trans sdiff_subset) (w.row_cl (mem_sdiff.mp hi).1)
    have := low _ hi
    unfold R
    omega
  have reg (i) (hi : i ∈ P) : R i ≤ 12 :=
    row_bound M n small si b f (sp hi) (mem_filter.mp hi).2
  have k := sum_sdiff (f:=R) sp
  have ce := card_sdiff_add_card_eq_card sp
  have lp : 5 ≤ P.card := by
    have l := mixed M n small (sp.trans si)
    have m := cnt_sdiff (G:=G) sp A
    have u := cnt_ub G (I\P) A _ low
    by_contra! z
    have p : P.card^2 ≤ 4*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have up : P.card ≤ 6 := by
    have o : (∑ i ∈ P,R i) ≤ P.card*12 := sum_le_card_nsmul _ _ _ reg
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
  have pairwise (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) (ne : i ≠ j) :
      deg G A i+deg G A j ≤ 13 := by
    have sub : ({i,j}:Finset V) ⊆ Q := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    have l := mixed M n small (((sub.trans sq).trans sp).trans si)
    simp only [cnt,sum_insert (show i ∉ ({j}:Finset V) by simp [ne]),
      sum_singleton,card_pair ne] at l
    omega
  have lu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have l := pairwise i (su hi) j (su hj) ne
    have g := (mem_filter.mp hi).2
    have h := (mem_filter.mp hj).2
    omega
  have mx (i : V) (hi : i ∈ Q) : deg G A i ≤ 10 := by
    have c := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Q.erase i).card by omega)
    have t := pairwise j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
    have := (mem_filter.mp (mem_erase.mp hj).2).2
    omega
  have e₁ : (∑ i ∈ U,R i) ≤ U.card*11 := by
    apply sum_le_card_nsmul
    intro i hi
    have v := mx i (su hi)
    have p := (mem_filter.mp hi).2
    have c := Bloom.charge M n small si b f (sp (sq (su hi)))
    unfold R
    interval_cases deg G A i <;> omega
  have e₂ : (∑ i ∈ Q\U,R i) ≤ (Q\U).card*8 := by
    apply sum_le_card_nsmul
    intro i hi
    obtain ⟨iq,ni⟩ := mem_sdiff.mp hi
    have p := (mem_filter.mp iq).2
    have z : deg G A i < 7 := by
      by_contra! t
      exact ni (mem_filter.mpr ⟨iq,t⟩)
    have c := Bloom.charge M n small si b f (sp (sq iq))
    unfold R
    interval_cases deg G A i <;> omega
  have e₃ : (∑ i ∈ P\Q,R i) ≤ (P\Q).card*12 :=
    sum_le_card_nsmul _ _ _ (fun _ hi => reg _ (mem_sdiff.mp hi).1)
  have z₁ := sum_sdiff (f:=R) su
  have z₂ := sum_sdiff (f:=R) sq
  have z₃ := card_sdiff_add_card_eq_card su
  have z₄ := card_sdiff_add_card_eq_card sq
  omega

end Juniper

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Palm
variable {C L J P R : Finset V} {Z m n K u v p q h E : ℕ}

lemma gram {T : Type} [DecidableEq T] {U : Finset T} {l : V → Finset T} (w : V → ℕ)
    (sub : ∀ i ∈ X,l i ⊆ U)
    (sep : ∀ i ∈ X,∀ j ∈ X,i ≠ j → (l i ∩ l j).card ≤ 1) :
    (∑ i ∈ X,(l i).card*w i)^2 ≤
    U.card*((∑ i ∈ X,w i)^2+(∑ i ∈ X,((l i).card-1)*(w i)^2)) := by
  let f (i : V) (c : T) := if c ∈ l i then w i else 0
  have h (i : V) (hi : i ∈ X) : ∑ c ∈ U,f i c=(l i).card*w i := by
    unfold f
    rw [← sum_filter,show U.filter (fun c => c ∈ l i)=l i from filter_mem_eq_inter.trans
      (inter_eq_right.mpr (sub i hi)),sum_const,smul_eq_mul]
  have e (i : V) (hi : i ∈ X) (j : V) :
      (∑ c ∈ U,f i c*f j c)=(l i ∩ l j).card*(w i*w j) := by
    have a : l i ∩ l j ⊆ U := inter_subset_left.trans (sub i hi)
    calc
      _ = ∑ c ∈ U,if c ∈ l i ∩ l j then w i*w j else 0 := by
        apply sum_congr rfl
        intro c _
        simp only [f,mem_inter]
        split_ifs <;> simp_all only [mul_zero,zero_mul] <;> tauto
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr a,sum_const,smul_eq_mul]
  have upper (i : V) (hi : i ∈ X) :
      (∑ j ∈ X,∑ c ∈ U,f i c*f j c) ≤ (∑ j ∈ X,w i*w j)+((l i).card-1)*(w i)^2 := by
    rw [← add_sum_erase X _ hi,← add_sum_erase X (fun j => w i*w j) hi,
      e i hi,inter_self,add_right_comm (w i*w i),pow_two]
    apply Nat.add_le_add
    · rw [← one_add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    apply sum_le_sum
    intro j hj
    rw [e i hi]
    exact mul_le_of_le_one_left (Nat.zero_le _) (sep _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  rw [← sum_congr rfl h,sum_comm]
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  apply Nat.mul_le_mul_left
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  simpa only [pow_two,mul_comm] using upper i hi

lemma bound (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (dj : Disjoint C X) (w : V → ℕ) :
    (∑ i ∈ X,deg G C i*w i)^2 ≤
    C.card*((∑ i ∈ X,w i)^2+(∑ i ∈ X,(deg G C i-1)*(w i)^2)) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega

  have hh (i : V) : ∃ L ⊆ W i,i ∈ X → L.card=deg G C i := by
    by_cases hi : i ∈ X
    · obtain ⟨L,h,e⟩ := (W i).exists_subset_card_eq (ext i (disjoint_right.mp dj hi))
      exact ⟨L,h,fun _ => e⟩
    exact ⟨∅,empty_subset _,fun h => (hi h).elim⟩
  choose l sub eq using hh
  have u := gram (X:=X) (U:=A) (l:=l) w (fun i _ => (sub i).trans (filter_subset ..)) (by
    intro i hi j hj ne
    apply card_le_one.mpr
    intro y hy z hz
    have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
    exact unique i j _ _ (g _ (sub i (mem_inter.mp hy).1) (sub j (mem_inter.mp hy).2))
      (g _ (sub i (mem_inter.mp hz).1) (sub j (mem_inter.mp hz).2)))
  rw [size,sum_congr rfl (fun i hi => congrArg (· * w i) (eq i hi)),
    sum_congr rfl (fun i hi => congrArg (fun m => (m-1)*(w i)^2) (eq i hi))] at u
  exact u

/-- A multiplicity profile for the already counted vertices. -/
structure Stats where
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
  H : ℕ
  T : ℕ

def weight (t : ℕ) := 420*(t-4)/(t-1)
def big (t : ℕ) := if 6 ≤ t then t else 0

def record (P : Finset V) (t : V → ℕ) : Stats :=
  ⟨∑ i ∈ P,t i,∑ i ∈ P,t i*weight (t i),∑ i ∈ P,weight (t i),
    ∑ i ∈ P,(t i-1)*weight (t i)^2,∑ i ∈ P,(t i)^2,∑ i ∈ P,big (t i),P.sup t⟩

def Stats.plus (x : Stats) (t : ℕ) : Stats :=
  ⟨t+x.v,t*weight t+x.a,weight t+x.b,(t-1)*weight t^2+x.c,
    t^2+x.w,big t+x.H,max t x.T⟩

lemma record_insert (t : V → ℕ) (hi : i ∉ P) :
    record (insert i P) t=(record P t).plus (t i) := by
  simp only [record,Stats.plus,sum_insert hi,sup_insert]

abbrev special (b n s : ℕ) : Prop := n=b ∧ n=23 ∧ s=21


def finish (n s : ℕ) (x : Stats) :=
  let r := 4*n-x.v
  decide ((r%4 ≠ 0 ∧ x.w+4*r < n*s+3) ∨ x.H<n ∨
    (x.T≤7 ∧ x.H≤25 ∧ r≤2 ∧ x.H<n+2*r) ∨ (x.T≤6 ∧ 0<r ∧ r≤2))

def test (b n s : ℕ) : ℕ → ℕ → Stats → Bool
  | 0,_,_ => false
  | d+1,h,x =>
    if n*s+h*x.v>x.w+h*(4*n) ∨ b*(x.b^2+x.c)<x.a^2 ∨
      (special b n s ∧ 4*n<x.v) then true
    else if h≤4 then decide (special b n s) && finish n s x
    else if 4*n≤x.v ∧ ¬special b n s then false
    else test b n s d (h-1) x && test b n s d h (x.plus h)

def verified (b n s T : ℕ) := test b n s 30 T ⟨0,0,0,0,0,0,0⟩



variable {t : V → ℕ} {F : V → Finset V}

structure Survey (R L : Finset V) (F : V → Finset V) (t : V → ℕ) (b n s : ℕ) : Prop where
  card : L.card=n
  sub : ∀ j ∈ L,F j ⊆ R
  size : ∀ j ∈ L,(F j).card=4
  floor : ∀ j ∈ L,s ≤ ∑ i ∈ F j,t i
  flow : ∀ f : ℕ → ℕ, (∑ j ∈ L,∑ i ∈ F j,f (t i)) ≤ ∑ i ∈ R,t i*f (t i)
  exact : special b n s → ∀ f : ℕ → ℕ, (∑ j ∈ L,∑ i ∈ F j,f (t i)) = ∑ i ∈ R,t i*f (t i)
  gram : ∀ P ⊆ R,(record P t).a^2 ≤ b*((record P t).b^2+(record P t).c)

namespace Survey

variable (D : Survey R L F t b n s)
include D

lemma cut (sp : P ⊆ R) (ge : ∀ i ∈ P,h ≤ t i) (le : ∀ i ∈ R\P,t i ≤ h) :
    n*s+h*(record P t).v ≤ (record P t).w+h*(4*n) := by
  let f (u : ℕ) := u-h
  have row (j : V) (hj : j ∈ L) : s ≤ (∑ i ∈ F j,f (t i))+4*h := by
    refine (D.floor _ hj).trans ?_
    rw [← D.size _ hj,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold f; omega)
  have z : (∑ i ∈ R\P,t i*f (t i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [show f (t i)=0 from Nat.sub_eq_zero_of_le (le _ hi),mul_zero]
  have u := D.flow f
  rw [← sum_sdiff sp,z,zero_add] at u
  have a := sum_le_sum row
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,D.card] at a
  have g : (∑ i ∈ P,t i*f (t i))+h*(∑ i ∈ P,t i) = ∑ i ∈ P,(t i)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_comm h,← mul_add,Nat.sub_add_cancel (ge _ hi),pow_two]
  dsimp only [record]
  linarith only [u,a,g]

lemma amount (k : special b n s) (sp : P ⊆ R) :
    (∑ i ∈ R\P,t i)+(record P t).v=4*n := by
  have h := D.exact k (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at h
  rw [sum_congr rfl (fun j hj => D.size j hj),sum_const,smul_eq_mul,D.card] at h
  dsimp only [record]
  rw [sum_sdiff sp,← h,mul_comm]


def high (v : ℕ) := if 6 ≤ v then 1 else 0
def low (v : ℕ) := if v ≤ 2 then 1 else 0

lemma ample (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4) :
    n ≤ (record P t).H := by
  have s0 := k.2.2
  have row (j) (hj : j ∈ L) : 1 ≤ ∑ i ∈ F j,high (t i) := by
    by_contra! v
    have z : (∑ i ∈ F j,t i) ≤ (F j).card*5 := by
      apply sum_le_card_nsmul
      intro i hi
      have q := single_le_sum (f:=fun i => high (t i)) (fun _ _ => Nat.zero_le _) hi
      by_contra! h
      rw [show high (t i)=1 from ite_eq_left h] at q
      omega
    have := D.floor _ hj
    have := D.size _ hj
    omega
  have x := sum_le_sum row
  rw [sum_const,smul_eq_mul,D.card,mul_one,D.exact k high] at x
  have u : (∑ i ∈ R\P,t i*high (t i)) = 0 :=
    sum_eq_zero fun i hi => by have := le i hi; simp [high,show ¬6 ≤ t i by omega]
  rw [← sum_sdiff sp,u,zero_add] at x
  dsimp only [record]
  simpa only [high,big,mul_ite,mul_zero,mul_one] using x

lemma limit (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (small : 4*n-(record P t).v ≤ 2) :
    (record P t).T≤7 ∧ (record P t).H≤25 → n+2*(4*n-(record P t).v) ≤ (record P t).H := by
  rintro ⟨m,z⟩
  have s0 := k.2.2
  have p (i : V) (hi : i ∈ P) : t i ≤ 7 := (le_sup hi).trans m
  have l := D.ample k sp le
  have f : 4 ≤ ∑ i ∈ P,high (t i) := by
    have u : (∑ i ∈ P,big (t i)) ≤ 7*∑ i ∈ P,high (t i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have := p i hi
      unfold big high
      split <;> omega
    change (record P t).H ≤ _ at u
    have := k.2.1
    omega
  have w : (∑ i ∈ R,(t i-6)) ≤ 1 := by
    have u : (∑ i ∈ R\P,(t i-6)) = 0 := sum_eq_zero fun i hi =>
      Nat.sub_eq_zero_of_le (by have := le i hi; omega)
    have c : 6*(∑ i ∈ P,high (t i))+(∑ i ∈ P,(t i-6))=(record P t).H := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold big high
      split <;> omega
    rw [← sum_sdiff sp,u,zero_add]
    omega
  have row (j) (hj : j ∈ L) : 1+2*(∑ i ∈ F j,low (t i)) ≤ ∑ i ∈ F j,high (t i) := by
    have u (i : V) (_ : i ∈ F j) : t i+3*low (t i) ≤ 5+high (t i)+(t i-6) := by
      unfold high low
      split_ifs <;> omega
    have y := sum_le_sum u
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      D.size _ hj] at y
    have q := (sum_le_sum_of_subset (f:=fun i => t i-6) (D.sub _ hj)).trans w
    have h := D.floor _ hj
    by_cases v : 0 < (∑ i ∈ F j,high (t i))
    · omega
    have e : (∑ i ∈ F j,t i) ≤ (F j).card*5 := by
      apply sum_le_card_nsmul
      intro i hi
      have q := single_le_sum (f:=fun i => high (t i)) (fun _ _ => Nat.zero_le _) hi
      by_contra! h
      rw [show high (t i)=1 from ite_eq_left h] at q
      omega
    have := D.size _ hj
    omega
  have x := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,D.card,mul_one,← mul_sum,D.exact k low,D.exact k high] at x
  have u : (∑ i ∈ R\P,t i*high (t i)) = 0 :=
    sum_eq_zero fun i hi => by have := le i hi; simp [high,show ¬6 ≤ t i by omega]
  rw [← sum_sdiff sp (f:=fun i => t i*high (t i)),u,zero_add] at x
  have a := D.amount k sp
  have h : 4*n-(record P t).v ≤ ∑ i ∈ R,t i*low (t i) := by
    apply le_trans _ (sum_le_sum_of_subset (show R\P ⊆ R from sdiff_subset))
    rw [show 4*n-(record P t).v = ∑ i ∈ R\P,t i by omega]
    apply sum_le_sum
    intro i hi
    have g := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) hi
    simp only [low,ite_eq_left (show t i ≤ 2 by omega),mul_one,le_refl]
  dsimp only [record] at h ⊢
  simpa only [high,big,mul_ite,mul_zero,mul_one] using
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) n) x)


lemma low_bound (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (m : (record P t).T ≤ 6) (small : 4*n-(record P t).v ≤ 2) :
    4*n-(record P t).v = 0 := by
  have p (i : V) (hi : i ∈ R) : t i ≤ 6 := by
    by_cases v : i ∈ P
    · exact (le_sup v).trans m
    exact (le _ (mem_sdiff.mpr ⟨hi,v⟩)).trans (by decide)
  have row (j) (hj : j ∈ L) : (∑ i ∈ F j,low (t i))=0 := by
    have g : (∑ i ∈ F j,(t i+4*low (t i))) ≤ (F j).card*6 := by
      apply sum_le_card_nsmul
      intro i hi
      have := p _ (D.sub _ hj hi)
      unfold low
      split <;> omega
    rw [sum_add_distrib,← mul_sum,D.size _ hj] at g
    have a := k.2.2
    have := D.floor _ hj
    omega
  have z : (∑ i ∈ R,t i*low (t i))=0 := (D.exact k low).symm.trans (sum_eq_zero row)
  have a := D.amount k sp
  have h : (∑ i ∈ R\P,t i) ≤ ∑ i ∈ R,t i*low (t i) := by
    apply le_trans _ (sum_le_sum_of_subset (show R\P ⊆ R from sdiff_subset))
    apply sum_le_sum
    intro i hi
    have g := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) hi
    simp only [low,ite_eq_left (show t i ≤ 2 by omega),mul_one,le_refl]
  omega

lemma rem_bound (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (m : (4*n-(record P t).v)%4 ≠ 0) :
    n*s+3 ≤ (record P t).w+4*(4*n-(record P t).v) := by
  have a := D.amount k sp
  have e : (∑ i ∈ R\P,t i) = 4*n-(record P t).v := by omega
  have f : ∃ i ∈ R\P,0<t i ∧ t i<4 := by
    by_contra! none
    have p : 4 ∣ ∑ i ∈ R\P,t i :=
      dvd_sum fun i hi => by
        have u := le i hi
        by_cases g : 0 < t i
        · exact (le_antisymm u (none i hi g)).symm.dvd
        rw [show t i=0 by omega];exact dvd_zero _
    rw [e] at p
    omega
  obtain ⟨i,hi,l,r⟩ := f
  have bound (j : V) (hj : j ∈ R\P) : (t j)^2 ≤ 4*t j := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (le _ hj)
  have z := sum_le_sum (s:=(R\P).erase i) fun j hj => bound _ (mem_of_mem_erase hj)
  have v : (t i)^2+3 ≤ 4*t i := by interval_cases t i <;> decide
  have u : (∑ j ∈ R\P,(t j)^2)+3 ≤ 4*(4*n-(record P t).v) := by
    rw [← e,mul_sum,← add_sum_erase _ (fun j => (t j)^2) hi,
      ← add_sum_erase _ (fun j => 4*t j) hi]
    omega
  have h := sum_le_sum D.floor
  rw [sum_const,smul_eq_mul,D.card,D.exact k (fun z => z)] at h
  simp only [← pow_two] at h
  rw [← sum_sdiff sp] at h
  dsimp only [record] at u ⊢
  omega

lemma terminal (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (f : finish n s (record P t)) : False := by
  unfold finish at f
  rcases of_decide_eq_true f with ⟨m,z⟩|z|⟨m,h,u,z⟩|⟨m,h,z⟩
  · exact z.not_ge (D.rem_bound k sp le m)
  · exact z.not_ge (D.ample k sp le)
  · exact z.not_ge (D.limit k sp le u ⟨m,h⟩)
  exact h.ne' (D.low_bound k sp le m z)


lemma check (sp : P ⊆ R) (ge : ∀ i ∈ P,h ≤ t i) (le : ∀ i ∈ R\P,t i ≤ h)
    (ok : test b n s d h (record P t)) : False := by
  induction d generalizing h P with
  | zero => simp [test] at ok
  | succ d ih =>
    rw [test] at ok
    split at ok
    · rename_i f
      rcases f with a|a|⟨k,a⟩
      · exact a.not_ge (D.cut sp ge le)
      · exact a.not_ge (D.gram _ sp)
      have := D.amount k sp
      omega
    split at ok
    · rename_i l
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact D.terminal ok.1 sp (fun i hi => (le _ hi).trans l) ok.2
    split at ok
    · contradiction
    rw [Bool.and_eq_true] at ok
    by_cases u : ∃ i ∈ R\P,t i=h
    · obtain ⟨i,hi,rfl⟩ := u
      obtain ⟨ir,ni⟩ := mem_sdiff.mp hi
      have z := ok.2
      rw [← record_insert t ni] at z
      apply ih (insert_subset_iff.mpr ⟨ir,sp⟩) _ _ z
      · intro j hj
        rcases mem_insert.mp hj with rfl|v
        · exact le_rfl
        exact ge _ v
      intro j hj
      exact le _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun v =>
        (mem_sdiff.mp hj).2 (mem_insert_of_mem v)⟩)
    exact ih sp (fun i hi => by have := ge i hi; omega) (fun i hi => by
      have := le i hi
      have v : t i ≠ h := fun e => u ⟨i,hi,e⟩
      omega) ok.1

theorem reject (le : ∀ i ∈ R,t i ≤ h) (ok : verified b n s h) : False := by
  refine D.check (P:=∅) (d:=30) (empty_subset _) (h:=h) (by simp)
    (fun i hi => le i (mem_sdiff.mp hi).1) ?_
  simpa [verified,record] using ok

end Survey

theorem exclude (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (sz : C.card+1=r) (lc : L ⊆ C) (nl : L.card=n)
    (size : ∀ j ∈ L,(block G X j\C).card=4)
    (floor : ∀ j ∈ L,s ≤ cnt G (block G X j\C) C)
    (ceil : ∀ i ∈ X\C,deg G C i ≤ h) (ok : verified C.card n s h) : False := by
  let R := X\C
  have equal (j : V) (hj : j ∈ L) : block G X j\C = R.filter (G.Adj j) := by
    ext i
    simp only [block,mem_sdiff,mem_insert,mem_filter,R]
    constructor
    · rintro ⟨e|⟨a,b⟩,g⟩
      · exact False.elim (g (e ▸ lc hj))
      exact ⟨⟨a,g⟩,b⟩
    rintro ⟨⟨a,g⟩,b⟩
    exact ⟨Or.inr ⟨a,b⟩,g⟩
  let F j := block G X j\C
  let t i := deg G C i
  have flow (f : ℕ → ℕ) :
      (∑ j ∈ L,∑ i ∈ F j,f (t i)) = ∑ i ∈ R,deg G L i*f (t i) := by
    unfold F
    rw [sum_congr rfl (fun j hj => by rw [equal j hj,sum_filter]),sum_comm]
    apply sum_congr rfl
    intro i _
    rw [deg,← smul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl fun j _ => by simp only [adj_comm (G:=G) (v:=j)]
  suffices Survey R L F t C.card n s from this.reject ceil ok
  refine ⟨nl,fun j hj => by unfold F; rw [equal j hj]; exact filter_subset ..,size,floor,?_,?_,?_⟩
  · intro f
    rw [flow]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ lc))
  · intro k f
    have e := eq_of_subset_of_card_le lc (nl.trans k.1).symm.le
    rw [flow,e]
  intro P sp
  exact bound pal cl sz (disjoint_sdiff_self_right.mono_right sp) (fun i => weight (t i))

end Palm

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Willow
open Local617 Quartz Gem
variable {N : SimpleGraph V} {Z H I : ℕ} {pay : Gate}

theorem first_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  intro wc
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
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_,x,mem_filter.mpr ⟨v,by linarith⟩,ny,wc⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)


lemma first_clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact first_cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact first_cluster P za ok hi j l


end Willow


namespace Larch
open Local617 Quartz Gem Cedar Maple
variable {N : SimpleGraph V} {Z H I m n T d S p q u : ℕ} {pay : Gate} {i j : V}

def low (N : SimpleGraph V) (X C : Finset V) (r Z : ℕ) :=
  C.filter fun j => (block N X j).card=r+Z

structure Scene (N : SimpleGraph V) (X C : Finset V) (i : V) (r Z H a I S d E : ℕ) (δ : ℝ)
    (pay : Gate) : Prop where
  P : Pivot N X r Z H a δ pay
  A : Cluster N X C r Z
  large : 17 ≤ r
  za : Z*a < r
  pa : Z+3 ≤ a
  peak : i ∈ X\C
  di : Gem.holes N C i=d
  tax : E=∑ j ∈ C,Willow.tax N X r Z j
  budget : ∃ j ∈ low N X C r Z,Willow.Local N X (block N X j) r Z I
  floor : ∀ j ∈ low N X C r Z,S ≤ cnt N (block N X j\C) C

def Support (r Z H I S d E : ℕ) (pay : Gate) : Prop :=
  ∃ (V : Type) (N : SimpleGraph V) (X C : Finset V) (i : V) (a : ℕ) (δ : ℝ),
    Scene N X C i r Z H a I S d E δ pay

variable {E : ℕ}
theorem gather (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z)
    (cheap : Willow.Local N X C r Z I)
    (budget : ∃ j ∈ C,(block N X j).card=r+Z ∧ Willow.Local N X (block N X j) r Z I)
    (large : 17 ≤ r) (za : Z*a < r) (pa : Z+3 ≤ a) :
    ∃ Y F i S T d,∃ E : ℕ,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay ∧
      i ∈ F ∧ Gem.holes N C i=d ∧ (∀ j ∈ F,d ≤ Gem.holes N C j) ∧
      (E:ℝ) = ∑ j ∈ C,excess N X r Z j ∧ S = cnt N F C ∧ Support r Z H I S d E pay ∧
      Economy r Z I H S T d E ∧ (∃ j ∈ X,block N X j=Y) := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  have best : Best N X C (block N X i) (block N X i\C) r Z H := by
    refine ⟨O,?_⟩
    intro j hj
    let D := Pool.holes (fromGraph N) C j
    have dc : D ⊆ C := filter_subset ..
    by_cases f : ∀ k ∈ D,(1:ℝ) ≤ excess N X r Z k
    · left
      change (D.card:ℝ) ≤ _
      have u : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,excess N X r Z k := sum_le_sum f
      simp only [sum_const,nsmul_eq_mul,mul_one] at u
      exact u.trans (sum_le_sum_of_subset_of_nonneg dc fun k hk _ => excess_nn P.mi k (A.sub hk))
    push Not at f
    obtain ⟨k,hk,w⟩ := f
    have kc := dc hk
    have u : (block N X k).card=r+Z := by
      rw [block_card]
      have lo := P.mi k (A.sub kc)
      unfold excess at w
      have d : deg N X k+1 < 1+(r+Z) := by exact_mod_cast (sub_lt_iff_lt_add.mp w)
      omega
    have no : j ∉ block N X k := by
      rw [← fromGraph_row N (A.sub kc)]
      exact fun h => (mem_filter.mp hk).2 ((fromGraph N).sym (mem_filter.mp h).2)
    have up := added P (orbit P A kc u) no
    have t := top k (mem_filter.mpr ⟨kc,u⟩)
    right
    omega

  let F := block N X i\C
  let E := ∑ j ∈ C,Willow.tax N X r Z j
  have count : F.card = Z+1 := O.count
  have sz := O.size
  have sum := orbit_sum O
  have e : (E:ℝ) = ∑ j ∈ C,excess N X r Z j := tax_eq P A
  obtain ⟨x,hx,minx⟩ := F.exists_min_image (Gem.holes N C) (card_pos.mp (by omega))
  have f (j) (hj : j ∈ F) : deg N C j + Gem.holes N C j=C.card := by
    rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,
      deg_compl N (disjoint_left.mp O.sides hj)]
  have h := f x hx
  refine ⟨_,_,x,_,deg N C x,_,E,best,P.stop _ (A.sub ic) s,hx,rfl,minx,e,rfl,?_,⟨
    O.small _ hx,by have := O.large _ hx; omega,by omega,?_,?_,?_,?_,?_,?_⟩,⟨i,A.sub ic,rfl⟩⟩
  · obtain ⟨j,hj,y,w⟩ := budget
    refine ⟨V,N,X,C,x,a,δ,P,A,large,za,pa,
      mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩,rfl,rfl,
      ⟨j,mem_filter.mpr ⟨hj,y⟩,w⟩,?_⟩
    intro k hk
    have v := top k hk
    have := orbit_sum (orbit P A (mem_filter.mp hk).1 (mem_filter.mp hk).2)
    omega
  · exact cheap.imp_right (fun w => Nat.cast_lt.mp (e.trans_lt w))
  · change _ ≤ ∑ j ∈ F,deg N C j
    rw [← add_sum_erase F _ hx]
    apply Nat.add_le_add_left
    have p : Z=(F.erase x).card := by have := card_erase_add_one hx; omega
    rw [p,← mul_one (F.erase x).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have g := (mem_erase.mp hj).2
    have := f j g
    have := O.large _ g
    omega
  · rw [← O.count,← smul_eq_mul,← sum_const,cnt]
    apply sum_le_sum
    intro j hj
    have := f j hj
    have := minx j hj
    omega
  · have g := O.amount
    unfold miss at sum
    linarith only [g,sum]
  · rcases best.gain _ hx with a|a
    · exact Or.inl (Nat.cast_le.mp (a.trans_eq e.symm))
    right
    linarith only [sum,a]
  intro n hn p q u ok
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := P.mi _ (A.sub c)
    unfold Willow.tax
    omega
  have nl : n ≤ L.card := by
    have := card_sdiff_add_card_eq_card lc
    have := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨R,rl,rr⟩ := L.exists_subset_card_eq nl
  have aux (j) (hj : j ∈ R) := orbit P A (lc (rl hj)) (mem_filter.mp (rl hj)).2
  rw [← rr,← show C.card-deg N C x=Gem.holes N C x by omega]
  apply Birch.affine P.core.pal (fun i hi j hj ne => (A.cl _ hi _ hj).resolve_left ne)
    A.size (rl.trans lc) (mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩)
    (fun j hj => (aux j hj).count) _ (by rw [show C.card=r-1 by omega]; exact ok)
  intro j hj
  have := orbit_sum (aux j hj)
  have := top j (rl hj)
  omega



namespace Scene
variable (B : Scene N X C i r Z H a I S d E δ pay)
include B

lemma pairwise : ∀ i ∈ C,∀ j ∈ C,i ≠ j → N.Adj i j :=
  fun i hi j hj ne => (B.A.cl i hi j hj).resolve_left ne

lemma count : r-1-E ≤ (low N X C r Z).card := by
  let L := low N X C r Z
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    rw [B.tax]
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := B.P.mi _ (B.A.sub c)
    unfold Willow.tax
    omega
  have := card_sdiff_add_card_eq_card lc
  have := B.A.size
  change _ ≤ L.card
  omega

lemma edge (hj : j ∉ C) : deg N C j+Gem.holes N C j=r-1 := by
  rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,deg_compl N hj]
  have := B.A.size
  omega

lemma strong (hj : j ∉ C) (large : 2*(r-1)+(Z+1)*(Z+2)<2*(S+deg N C j))
    (k : V) (hk : k ∈ low N X C r Z) : j ∈ block N X k\C := by
  refine mem_sdiff.mpr ⟨?_,hj⟩
  by_contra ne
  have O := orbit B.P B.A (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have u := added B.P O ne
  have s := B.floor _ hk
  have v := orbit_sum O
  have t := B.edge hj
  linarith only [t,u,s,v,large]

lemma many (hj : j ∉ C) (large : 2*(r-1)+(Z+1)*(Z+2)<2*(S+deg N C j)) :
    r-1-E ≤ deg N C j := by
  have t : low N X C r Z ⊆ C.filter (N.Adj j) := by
    intro k hk
    have h := (mem_filter.mp hk).1
    have e := (mem_sdiff.mp (B.strong hj large _ hk)).1
    refine mem_filter.mpr ⟨h,?_⟩
    rcases mem_insert.mp e with rfl|w
    · contradiction
    exact (mem_filter.mp w).2.symm
  exact B.count.trans (card_le_card t)

lemma near (p : 1 ≤ d) (u : d ≤ E) : Juniper.Near N X C r Z d i :=
  ⟨B.A.sub,B.pairwise,B.A.size,B.peak,
    (Pool.card_holes _ _ _).symm.trans B.di,p,B.P.mi,u.trans_eq B.tax⟩

end Scene

theorem Support.banned (b : Support r Z H I S d E pay) (p0 : 1 ≤ d) (u0 : d ≤ E)
    {v : ℕ} (ok : Juniper.ban r Z d p q u v) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  exact (B.near p0 u0).banned B.P.core B.za (B.P.core.half17 B.large) B.pa ok

theorem Support.ten (b : Support 24 3 H I S 10 E pay) (u0 : 10 ≤ E) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) u0
  obtain ⟨h,l⟩ := mem_sdiff.mp q.out
  exact Juniper.ten B.P.core B.za B.pa (insert_subset_iff.mpr ⟨h,q.sub⟩)
    ((card_insert_of_notMem l).trans q.n) q.small q.mi (q.inner B.P.core)

theorem Support.three (b : Support 24 1 H I S 3 E pay)
    (s : 21 ≤ S) (l : 3 ≤ E) (u : E ≤ 4) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) l
  have hi := (mem_sdiff.mp B.peak).2
  have x := B.edge hi
  rw [B.di] at x
  have n := B.A.size
  have large : 2*(24-1)+(1+1)*(1+2)<2*(S+deg N C i) := by omega
  refine q.small_case B.P.core (L:=low N X C 24 1)
    (fun _ hj => mem_insert_of_mem (mem_filter.mp hj).1)
    (by have := B.count; omega) ?_
  intro y hy
  have O := orbit B.P B.A (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have a := B.strong hi large _ hy
  have c := card_erase_add_one a
  have g := O.count
  refine le_trans (card_le_card (show (X\insert i C).filter (N.Adj y) ⊆
      (block N X y\C).erase i from ?_)) (by omega)
  intro j hj
  obtain ⟨k,e⟩ := mem_filter.mp hj
  obtain ⟨v,w⟩ := mem_sdiff.mp k
  simp only [mem_insert,not_or] at w
  exact mem_erase.mpr ⟨w.1,mem_sdiff.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨v,e⟩),w.2⟩⟩

lemma toll (B : Scene N X C i 24 3 8 a I S d E δ pay)
    (O : Orbit N X C Y F 24 3 8) (hj : j ∈ F) (u : E ≤ 15) :
    (deg N C j:ℝ) ≤ 6+excess N X 24 3 j := by
  let L := Pool.holes (fromGraph N) C j
  have sub : L ⊆ C := filter_subset ..
  have l : 8 ≤ L.card := O.small _ hj
  have m : ∃ y ∈ L,Willow.tax N X 24 3 y ≤ 1 := by
    by_contra! z
    have v : L.card*2 ≤ E := by
      apply le_trans _ ((sum_le_sum_of_subset (f:=Willow.tax N X 24 3) sub).trans B.tax.symm.le)
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y hy => z _ hy
    omega
  obtain ⟨y,hy,k⟩ := m
  have p := Quartz.pair (Z:=3) B.P.core B.A.sub (O.sub (O.sf hj))
    (B.A.sub (sub hy)) (disjoint_left.mp O.sides hj) (mem_filter.mp hy).2 (B.A.cl y (sub hy))
  have a := B.edge (disjoint_left.mp O.sides hj)
  have e : excess N X 24 3 y ≤ 1 := by
    have v : deg N X y+1 ≤ 1+(24+3) := by unfold Willow.tax at k; omega
    unfold excess
    rw [sub_le_iff_le_add]
    exact_mod_cast v
  have v := B.A.size
  norm_num at a
  rify at v a
  unfold Gem.holes at a
  norm_num at p
  linarith only [a,v,p,e]


theorem Support.rich (b : Support 24 3 8 20 S d E pay)
    (s : 28 ≤ S) (l : 11 ≤ d) (u : d ≤ 13) (e : E ≤ 15) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  obtain ⟨y,hy,w⟩ := B.budget
  let Y := block N X y
  let F := Y\C
  have O : Orbit N X C Y F 24 3 8 := orbit B.P B.A (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have hi := (mem_sdiff.mp B.peak).2
  have x := B.edge hi
  rw [B.di] at x
  have v : i ∈ F := B.strong hi (by omega) _ hy
  have g : S ≤ cnt N F C := B.floor _ hy
  have k := O.count
  have c := card_erase_add_one v
  have h : ∃ j ∈ F.erase i,6 ≤ deg N C j := by
    by_contra! p
    have q := cnt_ub N (F.erase i) C 5 (fun j hj => by have := p j hj; omega)
    have := cnt_erase N C v
    omega
  obtain ⟨j,hj,p⟩ := h
  have jf := (mem_erase.mp hj).2
  have t := B.many (disjoint_left.mp O.sides jf) (by omega)
  let f := excess N X 24 3
  have a : (E:ℝ)=∑ j ∈ C,f j := by rw [B.tax]; exact tax_eq B.P B.A
  have r : (E:ℝ)+f i+f j<20 := by
    have tw : (∑ j ∈ Y,f j)<20 := by
      have := w.resolve_left (by decide)
      norm_num at this
      exact this
    rw [O.add,← a,← add_sum_erase F _ v] at tw
    have q := single_le_sum (f:=f) (s:=F.erase i)
      (fun z hz => excess_nn B.P.mi z (O.sub (O.sf (mem_of_mem_erase hz)))) hj
    linarith only [tw,q]
  have z : 33 ≤ (E:ℝ)+deg N C i+deg N C j := by exact_mod_cast (show 33 ≤ E+deg N C i+deg N C j by omega)
  unfold f at r
  linarith only [r,z,toll B O v e,toll B O jf e]


def test (b n s h p q u : ℕ) : Bool :=
  (List.range (b+1)).all (fun t => decide ((p*t-q)*t ≤ u*(t-1)*(t-2))) &&
  (List.range (b+1)).all (fun t => decide (t ≤ h ∨ b+10 < s+t ∨
      u*(b-t)*(b-t-1)+min n t*(p*t-q)<n*(p*s-q*4))) &&
  Palm.verified b n s h

lemma Support.trim {s h : ℕ} (b : Support r 3 H I S d E pay)
    (s₀ : s ≤ S) (e : E < H) (n₀ : n=r-1-E)
    (ok : test (r-1) n s h p q u) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  obtain ⟨R,rl,rr⟩ := (low N X C r 3).exists_subset_card_eq (n₀.trans_le B.count)
  have lc : R ⊆ C := rl.trans (filter_subset ..)
  have c := B.A.size
  have eq : r-1=C.card := by omega
  rw [eq,test,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at ok
  have sz (k) (hk : k ∈ R) : (block N X k\C).card=4 :=
    (orbit B.P B.A (mem_filter.mp (rl hk)).1 (mem_filter.mp (rl hk)).2).count
  have floor (k) (hk : k ∈ R) : s ≤ cnt N (block N X k\C) C :=
    s₀.trans (B.floor k (rl hk))
  refine Palm.exclude B.P.core.pal B.pairwise c lc rr sz floor ?_ ok.2
  intro j hj
  have t : deg N C j ≤ C.card := card_filter_le ..
  have v := of_decide_eq_true (ok.1.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le t)))
  rcases v with y|y|y
  · exact y
  · obtain ⟨a,q⟩ := mem_sdiff.mp hj
    have w := B.many q (by omega)
    have sub := insert_subset_iff.mpr ⟨a,B.A.sub⟩
    have g := B.P.few _ sub ((card_insert_of_notMem q).trans c)
    rw [mass_insert _ q] at g
    have cl : mass Nᶜ C = 0 := indep_mass ((SimpleGraph.isIndepSet_compl N).mpr B.pairwise)
    have f := deg_compl N q
    omega
  have f := Birch.affine B.P.core.pal B.pairwise c lc hj sz floor (p:=p) (q:=q) (u:=u)
    (fun t ht => of_decide_eq_true (ok.1.1 _ (List.mem_range.mpr (Nat.lt_succ_of_le ht))))
  rw [rr] at f
  exact (y.not_ge f).elim


def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Willow.Trial r Z H I pay ∧ Willow.choice r Z I ∧
    (Elm.Close r Z H pay ∨ ∀ S T d E, Economy r Z I H S T d E → Support r Z H I S d E pay →
      Offer r Z H S d E pay ∨ r=25 ∧ Z=1 ∧ H=3 ∧ S ≤ 23 ∧ d=3 ∧ E=3)

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (rescue : r=25 → Z=1 → ∀ {C Y F : Finset V} {i : V}, Pivot N X r Z 3 a δ pay →
      Orbit N X C Y F r Z 3 → (∃ j ∈ X,block N X j=Y) → i ∈ F →
      Gem.holes N C i=3 → 3=∑ j ∈ C,excess N X r Z j → cnt N F C ≤ 23 → False)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h,l,wc⟩ := Willow.first_clump P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,lo,b,t,y,e,cx⟩ := gather P h l wc hr za pa
  rcases c with c|c
  · exact c P o s
  rcases c S T d E e y with f|⟨rf,zf,hf,sf,df,ef⟩
  · exact f P o.toOrbit s hi di lo b t
  subst H E
  norm_num at b
  exact rescue rf zf P o.toOrbit cx hi (di.trans df) b (by omega)


open Ash (best lone)

lemma plan26 (p : 1 ≤ Z) (q : Z*(Z+3) < 26) : Plan 26 Z (Tundra.gate 26 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test26z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · left; exact afford (e:=0) (L:=7) (M:=24) (by omega) (by omega) (by omega) ⟨0x132e8,0x6f9c,0xef9,503,0x136513,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 15
      · have red := crop (m:=24) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=3) (m:=2) (l:=20) (by omega) (by omega) (by omega) ⟨0x12962,0x64ae,0x181f8,0x1c821a,by decide +kernel⟩
      left; exact spear (e:=16) (by omega) ⟨0x10a97,0x64ae,0x1632d,0x3a685c,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13112,0x50b6,0x174da,0x1525bf,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13123,0x435a,0x16701,0x151529,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x1312f,0x39c9,0x15d19,0x150951,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test26z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · left; exact afford (e:=0) (L:=10) (M:=47) (by omega) (by omega) (by omega) ⟨0x12e08,0x7530,0xd7b,464,0x190ae6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · have red := crop (m:=25) (n:=19) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=4) (l:=18) (by omega) (by omega) (by omega) ⟨0x12a5c,0x50b6,0x2f4c4,0x1c7a45,by decide +kernel⟩
      left; exact spear (e:=7) (by omega) ⟨0x11776,0x50b6,0x2e1de,0x2e4f57,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=25) (n:=16) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=5) (l:=16) (by omega) (by omega) (by omega) ⟨0x12a6e,0x435a,0x2e6ec,0x1c6a13,by decide +kernel⟩
      left; exact spear (e:=10) (by omega) ⟨0x10e77,0x435a,0x2caf5,0x36e333,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=25) (n:=14) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=6) (l:=14) (by omega) (by omega) (by omega) ⟨0x12a7a,0x39c9,0x2dd04,0x1c5e99,by decide +kernel⟩
      left; exact spear (e:=12) (by omega) ⟨0x10919,0x411b,0x28fb7,0x3c0882,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x12ca4,0xec10,0x38d1,0x2fb0,0x1e516,0x1b1e65,⟨0x9a90,0x69a,0x212b,756,0x2592,192⟩,by decide +kernel⟩
      left; exact spear (e:=17) (by omega) ⟨0xfe92,0x4e20,0x1e8f2,0x4630f3,by decide +kernel⟩
    · left; exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x12ced,0xd913,0x33d3,0x2a5a,0x1aa6d,0x1ada36,⟨0xad8d,0x5ed,0x25e0,778,0x279e,202⟩,by decide +kernel⟩
    · left; exact best (e:=0) (m:=12) (by omega) (by omega) ⟨0x13021,0xcc9c,0x2eb2,0x2637,0x174a8,0x1a399d,⟨0xba04,0x5cd,0x27cd,783,0x28fa,224⟩,by decide +kernel⟩
  · refine ⟨6,70,Or.inr (by decide +kernel),Reed.test26z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · left; exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x13130,0x523d,0x1068,146,0x20a48e,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 5
      · omega
      exact (sup.banned (p:=1) (q:=0) (u:=0) (v:=18) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 10
      · have red := crop (m:=27) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=7) (m:=9) (by omega) (by omega) ⟨0x11ffc,0xda63,0x3cb4,0x2f22,0x2f7d5,0x344747,⟨0xac3d,0x7d5,0x29f0,911,0x34df,172⟩,by decide +kernel⟩
      by_cases cost11 : E ≤ 15
      · have red := crop (m:=29) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=11) (m:=11) (by omega) (by omega) ⟨0x115fa,0xcefc,0x3f80,0x2ebc,0x2e058,0x3d6d8e,⟨0xb7a4,0x669,0x3126,880,0x3732,167⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=13) (by omega) (by omega) ⟨0x10be4,0xc525,0x4222,0x2e5c,0x2d69d,0x48bf2d,⟨0xc17b,0x57f,0x389a,886,0x3785,184⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 14
      · have red := crop (m:=29) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=8) (m:=12) (by omega) (by omega) ⟨0x11aa3,0xc2c8,0x38e4,0x29b8,0x29f7b,0x36aeb1,⟨0xc3d8,0x634,0x3319,879,0x3829,187⟩,by decide +kernel⟩
      left; exact best (e:=15) (m:=14) (by omega) (by omega) ⟨0x110f7,0xb9a1,0x3b45,0x296c,0x28d87,0x464c9e,⟨0xccff,0x563,0x3a64,881,0x397e,184⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=81) (by omega) (by omega) (by omega) ⟨0x13130,0xad9d,0x15e0,285,0x20a48e,by decide +kernel⟩
      by_cases cost9 : E ≤ 14
      · have red := crop (m:=30) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=9) (m:=14) (by omega) (by omega) ⟨0x11971,0xb2c2,0x348a,0x2591,0x24c4c,0x38bbe1,⟨0xd3de,0x59f,0x38a5,853,0x3a8c,196⟩,by decide +kernel⟩
      left; exact best (e:=15) (m:=15) (by omega) (by omega) ⟨0x11475,0xaea2,0x359c,0x2573,0x2478f,0x4612ed,⟨0xd7fe,0x548,0x3c8f,897,0x3aa3,205⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=80) (by omega) (by omega) (by omega) ⟨0x13130,0x9c40,0x1482,269,0x20a48e,by decide +kernel⟩
      left; exact best (e:=10) (m:=16) (by omega) (by omega) ⟨0x116d0,0xa41b,0x30d2,0x222f,0x1f79e,0x3ae6c1,⟨0xe285,0x52e,0x3efe,901,0x3c86,217⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=79) (by omega) (by omega) (by omega) ⟨0x13130,0x8e0c,0x134d,257,0x20a48e,by decide +kernel⟩
      left; exact best (e:=11) (m:=17) (by omega) (by omega) ⟨0x117a8,0x9a03,0x2cac,0x1f74,0x1951d,0x3c92ef,⟨0xec9d,0x514,0x424c,922,0x3fad,217⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=78) (by omega) (by omega) (by omega) ⟨0x13130,0x8236,0x123a,248,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=12) (L:=12) (M:=69) (by omega) (by omega) (by omega) ⟨0x11590,0x8236,0xc27,438,0x3a0b5c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=77) (by omega) (by omega) (by omega) ⟨0x13130,0x7832,0x1145,242,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=69) (by omega) (by omega) (by omega) ⟨0x11222,0x7832,0xc27,402,0x3d3c56,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · left; exact afford (e:=0) (L:=14) (M:=76) (by omega) (by omega) (by omega) ⟨0x13130,0x6f9c,0x1068,239,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=69) (by omega) (by omega) (by omega) ⟨0x10eba,0x6f9c,0xc27,345,0x406ad7,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · left; exact afford (e:=0) (L:=15) (M:=75) (by omega) (by omega) (by omega) ⟨0x13130,0x682b,0xfa0,244,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=69) (by omega) (by omega) (by omega) ⟨0x10b56,0x682b,0xc27,280,0x4396dc,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · left; exact afford (e:=0) (L:=16) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x61a8,0xeea,263,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=69) (by omega) (by omega) (by omega) ⟨0x107f8,0x61a8,0xc27,299,0x46c073,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · have red := crop (m:=26) (n:=20) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x5bea,0xeea,235,0x20a48e,by decide +kernel⟩
      by_cases cost6 : E ≤ 16
      · left; exact afford (e:=6) (L:=17) (M:=73) (by omega) (by omega) (by omega) ⟨0x12100,0x5bea,0xe44,217,0x2f7598,by decide +kernel⟩
      left; exact afford (e:=17) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x1049e,0x5bea,0xc27,318,0x49e773,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=26) (n:=21) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=18) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x56cf,0xeea,133,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=5) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x1236c,0x56cf,0xdac,191,0x2d3b44,by decide +kernel⟩

lemma plan25 (p : 1 ≤ Z) (q : Z*(Z+3) < 25) : Plan 25 Z (Tundra.gate 25 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test25z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · left; exact afford (e:=0) (L:=7) (M:=23) (by omega) (by omega) (by omega) ⟨0x136ce,0x6f9c,0xe7e,657,0x122499,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=23) (n:=21) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        right; omega
      by_cases cost4 : E ≤ 14
      · have red := crop (m:=23) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=4) (m:=2) (l:=19) (by omega) (by omega) (by omega) ⟨0x12980,0x64cf,0x181b3,0x1dc7bc,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x10cdc,0x64cf,0x1650f,0x373950,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134c2,0x50d2,0x1781a,0x13ed06,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134d5,0x4373,0x16a36,0x13dc38,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134e3,0x39df,0x16049,0x13d026,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test25z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 13 ≤ d
    · left; exact afford (e:=0) (L:=13) (M:=45) (by omega) (by omega) (by omega) ⟨0x1323a,0x5a25,0xdf7,405,0x17d648,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 14
      · have red := crop (m:=25) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=4) (m:=5) (l:=16) (by omega) (by omega) (by omega) ⟨0x1221a,0x50d2,0x2ec12,0x25a260,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x102c3,0x50d2,0x2ccbb,0x40f2de,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 14
      · have red := crop (m:=25) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=6) (l:=14) (by omega) (by omega) (by omega) ⟨0x11e87,0x4373,0x2da88,0x28b7ca,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x100da,0x4373,0x2bcdb,0x42a307,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · omega
      left; exact best (e:=6) (m:=9) (by omega) (by omega) ⟨0x11f81,0xeeaa,0x4259,0x360c,0x1fe8b,0x28df2c,⟨0x97f6,0x665,0x24c6,850,0x26fd,197⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=24) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=7) (M:=48) (by omega) (by omega) (by omega) ⟨0x1323a,0xa76a,0xde4,690,0x17d648,by decide +kernel⟩
      left; exact afford (e:=10) (L:=7) (M:=45) (by omega) (by omega) (by omega) ⟨0x11d49,0xa76a,0xe27,623,0x29ca8a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=25) (n:=12) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x13363,0xdfe8,0x3195,0x2aa2,0x1aecb,0x1960c6,⟨0xa6b8,0x72f,0x21a8,774,0x2799,213⟩,by decide +kernel⟩
      left; exact afford (e:=13) (L:=8) (M:=45) (by omega) (by omega) (by omega) ⟨0x11484,0x927c,0xe3d,539,0x3164d9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=26) (n:=11) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x131b4,0xcc95,0x2dbc,0x2653,0x1663c,0x194ce6,⟨0xba0b,0x664,0x2730,822,0x2aa5,236⟩,by decide +kernel⟩
      left; exact afford (e:=14) (L:=9) (M:=45) (by omega) (by omega) (by omega) ⟨0x1100c,0x8236,0xe3d,460,0x354a7f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=26) (n:=12) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=10) (M:=46) (by omega) (by omega) (by omega) ⟨0x1323a,0x7530,0xd1a,567,0x17d648,by decide +kernel⟩
      left; exact afford (e:=13) (L:=10) (M:=45) (by omega) (by omega) (by omega) ⟨0x110aa,0x7530,0xe3d,379,0x34bfe5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=26) (n:=13) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=11) (M:=46) (by omega) (by omega) (by omega) ⟨0x1323a,0x6a89,0xeb4,421,0x17d648,by decide +kernel⟩
      left; exact afford (e:=12) (L:=11) (M:=45) (by omega) (by omega) (by omega) ⟨0x111d7,0x6a89,0xe3d,362,0x33b94c,by decide +kernel⟩
    · left; exact best (e:=0) (m:=15) (by omega) (by omega) ⟨0x131f5,0xa34b,0x2368,0x1d9b,0x92d9,0x187191,⟨0xe355,0xb3c,0x3143,603,0x30c2,298⟩,by decide +kernel⟩
  · refine ⟨7,37,Or.inr (by decide +kernel),Reed.test25z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · left; exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x13684,0x523d,0x1458,120,0x1f7db0,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      exact (sup.banned (p:=1) (q:=1) (u:=5) (v:=10) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 11
      · have red := crop (m:=27) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=8) (m:=11) (by omega) (by omega) ⟨0x11c5f,0xc2b5,0x37f4,0x29d6,0x2891f,0x359448,⟨0xc3eb,0x6e4,0x324d,905,0x3b0e,196⟩,by decide +kernel⟩
      by_cases cost12 : E ≤ 15
      · have red := crop (m:=29) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=12) (m:=13) (by omega) (by omega) ⟨0x111f4,0xb8e1,0x3a7c,0x2985,0x27b2c,0x3ee37d,⟨0xcdbf,0x5e2,0x3a30,919,0x3bd0,203⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=14) (by omega) (by omega) ⟨0x10cbb,0xb46f,0x3bb4,0x295e,0x2719b,0x47b225,⟨0xd231,0x580,0x3e31,950,0x3c82,202⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=77) (by omega) (by omega) (by omega) ⟨0x13684,0xad9d,0x15ac,263,0x1f7db0,by decide +kernel⟩
      by_cases cost9 : E ≤ 12
      · have red := crop (m:=28) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=9) (m:=13) (by omega) (by omega) ⟨0x11a7a,0xb1d3,0x33b4,0x25a9,0x23657,0x37b680,⟨0xd4cd,0x625,0x3872,913,0x3d02,217⟩,by decide +kernel⟩
      left; exact best (e:=13) (m:=15) (by omega) (by omega) ⟨0x10ff0,0xa94f,0x35f2,0x2569,0x22663,0x410e0d,⟨0xdd51,0x563,0x40be,965,0x3ddc,225⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=76) (by omega) (by omega) (by omega) ⟨0x13684,0x9c40,0x143a,268,0x1f7db0,by decide +kernel⟩
      by_cases cost10 : E ≤ 12
      · have red := crop (m:=29) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=10) (m:=15) (by omega) (by omega) ⟨0x11765,0xa27e,0x300b,0x2243,0x1dd3f,0x39dff9,⟨0xe422,0x59a,0x3f30,965,0x3f24,241⟩,by decide +kernel⟩
      left; exact best (e:=13) (m:=16) (by omega) (by omega) ⟨0x111b9,0x9eaa,0x310e,0x2229,0x1cfd7,0x40b00b,⟨0xe7f6,0x548,0x43d9,0x3e9,0x4004,239⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=75) (by omega) (by omega) (by omega) ⟨0x13684,0x8e0c,0x12e9,281,0x1f7db0,by decide +kernel⟩
      by_cases cost11 : E ≤ 11
      · have red := crop (m:=29) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=11) (m:=16) (by omega) (by omega) ⟨0x116bf,0x97ff,0x2be2,0x1f86,0x170e2,0x3b96f7,⟨0xeea1,0x579,0x43ff,975,0x42d1,241⟩,by decide +kernel⟩
      left; exact best (e:=12) (m:=17) (by omega) (by omega) ⟨0x113e0,0x9473,0x2cd0,0x1f71,0x16cfb,0x3df3ba,⟨0xf22d,0x6e7,0x45f0,884,0x42fe,261⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=74) (by omega) (by omega) (by omega) ⟨0x13684,0x8236,0x11aa,306,0x1f7db0,by decide +kernel⟩
      left; exact best (e:=12) (m:=18) (by omega) (by omega) ⟨0x1145c,0x8a9e,0x290c,0x1d22,0x126f8,0x3ddbc5,⟨0xfc02,0x6c5,0x4938,884,0x42f9,276⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x7832,0xfab,378,0x1f7db0,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=66) (by omega) (by omega) (by omega) ⟨0x113df,0x7832,0xc85,441,0x3c78a2,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · have red := crop (m:=23) (n:=19) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=14) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x6f9c,0x1059,324,0x1f7db0,by decide +kernel⟩
      by_cases cost6 : E ≤ 13
      · left; exact afford (e:=6) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x125b4,0x6f9c,0x1046,262,0x2d7470,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=66) (by omega) (by omega) (by omega) ⟨0x11016,0x6f9c,0xc85,382,0x3faff5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=23) (n:=20) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=15) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x682b,0x10c4,279,0x1f7db0,by decide +kernel⟩
      by_cases cost5 : E ≤ 14
      · left; exact afford (e:=5) (L:=15) (M:=71) (by omega) (by omega) (by omega) ⟨0x12814,0x682b,0xf80,263,0x2b782c,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=66) (by omega) (by omega) (by omega) ⟨0x10c53,0x682b,0xc85,267,0x42e505,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=23) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=16) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x61a8,0x1100,233,0x1f7db0,by decide +kernel⟩
      by_cases cost3 : E ≤ 5
      · have red := crop (m:=25) (n:=19) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=16) (M:=71) (by omega) (by omega) (by omega) ⟨0x12d9a,0x61a8,0xf80,267,0x26dee0,by decide +kernel⟩
      by_cases cost6 : E ≤ 15
      · left; exact afford (e:=6) (L:=16) (M:=70) (by omega) (by omega) (by omega) ⟨0x124d5,0x61a8,0xecb,224,0x2e2ed8,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=66) (by omega) (by omega) (by omega) ⟨0x10895,0x61a8,0xc85,289,0x4617b4,by decide +kernel⟩
    · by_cases cost0 : E ≤ 1
      · have red := crop (m:=23) (n:=23) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x5bea,0x1121,182,0x1f7db0,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have red := crop (m:=24) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=2) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x13070,0x5bea,0x1046,155,0x2484c4,by decide +kernel⟩
      by_cases cost3 : E ≤ 4
      · have red := crop (m:=25) (n:=20) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=17) (M:=71) (by omega) (by omega) (by omega) ⟨0x12d6c,0x5bea,0xf80,193,0x27055d,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have red := crop (m:=26) (n:=19) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=5) (L:=17) (M:=70) (by omega) (by omega) (by omega) ⟨0x12771,0x5bea,0xecb,172,0x2c00c0,by decide +kernel⟩
      by_cases cost6 : E ≤ 16
      · left; exact afford (e:=6) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x12479,0x5bea,0xe27,173,0x2e7b96,by decide +kernel⟩
      left; exact afford (e:=17) (L:=17) (M:=68) (by omega) (by omega) (by omega) ⟨0x104dd,0x5bea,0xd90,344,0x4947eb,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=24) (h:=6) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=18) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x56cf,0x1121,101,0x1f7db0,by decide +kernel⟩
      left; exact afford (e:=1) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x1336a,0x56cf,0x1046,116,0x220daa,by decide +kernel⟩

lemma plan24 (p : 1 ≤ Z) (q : Z*(Z+3) < 24) : Plan 24 Z (Tundra.gate 24 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test24z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 9 ≤ d
    · left; exact afford (e:=0) (L:=9) (M:=22) (by omega) (by omega) (by omega) ⟨0x13b30,0x56cf,0x1036,426,0x10e1f4,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 4
      · exact (sup.three (by omega) (by omega) (by omega)).elim
      by_cases cost5 : E ≤ 13
      · have red := crop (m:=22) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=2) (l:=18) (by omega) (by omega) (by omega) ⟨0x1295a,0x64f3,0x18121,0x1f161b,by decide +kernel⟩
      left; exact spear (e:=14) (by omega) ⟨0x10f7a,0x64f3,0x16741,0x3406eb,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x138e5,0x50f1,0x17bc1,0x12b2f3,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x138fa,0x438e,0x16dd4,0x12a1f9,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x1390a,0x39f7,0x163e0,0x1295b1,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13915,0x32c3,0x15c60,0x128c99,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13a14,0x411b,0xb7dc,0x11c30c,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test24z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · left; exact afford (e:=0) (L:=15) (M:=45) (by omega) (by omega) (by omega) ⟨0x13702,0x4e20,0x102c,175,0x16a196,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      exact (sup.banned (p:=1) (q:=0) (u:=0) (v:=18) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 7
      · have red := crop (m:=23) (n:=16) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=5) (l:=14) (by omega) (by omega) (by omega) ⟨0x1211e,0x438e,0x2dc98,0x27a27b,by decide +kernel⟩
      left; exact spear (e:=8) (by omega) ⟨0x11702,0x438e,0x2d27c,0x2f95b1,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · omega
      by_cases cost6 : E ≤ 15
      · have red := crop (m:=25) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=6) (m:=8) (by omega) (by omega) ⟨0x121f9,0xf074,0x4124,0x3640,0x1f695,0x27b286,⟨0x962c,0x743,0x2383,925,0x2886,206⟩,by decide +kernel⟩
      left; exact spear (e:=16) (by omega) ⟨0xffc9,0x4e20,0x23849,0x42184f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · omega
      left; exact best (e:=7) (m:=10) (by omega) (by omega) ⟨0x122f7,0xdbc5,0x3aa5,0x2f6e,0x1ba61,0x29bcfe,⟨0xaadb,0x66a,0x2904,905,0x2a8c,230⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=23) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x135db,0xe163,0x305c,0x2ac9,0x1a713,0x186a58,⟨0xa53d,0x834,0x2069,838,0x28b8,211⟩,by decide +kernel⟩
      left; exact afford (e:=9) (L:=8) (M:=43) (by omega) (by omega) (by omega) ⟨0x11fd1,0x927c,0xebd,584,0x28a74f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · omega
      left; exact afford (e:=9) (L:=9) (M:=43) (by omega) (by omega) (by omega) ⟨0x11e27,0x8236,0xec4,514,0x29f5f3,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=53) (by omega) (by omega) (by omega) ⟨0x13702,0x7530,0x1a20,282,0x16a196,by decide +kernel⟩
      left; exact afford (e:=10) (L:=10) (M:=43) (by omega) (by omega) (by omega) ⟨0x11a06,0x7530,0xec4,430,0x2d34c0,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=52) (by omega) (by omega) (by omega) ⟨0x13702,0x6a89,0x1843,262,0x16a196,by decide +kernel⟩
      left; exact afford (e:=11) (L:=11) (M:=43) (by omega) (by omega) (by omega) ⟨0x115f0,0x6a89,0xec4,343,0x306e98,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=51) (by omega) (by omega) (by omega) ⟨0x13702,0x61a8,0x16a5,244,0x16a196,by decide +kernel⟩
      left; exact afford (e:=12) (L:=12) (M:=43) (by omega) (by omega) (by omega) ⟨0x111e2,0x61a8,0xec4,366,0x33a3d2,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=50) (by omega) (by omega) (by omega) ⟨0x13702,0x5a25,0x153a,229,0x16a196,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=43) (by omega) (by omega) (by omega) ⟨0x10dde,0x5a25,0xec4,388,0x36d459,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · left; exact afford (e:=0) (L:=14) (M:=49) (by omega) (by omega) (by omega) ⟨0x13702,0x53b5,0x13fb,215,0x16a196,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=43) (by omega) (by omega) (by omega) ⟨0x109e3,0x53b5,0xec4,410,0x3a003f,by decide +kernel⟩
  · refine ⟨8,20,Or.inr (by decide +kernel),Reed.test24z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 18 ≤ d
    · left; exact afford (e:=0) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x56cf,0x142b,48,0x1e5afa,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 7
      · left; exact afford (e:=0) (L:=8) (M:=74) (by omega) (by omega) (by omega) ⟨0x13cad,0xc350,0x1579,404,0x1e5afa,by decide +kernel⟩
      exact (sup.banned (p:=1) (q:=1) (u:=5) (v:=9) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=73) (by omega) (by omega) (by omega) ⟨0x13cad,0xad9d,0x139b,424,0x1e5afa,by decide +kernel⟩
      exact (sup.banned (p:=10) (q:=3) (u:=24) (v:=106) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x9c40,0xe4f,587,0x1e5afa,by decide +kernel⟩
      exact (sup.ten (by omega)).elim
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=21) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=11) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x8e0c,0x10b1,460,0x1e5afa,by decide +kernel⟩
      by_cases cost3 : E ≤ 10
      · left; exact afford (e:=3) (L:=11) (M:=71) (by omega) (by omega) (by omega) ⟨0x13442,0x8e0c,0x1246,365,0x24a322,by decide +kernel⟩
      by_cases cost11 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact best (e:=11) (m:=15) (by omega) (by omega) ⟨0x11972,0x95dd,0x2afb,0x1f9b,0x1457a,0x3a286a,⟨0xf0c3,0x7e8,0x4233,923,0x46ed,278⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=17) (by omega) (by omega) ⟨0x10d2a,0x8ea0,0x2ce9,0x1f6e,0x13528,0x459f0c,⟨0xf800,0x709,0x4c8d,0x3f4,0x4778,290⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=21) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=12) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x8236,0x11f1,386,0x1e5afa,by decide +kernel⟩
      by_cases cost3 : E ≤ 11
      · left; exact afford (e:=3) (L:=12) (M:=70) (by omega) (by omega) (by omega) ⟨0x133d7,0x8236,0xf6d,466,0x24f2b5,by decide +kernel⟩
      by_cases cost12 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact afford (e:=12) (L:=12) (M:=65) (by omega) (by omega) (by omega) ⟨0x11a2b,0x8236,0xcbb,556,0x386201,by decide +kernel⟩
      left; exact afford (e:=16) (L:=12) (M:=63) (by omega) (by omega) (by omega) ⟨0x10f24,0x8236,0xbe7,591,0x40dc94,by decide +kernel⟩
    · by_cases cost0 : E ≤ 1
      · have red := crop (m:=20) (n:=22) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=13) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x7832,0x129d,336,0x1e5afa,by decide +kernel⟩
      by_cases cost2 : E ≤ 4
      · have red := crop (m:=22) (n:=19) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=12) (by omega) (by omega) ⟨0x13552,0x9439,0x1fa5,0x1b9e,0x11ed2,0x249806,⟨0xf267,0x7f9,0x31a9,857,0x4042,250⟩,by decide +kernel⟩
      by_cases cost5 : E ≤ 12
      · left; exact afford (e:=5) (L:=13) (M:=69) (by omega) (by omega) (by omega) ⟨0x12d73,0x7832,0x10a6,351,0x29bf66,by decide +kernel⟩
      by_cases cost13 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact afford (e:=13) (L:=13) (M:=65) (by omega) (by omega) (by omega) ⟨0x115ee,0x7832,0xe07,414,0x3ba247,by decide +kernel⟩
      left; exact afford (e:=16) (L:=13) (M:=63) (by omega) (by omega) (by omega) ⟨0x10d5c,0x7832,0xce8,463,0x423cdf,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have red := crop (m:=20) (n:=23) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x6f9c,0x1319,293,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 2
      · have red := crop (m:=21) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=14) (M:=71) (by omega) (by omega) (by omega) ⟨0x1397f,0x6f9c,0x10bf,383,0x20b901,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=22) (n:=20) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=14) (M:=70) (by omega) (by omega) (by omega) ⟨0x13331,0x6f9c,0x117b,312,0x256fa6,by decide +kernel⟩
      by_cases cost4 : E ≤ 5
      · have red := crop (m:=23) (n:=18) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=14) (M:=69) (by omega) (by omega) (by omega) ⟨0x13010,0x6f9c,0xf64,414,0x27c85b,by decide +kernel⟩
      by_cases cost6 : E ≤ 13
      · left; exact afford (e:=6) (L:=14) (M:=68) (by omega) (by omega) (by omega) ⟨0x129dc,0x6f9c,0xfe7,350,0x2c746a,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=63) (by omega) (by omega) (by omega) ⟨0x111b6,0x6f9c,0xbce,552,0x3ee06a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=15) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x682b,0x136b,253,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have red := crop (m:=21) (n:=22) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=15) (M:=71) (by omega) (by omega) (by omega) ⟨0x13968,0x682b,0x11a5,325,0x20c9c6,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have red := crop (m:=22) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=14) (by omega) (by omega) ⟨0x135b2,0x7d3f,0x1a59,0x184a,0xaa20,0x242d54,⟨0x10961,0x74f,0x3695,833,0x3f24,235⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=15) (M:=70) (by omega) (by omega) (by omega) ⟨0x132ee,0x682b,0x11cd,254,0x25a1a7,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have red := crop (m:=23) (n:=19) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=15) (M:=69) (by omega) (by omega) (by omega) ⟨0x12fb8,0x682b,0x1088,326,0x280ae0,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have red := crop (m:=24) (n:=18) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=5) (m:=16) (by omega) (by omega) ⟨0x12bfe,0x7661,0x1bc4,0x1831,0x88b1,0x2b9d3e,⟨0x1103f,0x661,0x3ede,896,0x40d2,232⟩,by decide +kernel⟩
      by_cases cost6 : E ≤ 6
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=17) (h:=8) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=6) (L:=15) (M:=68) (by omega) (by omega) (by omega) ⟨0x12959,0x682b,0x1022,299,0x2cd7ee,by decide +kernel⟩
      by_cases cost7 : E ≤ 14
      · left; exact afford (e:=7) (L:=15) (M:=67) (by omega) (by omega) (by omega) ⟨0x12630,0x682b,0xf2e,357,0x2f3bcd,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=63) (by omega) (by omega) (by omega) ⟨0x10d86,0x682b,0xce8,270,0x421c27,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=16) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x61a8,0x13aa,207,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have cut : S < 22 := by
          by_contra! bad
          exact sup.trim (n:=22) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=16) (M:=71) (by omega) (by omega) (by omega) ⟨0x13955,0x61a8,0x1250,270,0x20d859,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=21) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=15) (by omega) (by omega) ⟨0x135ae,0x7226,0x17e0,0x16ed,0x66ae,0x23ef34,⟨0x1147a,0x70c,0x3912,838,0x3f41,222⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=16) (M:=70) (by omega) (by omega) (by omega) ⟨0x132b4,0x61a8,0x11ed,200,0x25cd62,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=19) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=16) (M:=69) (by omega) (by omega) (by omega) ⟨0x12f6a,0x61a8,0x10fb,250,0x284529,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=18) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=5) (L:=16) (M:=68) (by omega) (by omega) (by omega) ⟨0x12c25,0x61a8,0xe58,431,0x2abb0b,by decide +kernel⟩
      by_cases cost6 : E ≤ 6
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=17) (h:=8) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=6) (L:=16) (M:=68) (by omega) (by omega) (by omega) ⟨0x128e5,0x61a8,0x1022,230,0x2d2f14,by decide +kernel⟩
      by_cases cost7 : E ≤ 7
      · have cut : S < 26 := by
          by_contra! bad
          exact sup.trim (n:=16) (h:=7) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=7) (L:=16) (M:=67) (by omega) (by omega) (by omega) ⟨0x125aa,0x61a8,0xf5d,281,0x2fa149,by decide +kernel⟩
      by_cases cost8 : E ≤ 15
      · left; exact best (e:=8) (m:=19) (by omega) (by omega) ⟨0x12247,0x6689,0x1a65,0x16c4,0x22c7,0x32bef0,⟨0x12017,0x58e,0x49f4,935,0x4272,220⟩,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=64) (by omega) (by omega) (by omega) ⟨0x1095d,0x61a8,0xd72,296,0x45559b,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x5bea,0x141b,111,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have cut : S < 22 := by
          by_contra! bad
          exact sup.trim (n:=22) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=17) (M:=71) (by omega) (by omega) (by omega) ⟨0x13944,0x5bea,0x12ca,187,0x20e538,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=21) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=16) (by omega) (by omega) ⟨0x135a6,0x6728,0x1574,0x15b8,0x2277,0x23afde,⟨0x11f78,0x6d2,0x3b86,835,0x3f67,211⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=17) (M:=70) (by omega) (by omega) (by omega) ⟨0x13280,0x5bea,0x11ed,115,0x25f404,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=19) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x12f26,0x5bea,0x10fb,132,0x28787b,by decide +kernel⟩
      left; exact afford (e:=5) (L:=17) (M:=68) (by omega) (by omega) (by omega) ⟨0x12bd0,0x5bea,0x1022,144,0x2afb2d,by decide +kernel⟩

lemma checked (hr : 24 ≤ r) (ur : r < 27) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  interval_cases r
  · exact plan24 p q
  · exact plan25 p q
  · exact plan26 p q

end Larch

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

namespace Pecan
open Arcs Sprig
variable {R : W → W → Prop}
variable {c : ℝ} {i j : V}
def leads (D : Arcs V W) (i : V) (e f : W) : Prop := D.fst f=i → D.fst e=i

lemma early (D : Arcs V W) (i : V) : Early (leads D i) := by
  intro P ne
  by_cases h : ∃ e ∈ P,D.fst e=i
  · obtain ⟨e,he,g⟩ := h
    exact ⟨e,he,fun _ _ _ => g⟩
  obtain ⟨e,he⟩ := ne
  exact ⟨e,he,fun f hf w => (h ⟨f,hf,w⟩).elim⟩

def keep (D : Arcs V W) (G : Web V) (i : V) (e f : W) : ℝ :=
  if D.fst e=i then G.hit i (D.snd f) else 0

lemma edge (D : Arcs V W) (G : Web V) (i : V) (e f : W) :
    (D.ordered G (leads D i)).hit (.inr e) (.inr f)+keep D G i e f + keep D G i f e ≤
      G.hit (D.fst e) (D.fst f)+G.hit (D.fst e) (D.snd f)+G.hit (D.snd e) (D.fst f) := by
  unfold keep
  split_ifs with a b b
  · rw [a,b,Web.self,G.flip (D.snd e)]
    linarith only [(D.ordered G (leads D i)).ub (.inr e) (.inr f)]
  · have g := D.pair_count (R:=leads D i) (i:=e) (j:=f) G (fun t => b (t a))
    rw [a] at g ⊢
    linarith only [g]
  · have g := D.pair_count (R:=leads D i) (i:=f) (j:=e) G (fun t => a (t b))
    rw [Web.flip,G.flip (D.fst f),G.flip (D.snd f)] at g
    rw [b] at g ⊢
    rw [G.flip i (D.snd e)]
    linarith only [g]
  rw [add_zero,add_zero]
  have x := G.nn (D.fst e) (D.fst f)
  have y := G.nn (D.fst e) (D.snd f)
  have z := G.nn (D.snd e) (D.fst f)
  by_cases g : (D.ordered G (leads D i)).link (.inr e) (.inr f)
  · rw [Web.on g]
    rcases g with g|g|g
    · linarith only [Web.on g,y,z]
    · linarith only [Web.on g.2,x,z]
    linarith only [Web.on g.2,x,y]
  rw [Web.off g]
  exact add_nonneg (add_nonneg x y) z


lemma save (h : D.Ready G Y) (q : Scatter D F C c) (cl : Full G C)
    (dj : Disjoint F C) (hi : i ∈ F) :
    D.inside G (leads D i) D.wt + (D.total^2+2*D.pay i*load G C D.pay i) ≤
      sq G Y D.pay := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have left : D.pay i=p i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.snd) (i:=i)
      (fun e he h => disjoint_left.mp dj hi (h ▸ q.back _ he)),add_zero]
  have right (j : V) (hj : j ∈ C) : D.pay j=s j := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=j)
      (fun e he h => disjoint_right.mp dj hj (h ▸ q.front _ he)),zero_add]
  have g : load G C D.pay i = ∑ e ∈ D.E,D.wt e*G.hit i (D.snd e) := by
    rw [load,sum_congr rfl fun j hj => by rw [right j hj]]
    exact gather_sum q.back _ _
  have e : (∑ e ∈ D.E,∑ f ∈ D.E,D.wt e*D.wt f*keep D G i e f)=D.pay i*load G C D.pay i := by
    rw [left,g]
    unfold p gather
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : D.fst e=i <;> simp [keep,h,mul_sum,mul_assoc]
  have f : (∑ e ∈ D.E,∑ f ∈ D.E,D.wt e*D.wt f*keep D G i f e)=D.pay i*load G C D.pay i := by
    rw [sum_comm,← e]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (D.wt _)]
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  have a : rect G Y Y s s=D.total^2 := by
    rw [rect_eq h.right h.right,total,pow_two,sum_mul]
    apply sum_congr rfl
    intro e he
    rw [mul_sum]
    exact sum_congr rfl fun f hf => by rw [G.on (cl _ (q.back _ he) _ (q.back _ hf)),mul_one]
  have b : sq G Y D.pay = rect G Y Y p p+rect G Y Y p s+rect G Y Y s p+D.total^2 := by
    change rect G Y Y (p+s) (p+s)=_
    rw [rect_add,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s (p+s),rect_add,a]
    ring
  rw [b]
  suffices D.inside G (leads D i) D.wt+D.pay i*load G C D.pay i+D.pay i*load G C D.pay i ≤
       rect G Y Y p p+rect G Y Y p s+rect G Y Y s p by linarith only [this]
  unfold p s
  nth_rw 1 [← e]
  rw [← f,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (edge D G i a b) (mul_nonneg (h.pos.nn _ ha) (h.pos.nn _ hb))


open Gem Quartz Local617 Sprig.Scatter
variable {N : SimpleGraph V} {pay : Gate} {Z H : ℕ}
def value (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (i : V) :=
    (D.total^2+2*D.pay i*load G C D.pay i)+
      gone G Y ((fun _ => 1)-D.pay)+2*D.margin Y (fun _ => 1) w

lemma boost (P : Pivot N X 25 1 3 a δ pay) (O : Orbit N X C Y F 25 1 3)
    (fund : 3=∑ j ∈ C,excess N X 25 1 j) (q : Scatter D F C 0.25807)
    (hi : i ∈ F) (hj : j ∈ F) (ne : j ≠ i)
    (di : Gem.holes N C i=3) (dj : 22 ≤ Gem.holes N C j)
    (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=1.76334) (lb : 0.77419 ≤ D.pay i) :
    19.13 ≤ value D (fromGraph N) Y C (excess N X 25 1) i := by
  let G := fromGraph N
  let w := excess N X 25 1
  let u := (fun _ : V => (1:ℝ))-D.pay
  let L := load G C D.pay
  let m k := ∑ j ∈ C,u j*(1-G.hit k j)
  have rd := ready P.pd v
  have nu : Nonneg Y u := fun k hk => sub_nonneg.mpr (Sprig.cap P.pd v hk)
  have nw : Nonneg Y w := (excess_nn P.mi).mono O.sub
  have z : 3=∑ j ∈ C,w j := fund
  have gap (k : V) (hk : k ∈ F) (t : ℕ) (pt : 0<t) (d : t ≤ Gem.holes N C k) :
      23-3/(t:ℝ)-1.76334+L k ≤ m k+w k := by
    obtain ⟨j,hj,n,l⟩ := Oak.average G O.sc nw pt d
    rw [← z] at l
    have p := Quartz.pair (Z:=1) P.core (O.sc.trans O.sub) (O.sub (O.sf hk))
      (O.sub (O.sc hj)) (disjoint_left.mp O.sides hk) n (O.cl _ hj)
    have b := O.size
    rify at b
    norm_num at p
    have a := Oak.owed G q O.sides k
    change ((Pool.holes G C k).card:ℝ)+L k=m k+D.total at a
    simp only [w,G] at a l ⊢
    linarith only [b,p,l,a,eq]
  have ui := nu i (O.sf hi)
  have uj := nu j (O.sf hj)
  have one : u i*(23-3/(3:ℝ)-1.76334+L i) ≤ u i*(m i+w i) :=
    mul_le_mul_of_nonneg_left (gap _ hi 3 (by decide) di.ge) ui
  have two' : u j*(23-3/(22:ℝ)-1.76334+L j) ≤ u j*(m j+w j) :=
    mul_le_mul_of_nonneg_left (gap _ hj 22 (by decide) dj) uj
  have pi : 0.98913 ≤ L i := by
    have h := Oak.earn q O.sides G i
    change D.total-0.25807*(Gem.holes N C i:ℝ) ≤ L i at h
    rw [di,eq] at h
    norm_num at h ⊢
    exact h
  have pj : 0 ≤ u j*L j := mul_nonneg uj (sum_nonneg fun k _ => mul_nonneg (rd.pay_nn _) (G.nn ..))
  have cost : (1-0.25807)*3 ≤ ∑ k ∈ C,u k*w k := by
    rw [z,mul_sum]
    exact sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (q.top _ hk) _) (nw k (O.sc hk))
  have f : F={i,j} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    rw [card_pair ne.symm,O.count]
  have total := q.front_sum O.sides
  have x := two (G:=G) O (v:=u) nu
  have a : missing G F C u=∑ k ∈ F,u k*m k := by
    simp only [missing,m,mul_sum,mul_assoc]
  rw [a] at x
  have e : D.margin Y (fun _ => 1) w = (∑ k ∈ F,u k*w k)+∑ k ∈ C,u k*w k := by
    rw [margin,O.add]
    rfl
  have n : i ∉ ({j}:Finset V) := by simp [ne.symm]
  rw [f,sum_insert n,sum_singleton] at x e total
  change 19.13 ≤ D.total^2+2*D.pay i*L i+gone G Y u+2*D.margin Y (fun _ => 1) w
  rw [eq,e]
  dsimp only [u,Pi.sub_apply] at one two' pj cost total x ⊢
  linarith only [x,one,two',pi,pj,cost,total,eq,lb]


open Pool
def Exact (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ D.total=p

lemma realize {a b : ℝ} (pd : 0 < δ) (ud : δ ≤ 1) (pa : 0 < a) (la : a ≤ b)
    (x : Bunch G Y F C δ c b) : Exact G Y F C δ c a := by
  obtain ⟨W,v,D,q,h,u⟩ := x
  let s := a/D.total
  have p := pa.trans_le (la.trans u)
  have l : s ≤ 1 := (div_le_one p).mpr (la.trans u)
  refine ⟨_,v,D.scale s,q.cut (ready pd h) s l,?_,?_⟩
  · rw [exchange]
    exact h.scale_of ud (div_pos pa p) l
  rw [scale_total]
  exact div_mul_cancel₀ _ p.ne'

lemma fuse {I J : Finset V} {a b : ℝ}
    (x : Exact G Y F C δ c a) (y : Exact G Y I J δ c b)
    (sep : Disjoint (F∪C) (I∪J)) (dis : Disjoint F C) (si : F={i}) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D (F∪I) (C∪J) c ∧
      (D.scale δ).Valid G Y (fun _ => δ) δ ∧ D.total=a+b ∧ D.pay i=a := by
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
  refine ⟨_,inferInstance,join D E,⟨?_,?_,?_⟩,?_,?_,?_⟩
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
  · rw [join_total,d₀,e₀]
  have di := d.front_sum dis
  rw [si,sum_singleton] at di
  rw [Arcs.pay,join_load,Pi.add_apply,
    we.outside _ (disjoint_left.mp sep (mem_union_left _ (show i ∈ F by simp [si]))),add_zero]
  exact di.trans d₀


theorem packet [Fintype V] (P : Pivot N X 25 1 3 a δ pay) (O : Orbit N X C Y F 25 1 3)
    (hi : i ∈ F) (di : Gem.holes N C i=3) (s : cnt N F C ≤ 23)
    (fund : 3=∑ j ∈ C,excess N X 25 1 j) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C 0.25807 ∧
      (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ ∧ D.total=1.76334 ∧
      19.13 ≤ value D (fromGraph N) Y C (excess N X 25 1) i := by
  let S := Pool.holes (fromGraph N) C i
  let T := C\S
  let I := F.erase i
  have d₀ : S.card=3 := di
  have cc : C.card=24 := by have := O.size;omega
  have sc : S ⊆ C := filter_subset ..
  have n : I.card=1 := by
    have g := card_erase_add_one hi
    rw [O.count] at g
    exact Nat.succ.inj g
  obtain ⟨j,ij⟩ := card_eq_one.mp n
  have h : j ∈ I := by simp [ij]
  obtain ⟨ne,hj⟩ := mem_erase.mp h
  have dj : 22 ≤ Gem.holes N C j := by
    have g := Maple.orbit_sum O
    rw [Cedar.miss,← add_sum_erase _ _ hi,show F.erase i={j} from ij,sum_singleton,di] at g
    omega
  have u := Oak.portion P O (singleton_subset_iff.mpr hi) sc (by simp) (by simp [cc])
  have v := Oak.portion P O (S:=I) (T:=T) (erase_subset _ _) sdiff_subset (by omega) (by omega)
  have b := Oak.precise u (show (0:ℝ)<3 by norm_num) (c:=0.25807) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]
    norm_num) (by norm_num [unitCost,cc])
  have f : 19 ≤ (Pool.holes (fromGraph N) T j).card := by
    have sc : Pool.holes (fromGraph N) C j ⊆ Pool.holes (fromGraph N) T j ∪ S := by
      intro x hx
      obtain ⟨k,no⟩ := mem_filter.mp hx
      by_cases h : x ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,h⟩,no⟩)
    have w := (card_le_card sc).trans (card_union_le _ _)
    unfold Gem.holes at dj
    omega
  have a := Sprig.fixed v (show (0:ℝ)<19 by norm_num) (c:=0.25807)
    (by
      intro k hk
      rw [ij,mem_singleton] at hk
      rw [hk]
      exact_mod_cast f) (by norm_num [n])
  have sep : Disjoint ({i}∪S) (I∪T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,O.sides.mono (singleton_subset_iff.mpr hi) sdiff_subset⟩,
      O.sides.symm.mono sc (erase_subset _ _),?_⟩
    · exact disjoint_singleton_left.mpr (notMem_erase _ _)
    exact disjoint_sdiff_self_right
  have w := fuse (realize P.pd P.ud (show (0:ℝ)<0.77419 by norm_num) (by norm_num [Sprig.star,cc]) b)
    (realize P.pd P.ud (show (0:ℝ)<0.98915 by norm_num) (by norm_num [Sprig.star,cc,n]) a)
    sep (O.sides.mono (singleton_subset_iff.mpr hi) sc) (i:=i) rfl
  rw [show {i} ∪ I = F by simp [I,hi],show S∪T=C by exact union_sdiff_of_subset sc] at w
  obtain ⟨W,inst,D,q,v,eq,l⟩ := w
  have eq' : D.total=1.76334 := by rw [eq]; norm_num
  exact ⟨W,inst,D,q,v,eq',boost P O fund q hi hj ne di dj v eq' l.ge⟩

lemma drop {score : ℝ} (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + score ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + score + gone G Y (w-D.pay) +
      2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  let t := w-D.pay
  have nt : (∑ i ∈ Y, t i) = (1+z)-2*D.total := by
    simp only [t,Pi.sub_apply,sum_sub_distrib,h.paid,n]
  have m : (1+z-2*D.total)*(1+z)+D.margin Y w (surplus G X w z) = rect G Y X t w := by
    rw [← nt,rect_load,sum_mul,margin,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by simp only [surplus,t,Pi.sub_apply]; ring
  rw [rect_right G sub] at m
  have e : rect G Y Y t w = rect G Y Y t t + rect G Y Y t D.pay := by
    rw [rect_sym,rect_sym G Y Y t D.pay]
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have d : rect G Y (X\Y) w w = rect G Y (X\Y) t w +
      rect G Y (X\Y) D.pay w := by
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have v := sq_add G Y t D.pay
  rw [show t + D.pay = w from sub_add_cancel ..] at v
  have k : gone G Y (w-D.pay) = ((1+z)-2*D.total)^2 - sq G Y t := by rw [← nt]; rfl
  have p := h.cross_le h.pos.nn (nw.mono (sdiff_subset (t:=Y)))
  unfold energy
  rw [ordered_sq,new_total D sub,n,sq_split G sub,Nat.cast_add,Nat.cast_one]
  have c : D.newW w ∘ Sum.inl = w := rfl
  have l : D.newW w ∘ Sum.inr = D.wt := rfl
  rw [c,l]
  change D.cross G (X\Y) D.wt w ≤ rect G Y (X\Y) D.pay w at p
  change rect G Y Y t w = sq G Y t + rect G Y Y t D.pay at e
  linarith only [e,m,d,v,k,p,save]



lemma scale_value (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (i : V) (δ : ℝ) :
    let E := D.scale δ
    δ^2*value D G Y C w i =
      (E.total^2+2*E.pay i*load G C E.pay i)+gone G Y ((fun _ => δ)-E.pay)+
        2*E.margin Y (fun _ => δ) (fun k => δ*w k) := by
  intro E
  have l : load G C E.pay i=δ*load G C D.pay i := by
    simp only [E,load,scale_pay,mul_sum,mul_assoc]
  have x : gone G Y ((fun _ => δ)-E.pay)=δ^2*gone G Y ((fun _ => 1)-D.pay) := by
    simp only [gone_rows,E,Pi.sub_apply,scale_pay,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h : E.margin Y (fun _ => δ) (fun k => δ*w k)=δ^2*D.margin Y (fun _ => 1) w := by
    simp only [margin,E,scale_pay,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [l,x,h,value]
  simp only [E,scale_pay,scale_total]
  ring

end Pecan

namespace Tundra
open Arcs Glacier Wall
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

theorem lead (cert : Certified δ) [Fintype V] [Fintype W] (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    {R : W → W → Prop} (er : Early R) {score : ℝ}
    (s : D.inside G R D.wt + score ≤ sq G (row G X x) D.pay)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      score+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have sub := row_sub G X x
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [Pecan.drop v sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := holds p cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])





open Gem Local617 Quartz
variable {N : SimpleGraph V} {i : V}

theorem rescue (cert : Certified δ) [Fintype V] (p : Span δ) (pa : 0 < a)
    (P : Pivot N X 25 1 3 (a+1) δ (gate 25 1))
    (O : Orbit N X C Y F 25 1 3)
    (h : ∃ j ∈ X,block N X j=Y) (hi : i ∈ F)
    (di : Gem.holes N C i=3) (fund : 3=∑ j ∈ C,excess N X 25 1 j)
    (s : cnt N F C ≤ 23) : False := by
  obtain ⟨x,hx,e⟩ := h
  rw [← fromGraph_row N hx] at e
  subst Y
  obtain ⟨W,inst,D,q,v,eq,w⟩ := Pecan.packet P O hi di s fund
  let M := P.core
  have rate := P.rate
  obtain ⟨sys,size,L,en⟩ := initial M rate
  have n : (Packet617.row (fromGraph N) X x).card=25+1 := by
    rw [← O.whole,card_union_of_disjoint O.sides]
    have := O.size
    have := O.count
    omega
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(↑(1:ℕ):ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  have valid : price 25 1 0x12a2e 0x61a80 0x1d30a8 := by decide +kernel
  have sub := Pecan.save v.toReady (q.cut (Sprig.ready P.pd v) δ P.ud) O.cl O.sides hi
  refine lead cert sys ((Initial.density M.pal (by decide) rate).box X)
    (Sharp.Gap.one _) (Iris.root M P.pd rate) pa p rate en L size hx count rfl valid v ?_
      (Pecan.early _ _) sub ?_
  · rw [scale_total,eq]
    norm_num [Wall.unit]
    ring
  rw [show Wall.unit 0x61a80=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : (D.scale δ).margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) ((↑(1:ℕ):ℝ)*δ)) =
      (D.scale δ).margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X 25 1 i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit 0x1d30a8),show Wall.unit 0x1d30a8=19.13 by norm_num [Wall.unit]]
  exact (mul_le_mul_of_nonneg_left w (sq_nonneg δ)).trans_eq (Pecan.scale_value ..)

theorem impossible (c₄ : Tundra.Four) (c₅ : Tundra.Five) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 24 ≤ r) (ur : r < 35) : False := by
  by_cases w : 27 ≤ r
  · exact Ash.impossible c₄ c₅ M w ur
  have lo := M.lo
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  refine Larch.run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (Tundra.certify c₄ c₅) M (by omega) ⟨ld,ud⟩ rate loz mi f) ?_ (Larch.checked hr (by omega) loz gap)
  intro rf zf
  subst r Z
  intro _ _ _ _
  exact rescue (Tundra.certify c₄ c₅) ⟨ld,ud⟩ (by omega)

theorem twentyFour (c₄ : Tundra.Four) (c₅ : Tundra.Five) (r : ℕ) (hr : 24 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible c₄ c₅ M hr ur



end Tundra

end
end Packet617

end Bounty
