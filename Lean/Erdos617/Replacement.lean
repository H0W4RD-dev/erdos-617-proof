import Erdos617.FixedPoint

/-! Ordered pairs and the independence bound. -/

namespace Bounty

/- IV. Ordered pairs and reduction of the independence bound -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Arcs
def ordered (D : Arcs V W) (G : Web V) (R : W → W → Prop) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ (R j i ∧ G.link (D.fst i) (D.snd j)) ∨
        (R i j ∧ G.link (D.snd i) (D.fst j))
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr ⟨h.1,G.sym h.2⟩)
      · exact .inr (.inl ⟨h.1,G.sym h.2⟩)

def Early (R : W → W → Prop) := ∀ S : Finset W, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, R i j

variable {R : W → W → Prop}

lemma Ready.ordered_cap (early : Early R) (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.ordered G R) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ (R i j → ¬G.link (D.snd i) (D.fst j)) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun r e => t (.inr (.inr ⟨r,e⟩))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he,first⟩ := early _ ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2 (first _ hi)
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1



def inside (D : Arcs V W) (G : Web V) (R : W → W → Prop) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.ordered G R).hit (.inr i) (.inr j)

lemma ordered_sq (R : W → W → Prop) (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.ordered G R) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.inside G R (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.ordered G R).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.ordered G R).flip]
    rfl
  rw [h]
  unfold inside cross
  have b (x y : V) : (D.ordered G R).hit (.inl x) (.inl y) = G.hit x y := rfl
  have j (x : W) (y : V) : (D.ordered G R).hit (.inr x) (.inl y) =
      (D.attach G).hit (.inr x) (.inl y) := rfl
  simp only [b,j,Function.comp_apply]
  ring


lemma ordered_hit_le (D : Arcs V W) (G : Web V) (R : W → W → Prop) (x y : V ⊕ W) :
    (D.ordered G R).hit x y ≤ (D.attach G).hit x y := by
  by_cases h : (D.ordered G R).link x y
  · rw [Web.on h]; apply le_of_eq; symm; apply Web.on
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl h
      · exact .inr (.inl h.2)
      · exact .inr (.inr h.2)
  rw [Web.off h]
  exact Web.nn ..

lemma ordered_le (D : Arcs V W) (G : Web V) (R : W → W → Prop)
    {S : Finset (V ⊕ W)} {v : V ⊕ W → ℝ} (nn : Nonneg S v) :
    sq (D.ordered G R) S v ≤ sq (D.attach G) S v :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (D.ordered_hit_le G R i j) (mul_nonneg (nn _ hi) (nn _ hj))

lemma Valid.ordered_step (h : D.Valid G (row G X x) w δ)
    (s : System G X w l δ (a+1)) (hx : x ∈ X) (early : Early R) :
    System (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  have p := h.step s hx
  exact ⟨p.pos,p.len,h.ordered_cap early hx s.cap,
    fun v nv => (D.ordered_le G R nv).trans (p.pal _ nv)⟩


lemma pair_count (D : Arcs V W) (G : Web V) {i j : W}
    (a : ¬R j i) :
    (D.ordered G R).hit (.inr i) (.inr j) ≤
      G.hit (D.fst i) (D.fst j) + G.hit (D.snd i) (D.fst j) := by
  have l := G.nn (D.fst i) (D.fst j)
  have r := G.nn (D.snd i) (D.fst j)
  by_cases e : (D.ordered G R).link (.inr i) (.inr j)
  · rw [Web.on e]
    rcases e with e|e|e
    · rw [Web.on e]; linarith
    · exact (a e.1).elim
    · rw [Web.on e.2]; linarith
  rw [Web.off e]
  exact add_nonneg l r

lemma inside_pair [LinearOrder W] (D : Arcs V W) (G : Web V) (i j : W) :
    (D.ordered G (· ≤ ·)).hit (.inr i) (.inr j) +
    (D.ordered G (· ≥ ·)).hit (.inr i) (.inr j) ≤
      2*G.hit (D.fst i) (D.fst j) + G.hit (D.fst i) (D.snd j) +
      G.hit (D.snd i) (D.fst j) := by
  rcases lt_trichotomy i j with l|e|l
  · have a := D.pair_count (R:=(· ≤ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≥ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
  · subst j; simp only [Web.self]; linarith only [G.nn (D.fst i) (D.snd i),G.nn (D.snd i) (D.fst i)]
  · have a := D.pair_count (R:=(· ≥ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≤ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith

lemma Ready.average [LinearOrder W] (h : D.Ready G Y) :
    D.inside G (· ≤ ·) D.wt + D.inside G (· ≥ ·) D.wt ≤
    2*(sq G Y D.pay - rect G Y Y (gather D.E D.snd D.wt) D.pay) := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have red : 2*(sq G Y D.pay - rect G Y Y s D.pay) =
      2*rect G Y Y p p + rect G Y Y p s + rect G Y Y s p := by
    change 2*(rect G Y Y (p+s) D.pay - _) = _
    rw [rect_add,show D.pay = p+s from rfl,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s p]
    ring
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  unfold s p at red
  rw [red,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have t := mul_le_mul_of_nonneg_left (D.inside_pair G i j)
    (mul_nonneg (h.pos.nn i hi) (h.pos.nn j hj))
  linarith only [t]

lemma Ready.save_order [Fintype W] (h : D.Ready G Y) :
    ∃ R, Early R ∧ D.inside G R D.wt + rect G Y Y (gather D.E D.snd D.wt) D.pay ≤
      sq G Y D.pay := by
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have pair := h.average
  by_cases e : D.inside G (· ≤ ·) D.wt ≤ D.inside G (· ≥ ·) D.wt
  · exact ⟨(· ≤ ·),fun S n => ⟨S.min' n,min'_mem _ _,fun _ m => min'_le _ _ m⟩,by linarith⟩
  exact ⟨(· ≥ ·),fun S n => ⟨S.max' n,max'_mem _ _,fun _ m => le_max' _ _ m⟩,by linarith⟩


def margin (D : Arcs V W) (Y : Finset V) (w f : V → ℝ) :=
  ∑ i ∈ Y, (w i-D.pay i)*f i

def surplus (G : Web V) (X : Finset V) (w : V → ℝ) (z : ℝ) :=
  fun i => load G X w i - (1+z)

def gone (G : Web V) (Y : Finset V) (v : V → ℝ) := (∑ i ∈ Y, v i)^2 - sq G Y v

def returned (D : Arcs V W) (G : Web V) (Y : Finset V) :=
  rect G Y Y (gather D.E D.snd D.wt) D.pay

lemma Valid.ordered_drop (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + D.returned G Y ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + D.returned G Y + gone G Y (w-D.pay) +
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


structure Pattern (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends D.Valid G Y w δ where
  sub : C ⊆ Y
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  outer : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2

lemma Pattern.of_book (h : Book G Y C J w l g δ θ A₀ D) : D.Pattern G Y C w δ :=
  ⟨h.valid,h.sub,h.cl,h.side,h.heavy,h.test⟩

lemma Valid.margin_nn (h : D.Valid G Y w δ) (nf : Nonneg Y f) : 0 ≤ D.margin Y w f :=
  sum_nonneg fun _ hi => mul_nonneg (h.residual _ hi) (nf _ hi)

lemma Pattern.scale (h : D.Pattern G Y C w δ) (d : δ ≤ 1)
    {s : ℝ} (ps : 0 < s) (us : s ≤ 1) : (D.scale s).Pattern G Y C w δ := by
  refine ⟨h.scale_of d ps us,h.sub,h.cl,h.side,?_,?_⟩
  · intro e he hs
    have a (i : V) : load G Y (D.scale s).pay i = s*load G Y D.pay i := by
      simp only [load,scale_pay,mul_sum,mul_assoc]
    rw [a,a]
    exact mul_le_mul_of_nonneg_left (h.heavy e he hs) ps.le
  · intro v on
    apply le_trans _ (h.outer v on)
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (h.pos.nn _ hi) us) (sq_nonneg _)

lemma Pattern.thin (h : D.Pattern G Y C w δ) (d : δ ≤ 1) {q : ℝ} (p : 0 < q)
    (u : q ≤ D.total) :
    ∃ E : Arcs V W, E.Pattern G Y C w δ ∧ E.total = q ∧
      ∀ f, Nonneg Y f → D.margin Y w f ≤ E.margin Y w f := by
  have dz := p.trans_le u
  have g := (div_le_one dz).mpr u
  refine ⟨D.scale (q/D.total),h.scale d (div_pos p dz) g,?_,?_⟩
  · rw [scale_total,div_mul_cancel₀ _ dz.ne']
  intro f nf
  refine sum_le_sum fun i hi => ?_
  rw [scale_pay]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_of_le_one_left (h.pay_nn _) g) _) (nf _ hi)

def away (D : Arcs V W) (C : Finset V) (e : W) :=
  if D.snd e ∈ C then 0 else D.wt e
def innerMass (D : Arcs V W) (C : Finset V) := ∑ e ∈ D.E, D.away C e
def inLoad (D : Arcs V W) (C : Finset V) := D.both (D.away C)

lemma Ready.away_bounds (h : D.Ready G Y) (C : Finset V) :
    Nonneg D.E (D.away C) ∧ ∀ e ∈ D.E, D.away C e ≤ D.wt e := by
  constructor <;> intro e he <;> unfold away <;> split
  · exact le_rfl
  · exact h.pos.nn e he
  · exact h.pos.nn e he
  · exact le_rfl

lemma Ready.inner_bounds (h : D.Ready G Y) (C : Finset V) :
    0 ≤ D.innerMass C ∧ D.innerMass C ≤ D.total :=
  ⟨(h.away_bounds C).1.sum,sum_le_sum (h.away_bounds C).2⟩

lemma Ready.in_bounds (h : D.Ready G Y) (C : Finset V) (i : V) :
    0 ≤ D.inLoad C i ∧ D.inLoad C i ≤ D.pay i := by
  obtain ⟨a,b⟩ := h.away_bounds C
  have g (f : W → V) : gather D.E f (D.away C) i ≤ gather D.E f D.wt i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact b _ he
    · exact le_rfl
  exact ⟨both_nn a i,add_le_add (g _) (g _)⟩


lemma Pattern.in_off (h : D.Pattern G Y C w δ) (i : V) (hi : i ∈ C) :
    D.inLoad C i = 0 := by
  unfold inLoad both
  rw [Pi.add_apply]
  have a : gather D.E D.fst (D.away C) i = 0 :=
    sum_eq_zero fun j hj => by simp only [ite_eq_right_iff]; exact fun (e : D.fst j = i) => (h.side _ hj (e.symm ▸ hi)).elim
  have b : gather D.E D.snd (D.away C) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · next e => simp [away,e,hi]
    · rfl
  rw [a,b,add_zero]

lemma Pattern.count (h : D.Pattern G Y C w δ) :
    D.total + 3*D.innerMass C ≤ ∑ i ∈ Y\C, w i := by
  let v := fun i => if i ∈ C then (0:ℝ) else 1
  have q := h.outer v (fun i hi => ite_eq_left hi)
  rw [← sum_sdiff h.sub] at q
  have a : ∑ i ∈ C, w i*(v i)^2 = 0 :=
    sum_eq_zero fun i hi => by simp [v,hi]
  have b : ∑ i ∈ Y\C, w i*(v i)^2 = ∑ i ∈ Y\C, w i :=
    sum_congr rfl fun i hi => by simp [v,(mem_sdiff.mp hi).2]
  rw [a,b,add_zero] at q
  apply le_trans _ q
  rw [total,innerMass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold cost away v
  split_ifs with e j
  all_goals first | exact (h.side _ hi ‹_›).elim | norm_num <;> linarith

def unused (D : Arcs V W) (C : Finset V) (w : V → ℝ) (i : V) :=
  min (D.inLoad C i) (w i-D.pay i)

lemma Pattern.unused_nn (h : D.Pattern G Y C w δ) : Nonneg Y (D.unused C w) :=
  fun i hi => le_min (h.in_bounds C i).1 (h.residual i hi)

lemma Pattern.unused_total (h : D.Pattern G Y C w δ) :
    D.innerMass C ≤ ∑ i ∈ Y\C, D.unused C w i := by
  let S := (Y\C).filter (fun i => w i-D.pay i ≤ D.inLoad C i)
  let v := fun i => if i ∈ S then (1:ℝ) else 0
  let u := fun i => 1-v i
  have on (i : V) (hi : i ∈ C) : v i = 0 :=
    ite_eq_right (fun e => (mem_sdiff.mp (mem_filter.mp e).1).2 hi)
  have eq (i : V) (hi : i ∈ Y) : D.unused C w i =
      w i*(v i)^2 - D.pay i*v i + D.inLoad C i*u i := by
    by_cases b : i ∈ C
    · have k := sub_nonneg.mpr (h.le i hi)
      simp [unused,h.in_off i b,min_eq_left k,u,on i b]
    by_cases e : w i-D.pay i ≤ D.inLoad C i
    · have a : i ∈ S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,b⟩,e⟩
      simp [unused,u,v,a,min_eq_right e]
    · have a : i ∉ S := fun m => e (mem_filter.mp m).2
      simp [unused,u,v,a,min_eq_left (le_of_not_ge e)]
  have y : (∑ i ∈ Y\C, D.unused C w i) = ∑ i ∈ Y, D.unused C w i := by
    rw [← sum_sdiff h.sub]
    have a : (∑ i ∈ C, D.unused C w i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp only [unused,h.in_off i hi,min_eq_left (sub_nonneg.mpr (h.le i (h.sub hi)))]
    rw [a,add_zero]
  rw [y,sum_congr rfl eq,sum_add_distrib,sum_sub_distrib,Arcs.pay,inLoad,h.integrate,h.integrate]
  apply le_trans _ (add_le_add (sub_le_sub (h.outer v on) le_rfl) le_rfl)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have j : D.cost u i = 2-D.cost v i := by unfold cost u; ring
  rw [j]
  have g : D.cost v i = 0 ∨ D.cost v i = 1 ∨ D.cost v i = 2 := by
    unfold cost v
    split_ifs <;> norm_num
  obtain ⟨n,m⟩ := h.away_bounds C
  rcases g with a|a|a <;> rw [a] <;> linarith only [n i hi,m i hi]


lemma Pattern.in_clique (h : D.Pattern G Y C w δ) :
    ∑ i ∈ C, D.pay i = D.total-D.innerMass C := by
  let v := fun i => if i ∈ C then (1:ℝ) else 0
  have e : ∑ i ∈ Y, D.pay i*v i = ∑ i ∈ C, D.pay i := by
    rw [← sum_sdiff h.sub]
    have a : ∑ i ∈ Y\C, D.pay i*v i = 0 :=
      sum_eq_zero fun i hi => by simp [v,(mem_sdiff.mp hi).2]
    rw [a,zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,pay,h.integrate,total,innerMass,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [cost,v,ite_eq_right (h.side i hi),away]
  split <;> ring

lemma Pattern.collect (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  have j (i : V) (hi : i ∈ C) : D.total-D.innerMass C ≤ load G Y D.pay i := by
    rw [← h.in_clique]
    calc
      _ = ∑ z ∈ C, D.pay z * G.hit i z :=
        sum_congr rfl fun z hz => by rw [Web.on (h.cl _ hi _ hz),mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.sub
        fun z _ _ => mul_nonneg (h.pay_nn _) (G.nn _ _)
  rw [returned,rect_load,rect_load,gather_sum h.right,inLoad,h.integrate,
    pow_two,show (D.total-D.innerMass C)*(D.total-D.innerMass C) =
      (∑ e ∈ D.E, (D.wt e-D.away C e)*(D.total-D.innerMass C)) by
        rw [← sum_mul,sum_sub_distrib]; rfl,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp only [away,ite_eq_left e,mul_zero,sub_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (j _ e) (h.pos.nn i hi)
  simp only [away,ite_eq_right e,sub_self,zero_mul,zero_add,cost]
  linarith only [mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)]

lemma gone_rows (G : Web V) (Y : Finset V) (v : V → ℝ) :
    gone G Y v = ∑ i ∈ Y, ∑ j ∈ Y, v i*v j*(1-G.hit i j) := by
  simp only [gone, pow_two, sq, rect,mul_sub,mul_one,sum_sub_distrib,← mul_sum,← sum_mul]

lemma gone_mono (G : Web V) (nv : Nonneg Y v) (h : ∀ i ∈ Y, v i ≤ w i) :
    gone G Y v ≤ gone G Y w := by
  rw [gone_rows,gone_rows]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (mul_le_mul (h _ hi) (h _ hj) (nv _ hj)
      ((nv _ hi).trans (h _ hi))) (sub_nonneg.mpr (G.ub _ _))

lemma Pattern.recovery (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*D.innerMass C^2 ≤
      D.returned G Y + 1/2*gone G Y (w-D.pay) := by
  have a : D.innerMass C ≤ ∑ i ∈ Y, D.unused C w i :=
    h.unused_total.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i hi _ => h.unused_nn _ hi))
  have b := pow_le_pow_left₀ (h.inner_bounds C).1 a 2
  have e := gone_mono G h.unused_nn (w := w-D.pay) (fun i _ => min_le_right ..)
  have f : sq G Y (D.unused C w) ≤ rect G Y Y (D.inLoad C) D.pay := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (mul_le_mul (min_le_left ..) ((min_le_left ..).trans (h.in_bounds C j).2)
        (h.unused_nn _ hj) (h.in_bounds C i).1) (G.nn _ _)
  unfold gone at *
  linarith only [b,e,f,h.collect]

lemma Pattern.recovery' (h : D.Pattern G Y C w δ) :
    1/3*D.total^2 ≤ D.returned G Y + gone G Y (w-D.pay) := by
  have e : 0 ≤ gone G Y (w-D.pay) :=
    sub_nonneg.mpr (sq_upper G h.residual)
  linarith only [e,h.recovery,sq_nonneg (2*D.total-3*D.innerMass C)]

end Arcs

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

namespace Initial
open Local617
variable {K : SimpleGraph V}
/-- The integer palette estimate on a set of points of the original colour. -/
def Density (G : Web V) (w : V → ℝ) (δ : ℝ) :=
  ∀ P, sq G P w ≤ (∑ i ∈ P, w i)^2 - 2*(1-δ)*((∑ i ∈ P, w i)-1)

lemma density (p : Palette K r) (hr : 1 ≤ r) (rate : (r:ℝ)*δ=1) :
    Density (fromGraph K) (fun _ => δ) δ := by
  intro P
  rw [fromGraph_sq,sum_const,nsmul_eq_mul]
  have e : (mass K P:ℝ) + mass Kᶜ P + P.card = (P.card:ℝ)^2 := by
    exact_mod_cast mass_compl K P
  have g : (2:ℝ)*((r:ℝ)-1)*P.card ≤ (mass Kᶜ P:ℝ)+2*((r:ℝ)-1)*r := by
    have a := p.small_mass P
    exact_mod_cast a
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg δ),congrArg (δ^2 * ·) e,
    congrArg (fun u => u*((P.card:ℝ)*δ)) rate,congrArg (fun u => u*δ) rate,
    congrArg (· ^2) rate]

end Initial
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

/-- A second palette inequality from the integer lower bound for the missing edges. -/
def Box (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → (∀ i ∈ X, v i ≤ w i) →
    sq G X v ≤ (∑ i ∈ X, l i*v i)^2 - 2*(1-δ)*((∑ i ∈ X, l i*v i)-1)

namespace Initial

def excess (G : Web V) (X : Finset V) (v : V → ℝ) (δ : ℝ) :=
  sq G X v - (∑ i ∈ X, v i)^2 + 2*(1-δ)*((∑ i ∈ X,v i)-1)

lemma excess_one (G : Web V) (h : x ∈ X) (v u : V → ℝ) (δ : ℝ)
    (eq : ∀ i ∈ X.erase x, u i = v i) :
    excess G X u δ = excess G (X.erase x) v δ +
      u x * (2*load G (X.erase x) v x - 2*(∑ i ∈ X.erase x, v i) + 2*(1-δ)) := by
  have j := sq_split G (singleton_subset_iff.mpr h) u
  have ll : load G (X.erase x) u x = load G (X.erase x) v x :=
    sum_congr rfl fun i hi => by rw [eq _ hi]
  rw [sdiff_singleton_eq_erase,rect_load,sum_singleton,ll,
    show sq G (X.erase x) u = sq G (X.erase x) v from Arcs.rect_eq_of_agree G eq eq,show sq G {x} u = u x ^ 2 by simp [sq,rect,pow_two,Web.self]] at j
  unfold excess
  rw [j,← add_sum_erase _ _ h,sum_congr rfl eq]
  ring

lemma partial_density (h : Density G w δ) (T : Finset V) (X : Finset V)
    (nv : Nonneg X v) (ub : ∀ i ∈ X, v i ≤ w i) (eq : ∀ i ∈ X, i ∉ T → v i = w i) :
    excess G X v δ ≤ 0 := by
  induction T using Finset.induction_on generalizing X v with
  | empty =>
    have a (i) (hi : i ∈ X) := eq i hi (notMem_empty _)
    unfold excess sq
    rw [Arcs.rect_eq_of_agree G a a,sum_congr rfl a]
    have b := h X
    unfold sq at b
    linarith only [b]
  | @insert x T hx ih =>
    by_cases g : x ∈ X
    · have j := ih (X.erase x) (nv.mono (erase_subset _ _))
        (fun i hi => ub _ (mem_erase.mp hi).2)
        (fun i hi ht => eq _ (mem_erase.mp hi).2 (by simp [(mem_erase.mp hi).1,ht]))
      let u := Function.update v x (w x)
      have e (i) (hi : i ∈ X.erase x) : u i = v i :=
        Function.update_of_ne (mem_erase.mp hi).1 _ _
      have a : u x = w x := Function.update_self ..
      have b := ih X (v := u) (by
          intro i hi
          by_cases m : i = x
          · subst i; rw [a]; exact (nv _ g).trans (ub _ g)
          · rw [e _ (mem_erase.mpr ⟨m,hi⟩)]; exact nv _ hi)
        (by
          intro i hi
          by_cases m : i = x
          · subst i; exact a.le
          · rw [e _ (mem_erase.mpr ⟨m,hi⟩)]; exact ub _ hi)
        (by
          intro i hi nt
          by_cases m : i = x
          · subst i; exact a
          · rw [e _ (mem_erase.mpr ⟨m,hi⟩)]; exact eq _ hi (by simp [m,nt]))
      rw [excess_one G g v u δ e,a] at b
      rw [excess_one G g v v δ (fun _ _ => rfl)]
      generalize (2*load G (X.erase x) v x - 2*(∑ i ∈ X.erase x, v i) + 2*(1-δ)) = k at b ⊢
      rcases le_total k 0 with t|t
      · exact add_nonpos j (mul_nonpos_of_nonneg_of_nonpos (nv _ g) t)
      · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ub x g) t)) b
    · refine ih X nv ub ?_
      intro i hi nt
      exact eq _ hi (fun d => nt ((mem_insert.mp d).resolve_left fun t => g (t ▸ hi)))

lemma Density.box (h : Density G w δ) (X : Finset V) : Box G X w (fun _ => 1) δ := by
  intro v nv ub
  have j := partial_density h X X nv ub (fun _ m u => (u m).elim)
  simp only [one_mul]
  unfold excess at j
  linarith only [j]

end Initial

lemma Box.mono (h : Box G X w l δ) (s : ∀ i ∈ X, v i ≤ w i) : Box G X v l δ :=
  fun f nf uf => h f nf (fun i hi => (uf i hi).trans (s _ hi))

namespace Arcs

lemma both_mono (D : Arcs V W) {u v : W → ℝ} (uv : ∀ i ∈ D.E, u i ≤ v i) (i : V) :
    D.both u i ≤ D.both v i := by
  have a (f : W → V) : gather D.E f u i ≤ gather D.E f v i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact uv _ he
    · exact le_rfl
  exact add_le_add (a _) (a _)

lemma Valid.box (h : D.Valid G Y w δ) (pal : Box G X w l δ) (s : Y ⊆ X)
    (R : W → W → Prop) :
    Box (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf uf
  apply le_trans (ordered_le D G R nf)
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := ite_eq_right (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := ite_eq_left hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq) (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ _ a]; apply le_trans _ (h.le i a); exact both_mono D (fun e he => uf _ (inr_mem_disjSum.mpr he)) _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact uf _ (inl_mem_disjSum.mpr eq))
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  rw [ll] at b
  rw [attach_sq]
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  have e : 0 ≤ sq G Y (gather D.E D.snd u) :=
    rect_nn G (fun i _ => gather_nn _ nu i) (fun i _ => gather_nn _ nu i)
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,c,p,e]

end Arcs

end
end Packet617

/- The half-size bound and missing edges in the minimal subgraph -/

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

/- Three missing pairs in an original r-set. -/
namespace Forced

variable {J N L S R : Finset V}

structure Hub (G : SimpleGraph V) (X A : Finset V) (r a : ℕ) : Prop
    extends Core G r X a where
  hr' : 17 ≤ r
  sub : A ⊆ X
  size : A.card = r
  missing : mass Gᶜ A < 6
  half : 2*a < r

def roots (G : SimpleGraph V) (X A : Finset V) :=
  (X\A).filter fun x => 2 ≤ deg G A x

lemma Hub.each (M : Hub G X A r a) (out : x ∉ A) : deg G A x ≤ 3 := by
  have v := M.pal.small_mass (insert x A)
  rw [mass_insert _ out,card_insert_of_notMem out,M.size] at v
  have q := deg_compl G out
  rw [M.size] at q
  have hr := M.hr
  linarith only [M.missing,v,q,show r-1+1=r by omega]

lemma Hub.contact (M : Hub G X A r a) (u : x ∉ A) (v : y ∉ A) (ne : x ≠ y) :
    deg G A x + deg G A y ≤ 5 := by
  have d : Disjoint A ({x,y}:Finset V) := by simp [disjoint_insert_right,u,v]
  have t := M.pal.contacts d (d := 0) (by rw [M.size,add_zero])
  simp only [cnt,sum_pair ne,card_insert_of_notMem (show x ∉ ({y}:Finset V) by simp [ne]),
    card_singleton,mul_zero] at t
  have := M.missing
  omega

lemma Hub.ratio (M : Hub G X A r a) : r = 2*a+1 := by
  have u := M.half
  by_contra ne
  have i := M.toCore.three_missing (by omega) A M.sub M.size
  have := M.missing
  omega

lemma Hub.tally (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (ind : G.IsIndepSet (I:Set V)) :
    cnt G I A = r ∧ I ⊆ roots G X A := by
  have cntI := M.cap.le_of_cover (sub.trans sdiff_subset) ind sz
    (B := A) (fun _ hv => mem_sdiff.mpr ⟨M.sub hv,fun h => (mem_sdiff.mp (sub h)).2 hv⟩)
  rw [symm_cnt,M.size] at cntI
  have rr := M.ratio
  by_cases lo : ∀ v ∈ I, deg G A v ≤ 2
  · have := cnt_ub G I A 2 lo
    omega
  push Not at lo
  obtain ⟨x,hx,g⟩ := lo
  have out := (mem_sdiff.mp (sub hx)).2
  have low (y) (hy : y ∈ I.erase x) : deg G A y ≤ 2 := by
    obtain ⟨ne,u⟩ := mem_erase.mp hy
    have := M.contact (mem_sdiff.mp (sub u)).2 out ne
    omega
  have lim := cnt_ub G (I.erase x) A 2 low
  have e := cnt_erase G A hx
  have f := M.each out
  have q := card_erase_add_one hx
  refine ⟨by omega,fun y hy => mem_filter.mpr ⟨sub hy,?_⟩⟩
  by_cases d : y = x
  · subst y; omega
  have h := mem_erase.mpr ⟨d,hy⟩
  have l := cnt_ub G ((I.erase x).erase y) A 2 (fun z hz => low z (mem_erase.mp hz).2)
  have c := card_erase_add_one h
  have m := cnt_erase G A h
  omega


def Split (G : SimpleGraph V) (X P : Finset V) :=
  ∀ ⦃i⦄, i ∈ X → ∀ ⦃j⦄, j ∈ X → G.Adj i j → (i ∈ P ↔ j ∉ P)

lemma Hub.split (M : Hub G X A r a) : ∃ P : Finset V, Split G (roots G X A) P := by
  obtain ⟨I,hI,sz,d⟩ := M.toCore.avoid M.sub M.size.le
  have cost := (M.tally hI sz d.ind).1
  obtain ⟨v,hv,g⟩ : ∃ i ∈ I, 2 < deg G A i := by
    by_contra! no
    have := cnt_ub G I A 2 no
    have := M.half
    omega
  obtain ⟨x,hx,y,hy,ne,nl⟩ := has_gap M.cl M.sub (by have := M.size; have := M.hr; omega)
  obtain ⟨color,c,no,gg⟩ := M.pal.realized
  let k := color ⟨s(x,y),fun d => ne (Sym2.mk_isDiag_iff.mp d)⟩
  have other : k ≠ c := fun e => nl (gg.symm ▸ (show (targetGraph color c).Adj x y from ⟨ne,e⟩))
  let F := targetGraph color k
  have edge : F.Adj x y := ⟨ne,rfl⟩
  have hr := M.hr'
  have n := M.size
  have miss := M.missing
  have v' := (mem_sdiff.mp (hI hv)).2
  have m : mass Gᶜ (insert v A) < 2*(r-1)*1+2 := by
    rw [mass_insert _ v']
    have l := deg_compl G v'
    omega
  rw [gg] at m
  have p : mass F (insert v A) = 2*1 :=
    tight_other no M.pal.hr other (by rw [card_insert_of_notMem v',n]) m
  have f : 0 < mass F A := by
    have a : 0 < deg F A x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,edge⟩⟩
    exact lt_of_lt_of_le a (single_le_sum (f:=deg F A) (fun i _ => Nat.zero_le _) hx)
  rw [mass_insert _ v'] at p
  have t : mass F A = 2 := by omega
  let P := (roots G X A).filter fun i => deg F A i = 0
  refine ⟨P,?_⟩
  intro i hi j hj e
  obtain ⟨h,u⟩ := mem_filter.mp hi
  obtain ⟨h',u'⟩ := mem_filter.mp hj
  have a := (mem_sdiff.mp h).2
  have b := (mem_sdiff.mp h').2
  have ij := e.ne
  have out : i ∉ insert j A := by simp [a,ij]
  have t' : mass Gᶜ (insert i (insert j A)) < 2*(r-1)*2+2 := by
    rw [mass_insert _ out,mass_insert _ b,deg_step _ b,ite_eq_right (show ¬Gᶜ.Adj i j from fun l => l.2 e)]
    have := deg_compl G a
    have := deg_compl G b
    omega
  rw [gg] at t'
  have eq : mass F (insert i (insert j A)) = 2*2 :=
    tight_other no M.pal.hr other (by rw [card_insert_of_notMem out,card_insert_of_notMem b,n]) t'
  have inj : ¬F.Adj i j := by
    intro l
    rw [gg] at e
    exact other (l.2.symm.trans e.2)
  rw [mass_insert _ out,mass_insert _ b,deg_step _ b,ite_eq_right inj,t] at eq
  simp only [P,mem_filter,hi,hj,true_and]
  omega

lemma Split.flip (p : Split G X S) : Split G X (X\S) := by
  intro i hi j hj e
  simp [hi,hj,p hi hj e]

def join (S I J : Finset V) := ((I∩J) ∪ ((I∪J)\S))

lemma Split.stable (p : Split G X S) (si : I ⊆ X) (sj : J ⊆ X)
    (ii : G.IsIndepSet (I:Set V)) (jj : G.IsIndepSet (J:Set V)) :
    G.IsIndepSet (join S I J : Set V) := by
  intro x hx y hy ne e
  have v : join S I J ⊆ X := union_subset ((inter_subset_left).trans si)
    (sdiff_subset.trans (union_subset si sj))
  have b := p (v hx) (v hy) e
  have m : ¬ (x ∈ I ∧ y ∈ I) := fun t => ii t.1 t.2 ne e
  have n : ¬ (x ∈ J ∧ y ∈ J) := fun t => jj t.1 t.2 ne e
  change x ∈ join S I J at hx
  change y ∈ join S I J at hy
  simp only [join,mem_union,mem_inter,mem_sdiff] at hx hy
  tauto

lemma Split.minimum (p : Split G X S) (cap : IndepCap G X a)
    (e : ∃ I ⊆ X, I.card = a ∧ G.IsIndepSet (I:Set V)) :
    ∃ I ⊆ X, I.card = a ∧ G.IsIndepSet (I:Set V) ∧
      ∀ J ⊆ X, J.card = a → G.IsIndepSet (J:Set V) → I∩S ⊆ J := by
  let T := X.powerset.filter fun (B : Finset V) => B.card = a ∧ G.IsIndepSet (B:Set V)
  have ne : T.Nonempty := by
    obtain ⟨B,hB,y⟩ := e
    exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB,y⟩⟩
  obtain ⟨I,h,lo⟩ := T.exists_min_image (fun (B : Finset V) => (B∩S).card) ne
  obtain ⟨si,n,ii⟩ := mem_filter.mp h
  have mi := mem_powerset.mp si
  refine ⟨I,mi,n,ii,?_⟩
  intro J sj m jj
  let K := join S I J
  let L := join (X\S) I J
  have v := p.stable mi sj ii jj
  have w := p.flip.stable mi sj ii jj
  have sk : K ⊆ X := union_subset (inter_subset_left.trans mi) (sdiff_subset.trans (union_subset mi sj))
  have sl : L ⊆ X := union_subset (inter_subset_left.trans mi) (sdiff_subset.trans (union_subset mi sj))
  have eq : K ∪ L = I ∪ J := by
    ext x
    have i : x ∈ I → x ∈ X := @mi x
    have j : x ∈ J → x ∈ X := @sj x
    simp only [K,L,join,mem_union,mem_inter,mem_sdiff]
    tauto
  have eq' : K ∩ L = I ∩ J := by
    ext x
    have i : x ∈ I → x ∈ X := @mi x
    have j : x ∈ J → x ∈ X := @sj x
    simp only [K,L,join,mem_union,mem_inter,mem_sdiff]
    tauto
  have b := card_union_add_card_inter K L
  rw [eq,eq',card_union_add_card_inter,n,m] at b
  have sz : K.card = a := by have := cap _ sk v; have := cap _ sl w; omega
  have h := lo K (mem_filter.mpr ⟨mem_powerset.mpr sk,sz,v⟩)
  have t : K∩S = I∩S := eq_of_subset_of_card_le (by
    intro x hx; simp only [K,join,mem_union,mem_inter,mem_sdiff] at *; tauto) h
  rw [← t]
  intro x hx
  simp only [K,join,mem_union,mem_inter,mem_sdiff] at hx
  tauto

lemma Hub.force (M : Hub G X A r a) :
    ∃ I ⊆ X\A, I.card = a ∧ Base G X I ∧
      ∃ J ⊆ X\A, J.card = a ∧ Base G X J ∧
        ∀ L ⊆ X\A, L.card = a → G.IsIndepSet (L:Set V) → I∩J ⊆ L := by
  obtain ⟨P,p⟩ := M.split
  have sr : roots G X A ⊆ X\A := filter_subset ..
  have ss := sr.trans sdiff_subset
  have cap := M.cap.mono ss
  have ne : ∃ I ⊆ roots G X A, I.card = a ∧ G.IsIndepSet (I:Set V) := by
    obtain ⟨I,si,n,d⟩ := M.toCore.avoid M.sub M.size.le
    exact ⟨I,(M.tally si n d.ind).2,n,d.ind⟩
  obtain ⟨I,si,n,ii,u⟩ := p.minimum cap ne
  obtain ⟨J,sj,m,jj,v⟩ := p.flip.minimum cap ne
  refine ⟨I,si.trans sr,n,⟨si.trans ss,ii,n.symm ▸ M.cap⟩,J,sj.trans sr,m,
    ⟨sj.trans ss,jj,m.symm ▸ M.cap⟩,?_⟩
  intro L sl card ind x hx
  obtain ⟨h,k⟩ := mem_inter.mp hx
  have g := (M.tally sl card ind).2
  by_cases a : x ∈ P
  · exact u _ g card ind (mem_inter.mpr ⟨h,a⟩)
  · exact v _ g card ind (mem_inter.mpr ⟨k,mem_sdiff.mpr ⟨si h,a⟩⟩)

lemma Hub.unique (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (b : Base G X I) (hx : x ∈ A) : deg G I x = 1 := by
  have f (v) (hv : v ∈ A) : 1 ≤ deg G I v :=
    b.cap.dominates b.sub b.ind rfl (mem_sdiff.mpr ⟨M.sub hv,
      fun m => (mem_sdiff.mp (sub m)).2 hv⟩)
  have h := (M.tally sub sz b.ind).1
  rw [symm_cnt] at h
  by_contra! ne
  have j := cnt_strict (B:=I) 1 f ⟨x,hx,by have := f _ hx; omega⟩
  have := M.size
  omega

lemma Hub.priv (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (b : Base G X I) (hi : i ∈ I) (hx : x ∈ A) (g : G.Adj i x) :
    x ∈ row G X I i := by
  have out : x ∉ I := fun t => (mem_sdiff.mp (sub t)).2 hx
  have h : I.filter (G.Adj x) = {i} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,g.symm⟩))
      (by rw [card_singleton]; exact (M.unique sub sz b hx).le)
  refine mem_filter.mpr ⟨M.sub hx,?_⟩
  rw [← h]
  ext j
  simp only [Davis617.support,mem_filter]
  constructor
  · rintro ⟨p,e|e⟩
    · subst j; contradiction
    · exact ⟨p,e.symm⟩
  · rintro ⟨p,e⟩; exact ⟨p,.inr e.symm⟩

lemma Split.two (p : Split G X S) (sub : I ⊆ X) (cl : G.IsClique (I:Set V)) :
    I.card ≤ 2 := by
  have h (P : Finset V) (c : Split G X P) : (I∩P).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨m,k⟩ := mem_inter.mp hx
    obtain ⟨u,v⟩ := mem_inter.mp hy
    by_contra n
    exact (c (sub m) (sub u) (cl m u n)).mp k v
  have e : I∩(X\S) = I\S := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,sub q.1,q.2⟩⟩
  have q := h _ p.flip
  rw [e] at q
  have := h _ p
  have := card_sdiff_add_card_inter I S
  omega

lemma Hub.short (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a)
    (b : Base G X I) (hi : i ∈ I) :
    (row G X I i).card ≤ 2+deg G A i := by
  obtain ⟨P,p⟩ := M.split
  have cl := b.row_cl hi
  have n : row G X I i \ A ⊆ roots G X A := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    have xx : x ∈ X := row_sub _ _ _ _ u
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,v⟩,?_⟩
    have l := (mem_filter.mp ((M.tally sub sz b.ind).2 hi)).2
    apply le_trans l
    apply card_le_card
    intro y hy
    obtain ⟨w,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨w,cl u (M.priv sub sz b hi w e) (fun h => v (h.symm ▸ w))⟩
  have u := p.two n (fun x hx y hy ne => cl (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne)
  have s : row G X I i ∩ A ⊆ A.filter (G.Adj i) := by
    intro x hx
    obtain ⟨v,g⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨g,cl (b.row_mem hi) v (fun e => (mem_sdiff.mp (sub hi)).2 (e.symm ▸ g))⟩
  rw [← card_sdiff_add_card_inter (row G X I i) A]
  exact Nat.add_le_add u (card_le_card s)

lemma Hub.bill (M : Hub G X A r a) (sub : I ⊆ X\A) (sz : I.card = a) (b : Base G X I) :
    2*X.card ≤ cnt G I X + 3*a+r := by
  have l := sum_le_sum (fun i hi => M.short sub sz b (i:=i) hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at l
  have cost := (M.tally sub sz b.ind).1
  have e := row_total b
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at e
  unfold cnt at *
  omega

lemma Hub.earned (M : Hub G X A r a) : r^2+r ≤ cnt G A X + 5 := by
  obtain ⟨x,hx,y,hy,ne,nl⟩ := has_gap M.cl M.sub (by have := M.size; have := M.hr; omega)
  have hr := M.hr'
  have h := M.lo
  have p := M.toCore.strict (b:=a-2) (by omega)
  have pc := M.cap
  rw [show a = (a-2)+2 by omega] at pc
  have q := (pc.pair_bound p).outside M.sub hx hy ne nl
  have f := card_sdiff_add_card_eq_card M.sub
  have ar : (a-2)*r + 2*r = a*r := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  obtain ⟨I,hI,sz,d⟩ := M.toCore.avoid M.sub M.size.le
  have eg (z) (hz : z ∈ A) : 1 ≤ deg G (X\A) z := (M.unique hI sz d hz).ge.trans
    (deg_mono G hI z)
  have t := cnt_sum G ((A.erase y).erase x) (X\A) 1
    (fun z h => eg z (mem_erase.mp (mem_erase.mp h).2).2)
  have m := mem_erase.mpr ⟨ne,hx⟩
  have b := cnt_erase G (X\A) m
  have c := cnt_erase G (X\A) hy
  have l : 2*r ≤ cnt G A (X\A)+1 := by
    have := M.n
    have := M.size
    have := card_erase_add_one m
    have := card_erase_add_one hy
    omega
  have k := mass_compl G A
  rw [M.size] at k
  have miss : mass Gᶜ A ≤ 4 := by
    have := M.missing
    rw [mass_eq] at this ⊢
    omega
  have z := cnt_right G M.sub A
  change cnt G A (X\A) + mass G A = cnt G A X at z
  omega

lemma Hub.costly (M : Hub G X A r a)
    (si : I ⊆ X\A) (e : I.card = a) (bi : Base G X I)
    (sj : J ⊆ X\A) (f : J.card = a) (bj : Base G X J) :
    ∃ x ∈ I∩J, 2*r ≤ deg G X x + 10 := by
  have v := M.bill si e bi
  have w := M.bill sj f bj
  have u := M.earned
  have di : Disjoint (I ∪ J) A := disjoint_left.mpr (by
    intro i h k
    rcases mem_union.mp h with p|p
    · exact (mem_sdiff.mp (si p)).2 k
    · exact (mem_sdiff.mp (sj p)).2 k)
  have sz := card_union_of_disjoint di
  have sub : (I∪J)∪A ⊆ X := union_subset (union_subset bi.sub bj.sub) M.sub
  have d : cnt G ((I∪J)∪A) X = cnt G (I∪J) X + cnt G A X := sum_union di
  have g : cnt G (I∪J) X + cnt G (I∩J) X = cnt G I X + cnt G J X :=
    sum_union_inter ..
  have z := cnt_sum G (X \ ((I ∪ J) ∪ A)) X r (fun _ h => M.toCore.mindeg (mem_sdiff.mp h).1)
  have c := cnt_sdiff (G:=G) sub X
  change _ + _ = mass G X at c
  have t := card_sdiff_add_card_eq_card sub
  have uc := card_union_add_card_inter I J
  by_contra! ll
  have lo := cnt_ub G (I∩J) X (2*r-11) (fun i hi => by have := ll _ hi; omega)
  have step : 2*r-11+11 = 2*r := by have := M.hr'; omega
  have b := card_le_card (inter_subset_left (s₂:=J) (s₁:=I))
  have h := M.lo
  linarith only [v,w,u,d,g,z,c,M.n,M.pay,h,lo,b,M.ratio,
    Nat.mul_le_mul_right (r-11) (b.trans e.le),
    congrArg (fun n => (I∩J).card*n) (show r-11+11=r by have := M.hr'; omega),
    congrArg (fun n => a*n) (show r-11+11=r by have := M.hr'; omega),
    congrArg (fun n => r*n) M.ratio,congrArg (fun n => (I∩J).card*n) step,
    congrArg (· * r) t,congrArg (· * r) sz,congrArg (· * r) uc,congrArg (· * r) e,
    congrArg (· * r) f,congrArg (· * r) M.size,e]

theorem Hub.impossible (M : Hub G X A r a)
    (strong : ∀ Y ⊆ X, IndepCap G Y (a-1) → Half.Bound G Y r (a-1)) : False := by
  obtain ⟨I,si,e,bi,J,sj,f,bj,ue⟩ := M.force
  obtain ⟨x,hx,ll⟩ := M.costly si e bi sj f bj
  have out := (mem_sdiff.mp (si (mem_inter.mp hx).1)).2
  have sub : insert x A ⊆ X := insert_subset_iff.mpr ⟨bi.sub (mem_inter.mp hx).1,M.sub⟩
  have cp : IndepCap G (X \ insert x A) (a-1) := by
    intro L sl il
    have sz := M.cap L (sl.trans sdiff_subset) il
    have q : L ⊆ X\A := sl.trans (sdiff_subset_sdiff (by rfl) (subset_insert ..))
    by_contra! gt
    have hn := sl (ue L q (by omega) il hx)
    exact (mem_sdiff.mp hn).2 (mem_insert_self ..)
  have c := strong _ sdiff_subset cp
  unfold Half.Bound at c
  have z := card_sdiff_add_card_eq_card sub
  rw [card_insert_of_notMem out,M.size,M.n] at z
  have h := part_cnt G sub
  rw [cnt_insert G out,mass_insert G out] at h
  have lo := M.lo
  have comp := mass_compl G A
  rw [M.size] at comp
  have m : mass G A+4+r ≤ r^2 := by
    have edge : mass Gᶜ A ≥ 4 := by
      have s := (M.tally si e bi.ind).1
      have v : ∃ j ∈ I, 2 < deg G A j := by
        by_contra! q
        have := cnt_ub G I A 2 q
        have := M.half
        omega
      obtain ⟨u,w,g⟩ := v
      have o := (mem_sdiff.mp (si w)).2
      have p := M.pal.small_mass (insert u A)
      rw [mass_insert _ o,card_insert_of_notMem o,M.size] at p
      have b := deg_compl G o
      rw [M.size] at b
      linarith only [b,p,g,show r-1+1=r by have := M.hr'; omega]
    omega
  have sz := M.n
  have k : a-1+1=a := by omega
  linarith only [c,z,h,ll,M.earned,M.each out,M.pay,sz,M.hr',M.ratio,k,m,
    congrArg (r * ·) z,congrArg (r * ·) sz,congrArg (r * ·) k,
    congrArg (r^2 * ·) k,congrArg (r * ·) M.ratio]

end Forced

theorem Core.three_wide (M : Core G r X a) (hr : 56 ≤ r) : Few G X r 3 := by
  intro A sub sz
  by_contra! h
  have c : Forced.Hub G X A r a := ⟨M,by omega,sub,sz,h,M.half hr⟩
  exact c.impossible (fun _ m => Half.bound hr M.pal (M.cl.mono m))


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Half

variable {u h e R : ℕ} {H L : Finset V}

lemma Divide.compactH (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) :
    5*H.card+2 ≤ 2*r := by
  have high : H.card*R ≤ ∑ x ∈ H, 2 * deg G (X \ A) x := by
    rw [← smul_eq_mul,← sum_const]; exact sum_le_sum D.mark
  have q := hr
  have rr := D.hr
  have w := D.rangeH
  have k := D.size
  have v := D.rad
  have lo := D.pos
  have cheap : H.card*R + H.card + u*(4+u) < H.card^2 + 2*r*u := by
    have := D.costH
    omega
  by_contra! bad
  have m : 2*r*(3*r+5*u) + (5*H.card+2)*(5*H.card+8) ≤
      (5*H.card+2)*(3*r+5*u) + 2*r*(5*H.card+8) := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le bad.le
    linarith only [congrArg (· * (5*H.card+8)) hp,congrArg (· * (3*r+5*u)) hp,
      Nat.mul_le_mul_left p (show 5*H.card+8≤3*r+5*u by omega)]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le q
  have t : 2*(3*r+5*u) + 16*r + 50*r*u ≤
      2*r*(3*r+5*u) + 16 + 25*u*(4+u) := by
    rw [hz]
    nlinarith
  linarith only [cheap,m,congrArg (fun x => H.card*x) k,congrArg (fun x => H.card*x) v,t]



lemma Divide.compactCover (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) (sz : u+s=H.card)
    (notEx : s=1 → ¬Exceptional G H L) :
    Covers G H L (3*s/2) := by
  have n : L.card + s = r-1 := by
    have := D.sizeL
    have := D.size
    omega
  intro T sT U sU sub
  have dis := D.disj.mono_right sT
  have l : cnt Gᶜ T L ≤ T.card*U.card := by
    apply cnt_ub
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨m,v⟩ := @Finset.mem_filter V (Gᶜ.Adj x) (fun _ => Classical.propDecidable _) L y |>.mp hy
    exact sub x hx y m v.2
  by_contra! bad
  have t : T.card < s+2 := by
    by_contra! big
    have c := small_bill D.pal D.complete dis n
    have W : 5*T.card+2 ≤ 2*r :=
      le_trans (by gcongr) (D.compactH hr)
    have f := cover_arith (s:=s) (n:=U.card) W (by omega) big (by linarith only [l,c])
    omega
  by_cases a : s=1
  · exact notEx a ⟨T,sT,by omega,by rw [show U.card = 0 by omega,mul_zero] at l; omega⟩
  have u0 : U = ∅ := card_eq_zero.mp (by omega)
  have lt : T.card = 1 := by omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp lt
  have xH := sT (mem_singleton_self x)
  have nx := disjoint_right.mp D.disj xH
  have cl : G.IsClique (↑(insert x L) : Set V) := by
    have h (y : V) (hy : y ∈ L) : G.Adj x y := by
      by_contra! b
      simpa [u0] using sub x (mem_singleton_self _) y hy b
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|p <;> rcases mem_insert.mp hj with rfl|q
    · exact (ne rfl).elim
    · exact h _ q
    · exact (h _ p).symm
    · exact D.complete p q ne
  have e := D.cl _ (insert_subset_iff.mpr ⟨D.sub (D.high xH),D.lowpart.trans D.sub⟩) cl
  rw [card_insert_of_notMem nx] at e
  omega



lemma Divide.compactStop (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) :
    H.card = u ∧ Covers G H L 0 ∧ mass G H < u ∧
      ∀ x ∈ H, deg G (X\A) x ≤ R := by
  obtain ⟨s,sz⟩ := Nat.exists_eq_add_of_le D.order
  have cov := D.compactCover hr sz.symm (by rintro rfl; exact D.clean sz.symm)
  have h := D.compactH hr
  have q := hr
  have rr := D.hr
  have k : R+3=r+u := by have := D.rad; have := D.size; omega
  let b := 2*R-2*H.card
  have t : 2*H.card ≤ R := by omega
  have v : b + 2*H.card = 2*R := by unfold b; omega
  have a := D.bill cov b (by omega) (fun x hx y hy e => by have := D.point hx hy e; omega)
  have s0 := charge_arith (b:=b) D.pos q sz.symm k t v (by omega)
  subst s
  rw [add_zero] at sz
  have c : Covers G H L 0 := cov
  simp only [mul_zero,Nat.zero_div,sz] at a v
  have e : (∑ x ∈ H, (2*deg G (X \ A) x-b)) + mass G H < u := by
    linarith only [a,congrArg (u * ·) v,congrArg (u * ·) k]
  refine ⟨sz,c,by omega,fun x hx => ?_⟩
  have g := single_le_sum (f:=fun x => 2*deg G (X \ A) x-b)
    (fun _ _ => Nat.zero_le _) hx
  omega


lemma Divide.compactFail (D : Divide G X r a A u R H L) (hr : 6*u+2 ≤ r) : False := by
  obtain ⟨sz,cov,m,high⟩ := D.compactStop hr
  have k : R+3=r+u := by have := D.rad; have := D.size; omega
  have p := hr
  have rr := D.hr
  let b := 2*R+2-2*u
  have eq : b+2*u = 2*R+2 := by unfold b; omega
  have gain (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ L) (xy : ¬ G.Adj x y) :
      b ≤ 2 * deg G (X \ A) x + 2 * changeOf G X A y := by
    have ne : x ≠ y := fun h => disjoint_right.mp D.disj hx (h.symm ▸ hy)
    have joint := D.exterior (D.high hx) (D.lowpart hy) ne xy
    have l := D.change (D.lowpart hy)
    have s := D.loss hy
    have v := deg_bound Gᶜ H y
    have w := D.rad
    by_cases less : deg Gᶜ H y < u
    · omega
    have adj : ∀ z ∈ H, Gᶜ.Adj y z := by
      have t : @Finset.filter V (Gᶜ.Adj y) (fun _ => Classical.propDecidable _) H = H :=
        eq_of_subset_of_card_le (@Finset.filter_subset V (Gᶜ.Adj y) (fun _ => Classical.propDecidable _) H)
          (sz.le.trans (le_of_not_gt less))
      exact (@Finset.filter_eq_self V (Gᶜ.Adj y) (fun _ => Classical.propDecidable _) H).mp t
    by_cases sm : u = 1
    · have := joint.2 (.inl sm); omega
    have e := mass_erase G hx
    have q := deg_self_compl G hx
    have z : 0 < deg Gᶜ H x := by omega
    unfold deg at z
    obtain ⟨z,hz⟩ := card_pos.mp z
    obtain ⟨hz,ez⟩ := @Finset.mem_filter V (Gᶜ.Adj x) (fun _ => Classical.propDecidable _) H z |>.mp hz
    have zy := adj z hz
    have t := joint.2 (.inr ⟨z,D.high hz,ez.1.symm,zy.1.symm,ez.2,zy.2,by
      have := high _ hz; omega⟩)
    omega
  have g := D.bill cov b (by omega) gain
  rw [sz,mul_zero] at g
  linarith only [g,congrArg (u * ·) eq,congrArg (u * ·) k,
    Nat.zero_le (mass G H), Nat.zero_le (∑ x ∈ H, (2*deg G (X \ A) x-b)),D.pos]



lemma Site.narrow (D : Site G X r a A u) (n : X.card ≤ a*r) : u ≤ 2 := by
  by_contra! hu
  have c := D.bad
  unfold Bound at c
  have k : (r+1)*X.card ≤ mass G X := by
    rw [mul_comm]
    exact cnt_sum G X X (r+1) (fun x hx => by have := D.low x hx; have := D.size; omega)
  have h := Nat.mul_le_mul_left (3*r-8) n
  have e : 3*r-8+8=3*r := by have := D.hr; omega
  linarith only [c,k,h,congrArg (· * X.card) e,congrArg (· * (a*r)) e,Nat.zero_le a]

lemma restricted (D : Core G r X a) (hr : 17 ≤ r)
    (lt : b < a) (sub : B ⊆ X) (cap : IndepCap G B b) : Bound G B r b := by
  induction b using Nat.strong_induction_on generalizing B with
  | h b ih =>
    by_contra bad
    have k : Sink G B r b :=
      ⟨hr,D.pal,D.cl.mono sub,cap,bad,fun c h _ s => ih c h (h.trans lt) (s.trans sub)⟩
    obtain ⟨A,m⟩ := k.pivot
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show r ≤ A.card+1 by have := m.wide; omega)
    have site : Site G B r b A u := ⟨m,e⟩
    have limit := site.narrow (D.strict lt _ sub cap)
    obtain ⟨R,H,L,d⟩ := site.divide
    exact d.compactFail (by omega)

lemma high_bound (D : Core G r X a) (hr : 17 ≤ r)
    (hi : r ≤ 2*a) : Bound G X r a := by
  by_contra bad
  have k : Sink G X r a :=
    ⟨hr,D.pal,D.cl,D.cap,bad,fun _ lt _ => restricted D hr lt⟩
  obtain ⟨A,m⟩ := k.pivot
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show r ≤ A.card+1 by have := m.wide; omega)
  have site : Site G X r a A u := ⟨m,e⟩
  have limit : u ≤ 2 := by
    by_contra! hu
    have c := cnt_sum G X X (r+1) (fun x hx => by have := m.low x hx; omega)
    change _ ≤ mass G X at c
    linarith only [D.pay,c,D.n,Nat.mul_le_mul_left r hi]
  obtain ⟨R,H,L,d⟩ := site.divide
  exact d.compactFail (by omega)
end Half

theorem Core.half17 (D : Core G r X a) (hr : 17 ≤ r) : 2*a < r := by
  by_contra! bad
  have p := Half.high_bound D hr bad
  unfold Half.Bound at p
  have w := D.pay
  rw [D.n] at p w
  have g := Nat.mul_le_mul_left (2*r-5) bad
  have e : 2*r-5+5=2*r := by omega
  linarith only [g,p,w,congrArg (r * ·) e,congrArg (a * ·) e,hr]


end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

theorem Core.three17 (M : Core G r X a) (hr : 17 ≤ r) : Few G X r 3 := by
  intro A sub sz
  by_contra! h
  have c : Forced.Hub G X A r a := ⟨M,hr,sub,sz,h,M.half17 hr⟩
  have := M.lo
  exact c.impossible (fun _ => Half.restricted M hr (by omega))

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

/-- Vertices with no contacts into A have a much smaller independence cap. -/
lemma small_free (G : SimpleGraph V) (cap : IndepCap G (A∪B) r) (dj : Disjoint A B)
    (n : A.card + d = r) (t : ℕ) :
    4*t*B.card ≤ 4*t*cnt G B A + 2*mass G B + (mass G A+2*d)*t*(t+1) := by
  let S := B.filter fun x => deg G A x = 0
  have s : S ⊆ B := filter_subset ..
  have l : IndepCap G S (mass G A/2 + d) := by
    intro I si ind
    have e : cnt G I A = 0 := sum_eq_zero fun i hi => (mem_filter.mp (si hi)).2
    have di := dj.mono_right (si.trans s)
    have p := floor_mass (cap.mono (union_subset_union (show A ⊆ A from by rfl) (si.trans s))) 1
    rw [card_union_of_disjoint di,mass_union _ di,e,indep_mass ind] at p
    omega
  have e := floor_mass l t
  have h := mass_mono G s
  have k := cnt_sum G (B\S) A 1 (by
    intro i hi
    obtain ⟨hi,no⟩ := mem_sdiff.mp hi
    exact Nat.one_le_iff_ne_zero.mpr (fun m => no (mem_filter.mpr ⟨hi,m⟩)))
  have p := cnt_sdiff (G:=G) s A
  have c := card_sdiff_add_card_eq_card s
  have b := Nat.mul_le_mul_right (t*(t+1)) (Nat.div_mul_le_self (mass G A) 2)
  linarith only [e,h,b,Nat.mul_le_mul_left t (show B.card ≤ S.card+cnt G B A by omega)]

lemma others_mass (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) (X : Finset V) :
    ∑ k ∈ univ.erase j, mass (targetGraph color k) X = mass (targetGraph color j)ᶜ X := by
  simp only [mass_eq,← mul_sum,sum_other_colors]
  congr 2
  ext e
  simp

lemma others_cnt (color : {e : Sym2 V // ¬e.IsDiag} → Fin r) (j : Fin r) (dj : Disjoint A B) :
    ∑ k ∈ univ.erase j, cnt (targetGraph color k) B A = cnt (targetGraph color j)ᶜ B A := by
  have h := others_mass color j (A∪B)
  simp only [mass_union _ dj,sum_add_distrib,← mul_sum,others_mass] at h
  omega

lemma Palette.mixed (C : Palette G r) (dj : Disjoint A B)
    (n : A.card + d = r) (t : ℕ) :
    4*t*(cnt G B A + d*B.card) ≤ 4*t*B.card + 2*mass Gᶜ B +
      (mass Gᶜ A+2*d*(r-1))*t*(t+1) := by
  obtain ⟨color,j,no,rfl⟩ := C.realized
  have h := sum_le_sum (s := univ.erase j) fun k _ =>
    small_free _ ((palette_of_no color k C.hr no).cap _) dj n t
  rw [sum_const,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← sum_mul,
    sum_add_distrib,sum_const,others_cnt color j dj,others_mass,others_mass,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  simp only [smul_eq_mul] at h
  have e : r-1+1=r := by have := C.hr; omega
  linarith only [h,congrArg (t * ·) (cnt_compl (targetGraph color j) dj),
    congrArg (fun i => t*B.card*i) e,congrArg (fun i => t*B.card*i) n]

namespace Core

variable {Z : ℕ}

lemma obstruction (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r) (t : ℕ) :
    4*t*r + 2*a ≤ 4*t*a + 2*a^2 + mass Gᶜ A*t*(t+1) := by
  obtain ⟨I,si,s,b⟩ := M.avoid sub n.le
  have d : Disjoint A I := disjoint_right.mpr fun _ h => (mem_sdiff.mp (si h)).2
  have p := M.pal.mixed d (d:=0) (by omega) t
  simp only [s,mul_zero,zero_mul,add_zero] at p
  have q := M.cap.le_of_cover b.sub b.ind s
    (B := A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at q
  have e := mass_upper Gᶜ I
  rw [s] at e
  linarith only [p,e,Nat.mul_le_mul_left (4*t) q]

lemma square_gap (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (g : 0 < Z) (z : Z < a) (y : a*(Z+1) ≤ r) : Z^2 < mass Gᶜ A := by
  let t := a/Z + 1
  have u : 2 ≤ t := by
    have : 1 ≤ a/Z := (Nat.le_div_iff_mul_le g).mpr (by simpa using z.le)
    exact Nat.succ_le_succ this
  have q : a ≤ t*Z := by
    have e := Nat.mod_add_div a Z
    have := Nat.mod_lt a g
    unfold t
    rw [add_mul,one_mul,mul_comm (a/Z)]
    omega
  have b : t*Z ≤ a+Z := by
    unfold t
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have j : (t*Z-a)^2 ≤ Z^2 := Nat.pow_le_pow_left (show t*Z-a≤Z by omega) _
  have s := Nat.sub_add_cancel q
  have m : t*(t+1)+2 ≤ 2*t^2 := by nlinarith
  by_contra! h
  linarith only [M.obstruction sub n t,Nat.mul_le_mul_left (4*t) y,j,
    congrArg (fun v => v^2) s,congrArg (· * a) s,
    Nat.mul_le_mul_right (Z^2) m,Nat.mul_le_mul_right (t*(t+1)) h,M.lo]

lemma boundZ (M : Core G r X a) (z : 0 < Z)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i + 1) :
    Z*a < r ∧ Z+3 ≤ a := by
  have q := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo _ hi; omega)
  change _ ≤ mass G X at q
  have eq : r+Z-1+1=r+Z := by omega
  have ar := M.n
  rw [ar] at q
  have p := M.pay
  rw [ar] at p
  have ra : Z*a < r := by
    by_contra! n
    have j := Nat.mul_le_mul_left r n
    by_cases w : Z=1
    · have := M.hi; subst Z; omega
    linarith only [q,p,j,congrArg (fun m => (a*r+1)*m) eq,show 1<Z by omega]
  have t := M.pal.other_budget (by have := M.lo; omega) M.cap ar
  rw [ar] at t
  have hr := M.hr
  have h : r-1+1=r := by omega
  have e : a-1+1=a := by have := M.lo; omega
  have k : (a*r+1)*Z + (r-1)*(3*a-1) ≤ (a*r+1)*a := by
    have l : 3*a-1+1=3*a := by have := M.lo; omega
    linarith only [q,t,congrArg (fun m => (a*r+1)*m) eq,congrArg (· * (r*a*(a-1))) h,
      congrArg (fun m => r^2*a*m) e,congrArg (fun m => r*a*m) e,congrArg (fun m => (r-1)*m) l,
      congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]
  refine ⟨ra,?_⟩
  by_contra! v
  have u := M.lo
  linarith only [k,Nat.mul_le_mul_left (a*r+1) (show a ≤ Z+2 by omega),
    Nat.mul_le_mul_left (r-1) (show 3*a-1+1=3*a by omega).le,
    congrArg (fun m => (r-1)*m) (show 3*a-1+1=3*a by omega),
    congrArg (· * (3*a)) h,h,Nat.mul_le_mul_left r u,Nat.mul_le_mul_right a hr,u,hr]


lemma fewZ (M : Core G r X a) (hr : 17 ≤ r) (z : 0 < Z) (k : Z*a < r) (u : Z+3 ≤ a) :
    Few G X r Z := by
  intro A s n
  by_cases e : Z ≤ 3
  · have := M.three17 hr A s n; omega
  have h := M.square_gap s n (Z:=Z-1) (by omega) (by omega) (by
    rw [Nat.sub_add_cancel (by omega),mul_comm]; exact k.le)
  have l : Z-1+1=Z := by omega
  nlinarith

theorem first (M : Core G r X a) (hr : 17 ≤ r) :
    ∃ x ∈ X, ∃ Z, 1 ≤ Z ∧ (block G X x).card = r+Z ∧
      (∀ i ∈ X, r+Z ≤ deg G X i + 1) ∧ Z*(Z+3) < r ∧
      Z*a < r ∧ Z+3 ≤ a ∧ Few G X r 3 ∧ Few G X r Z := by
  have ne : X.Nonempty := card_pos.mp (by rw [M.n]; omega)
  obtain ⟨i,hi,low⟩ := X.exists_min_image (deg G X) ne
  obtain ⟨Z,sz⟩ := Nat.exists_eq_add_of_le (show r ≤ deg G X i + 1 by have := M.mindeg hi; omega)
  have z : 1 ≤ Z := by have := M.mindeg hi; omega
  have lo (j : V) (hj : j ∈ X) : r+Z ≤ deg G X j+1 := by have := low j hj; omega
  obtain ⟨k,u⟩ := M.boundZ z lo
  exact ⟨i,hi,Z,z,by rw [block_card,sz],lo,lt_of_le_of_lt (Nat.mul_le_mul_left Z u) k,
    k,u,M.three17 hr,M.fewZ hr z k u⟩
end Core

end
end Local617

/- Integer estimates for the first reduction. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Launch

variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} 
  {r a Z d K : ℕ} {δ P u k f m c α β b F : ℝ} {g e : V → ℝ}
  {G : Web V} {D : Arcs V W} {N : SimpleGraph V}

/-- Individual cost bounds for an outside point when all input lengths are one. -/
structure Lens (δ P u b : ℝ) : Prop where
  nonneg : 0 ≤ u
  one : u ≤ 1
  cap : b ≤ 0.75001
  raw : ∀ s : ℝ, 0 < s → (1-u+s)*(b-δ*P/s) ≤ s
  light : ∃ y : ℝ, u ≤ y ∧ y ≤ u+4.01*δ*P ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → (1-y+s*y)*(b-δ*P/s) ≤ s*y

structure Sheet (L : Finset V) (e v : V → ℝ) (Z d : ℕ) (δ P : ℝ) : Prop where
  zd : 1 ≤ d
  zp : 1 ≤ Z
  size : L.card = Z+d
  pd : 0 < δ
  ud : δ ≤ 0.001
  step : (Z:ℝ)*((Z:ℝ)+3)*δ ≤ 1
  np : 0 ≤ P
  localCost : ∀ i ∈ L, Lens δ P (v i) (e i)
  cum : ∀ S ⊆ L, (∑ i ∈ S, v i) ≤ d+δ*(S.card:ℝ)*(S.card+1)/2
  few : ∀ S ⊆ L, S.card=d →
    (∑ i ∈ S, v i) + δ*(max (Z:ℝ) 3) ≤ d+δ*(d:ℝ)*(d-1)/2
  high : (d:ℝ)-0.7+P ≤ ∑ i ∈ L, e i

namespace Lens

lemma indexed (h : Lens δ P u b) {z : ℝ} (d : 0 < δ) (a : 0 < α) (e : 0 ≤ z)
    (l : δ*z ≤ 1-u) :
    b ≤ α*P+1/(1+α*z) := by
  have pos := div_pos d a
  have k := h.raw _ pos
  rw [show δ * P / (δ / α) = α * P by field_simp] at k
  have g : 0 < 1-u+δ/α := add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.one) pos
  have q : 0 < 1+α*z := by positivity
  apply sub_le_iff_le_add'.mp
  apply le_trans ((le_div_iff₀' g).mpr k)
  rw [div_le_div_iff₀ g q]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left l a.le]

lemma center (h : Lens δ P u b) (_pd : 0 < δ) (_pp : 0 ≤ P) (pk : 0 < k)
    (a : 0 < α) (t : k ≤ α) (pf : 0 < f) (u' : u+4.01*δ*P+f ≤ 1) :
    b ≤ α*δ*P/k + k/(α*f)*(u+4.01*δ*P) := by
  obtain ⟨y,l,e,p⟩ := h.light
  have y' := h.nonneg.trans l
  have g := p _ (div_pos pk a) ((div_le_one a).mpr t)
  rw [show δ * P / (k / α) = α * δ * P / k by field_simp] at g
  have s : f ≤ 1-y + k/α*y := by linarith only [u',e,mul_nonneg (div_pos pk a).le y']
  have ps := pf.trans_le s
  apply sub_le_iff_le_add'.mp
  apply le_trans ((le_div_iff₀' ps).mpr g)
  calc
    _ ≤ k/α*y/f := div_le_div_of_nonneg_left (by positivity) pf s
    _ = k/(α*f)*y := by ring
    _ ≤ _ := by gcongr


lemma linear (h : Lens δ P u b) {w T : ℝ}
    (pd : 0 < δ) (pp : 0 ≤ P) (pk : 0 < k) (wk : k ≤ w)
    (small : δ*P ≤ 0.032) (a : 0 < α) (wa : w ≤ α) (pa : α ≤ 1)
    (pc : 0 < c) (wc : w ≤ c*(α*0.62))
    (pay : 4.01*w^2 ≤ (1-α)*α*0.62) (uT : u ≤ T ∨ 0.75001 ≤ c*T)
    (start : w ≤ c*0.25*(α*(1-0.25)+w)) (end' : w ≤ c*T*(α*(1-T)+w)) :
    b ≤ c*u+δ*P/k := by
  have pay0 := mul_nonneg pd.le pp
  rcases le_or_gt u 0.25 with low|high
  · have g := h.center pd pp pk a (wk.trans wa)
      (show (0:ℝ)<0.62 by norm_num) (by linarith only [small,low])
    have m : k/(α*0.62) ≤ c := (div_le_iff₀ (by positivity)).mpr (wk.trans wc)
    have q : k/(α*0.62)*4.01 ≤ (1-α)/k := by
      field_simp
      linarith only [pay,pow_le_pow_left₀ pk.le wk 2]
    linarith only [g,mul_le_mul_of_nonneg_right m h.nonneg,
      mul_le_mul_of_nonneg_right q pay0,show α*δ*P/k+(1-α)/k*(δ*P)=δ*P/k by ring]
  by_cases done : 0.75001 ≤ c*u
  · exact h.cap.trans (done.trans (le_add_of_nonneg_right (div_nonneg pay0 pk.le)))
  have endu : u ≤ T := by
    by_contra! ne
    exact done ((uT.resolve_left (not_le.mpr ne)).trans (mul_le_mul_of_nonneg_left ne.le pc.le))
  have si : w ≤ c*u*(α*(1-u)+w) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (high.trans_le endu))
    linarith only [mul_le_mul_of_nonneg_left start (sub_nonneg.mpr endu),
      mul_le_mul_of_nonneg_left end' (sub_nonneg.mpr high.le),
      mul_nonneg (mul_nonneg pc.le a.le) (mul_nonneg (sub_nonneg.mpr high.le)
        (mul_nonneg (sub_nonneg.mpr endu) (sub_nonneg.mpr (high.trans_le endu).le)))]
  have km : k ≤ c*u*(α*(1-u)+k) := by
    linarith only [si,mul_nonneg (sub_nonneg.mpr wk)
      (show 0 ≤ 1-c*u by linarith only [not_le.mp done])]
  have p := h.raw (k/α) (by positivity)
  rw [show δ * P / (k / α) = α * δ * P / k by field_simp] at p
  have n := sub_nonneg.mpr h.one
  have pos : 0 < 1-u+k/α := by positivity
  have le : k/α ≤ (1-u+k/α)*(c*u) := by field_simp; linarith only [km]
  have t := le_of_mul_le_mul_left (p.trans le) pos
  have v : α*δ*P/k ≤ δ*P/k := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left pay0 pa) pk.le
  linarith only [t,v]
end Lens

variable {v : V → ℝ}

namespace Sheet

lemma load (h : Sheet L e v Z d δ P) :
    0.24999*(L.card:ℝ)+P ≤ Z+0.7 := by
  have hi := sum_le_sum (s:=L) fun i hi => (h.localCost i hi).cap
  rw [sum_const,nsmul_eq_mul] at hi
  have j : (L.card:ℝ)=Z+(d:ℝ) := by exact_mod_cast h.size
  linarith only [h.high,j,hi]

lemma zMin (h : Sheet L e v Z d δ P) : (0:ℝ) < Z := by exact_mod_cast h.zp

lemma zMax (h : Sheet L e v Z d δ P) : (Z:ℝ)*δ ≤ 0.031 := by
  by_cases t : (Z:ℝ) ≤ 31
  · linarith only [mul_le_mul t h.ud h.pd.le (by norm_num)]
  have u := (not_le.mp t).le
  have p := mul_pos h.zMin h.pd
  linarith only [h.step,mul_le_mul_of_nonneg_right u p.le,p]

lemma kp (h : Sheet L e v Z d δ P) : 0 < (L.card:ℝ)*δ := by
  rw [h.size,Nat.cast_add]
  have t := h.zMin
  exact mul_pos (by positivity) h.pd

lemma caps (h : Sheet L e v Z d δ P) :
    δ*P ≤ 0.032 ∧ (L.card:ℝ)*δ ≤ 0.13 := by
  have j := mul_le_mul_of_nonneg_left h.load h.pd.le
  constructor <;> linarith only [j,h.kp,h.zMax,h.ud,mul_nonneg h.pd.le h.np]

lemma grid (h : Sheet L e v Z d δ P) :
    δ*(L.card:ℝ)*(L.card+1) ≤
      1+(d:ℝ)*((L.card:ℝ)*δ+(Z:ℝ)*δ+δ)-2*(Z:ℝ)*δ := by
  rw [h.size,Nat.cast_add]
  linarith only [h.step]

lemma pay (h : Sheet L e v Z d δ P)
    (hc : 0 < c)
    (all : ∀ i ∈ L, e i ≤ c*v i+δ*P/((L.card:ℝ)*δ)) :
    d-0.7 ≤ c*((d:ℝ)+δ*(L.card:ℝ)*(L.card+1)/2) := by
  have m := h.kp
  have g : (0:ℝ)<L.card := pos_of_mul_pos_left m h.pd.le
  have p := sum_le_sum all
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    show (L.card:ℝ)*(δ*P/(L.card*δ)) = P by have := h.pd; field_simp] at p
  linarith only [p,h.high,mul_le_mul_of_nonneg_left (h.cum _ (by rfl)) hc.le]

lemma narrow (h : Sheet L e v Z d δ P) : d ≤ 5 := by
  by_contra! wide
  have w : (6:ℝ) ≤ d := by exact_mod_cast wide
  obtain ⟨a,b⟩ := h.caps
  have pd := h.pd
  have z := h.zMax
  have x := mul_pos h.zMin pd
  by_cases sm : (L.card:ℝ)*δ ≤ 0.044
  · have m := h.pay (show (0:ℝ)<0.77 by norm_num) (fun i hi =>
      (h.localCost i hi).linear (T:=0.975) pd h.np h.kp sm a
        (show (0:ℝ)<0.8 by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num))
    linarith only [m,w,h.grid,x,mul_le_mul_of_nonneg_left
      (by linarith only [sm,z,h.ud] :
        (L.card:ℝ)*δ+(Z:ℝ)*δ+δ ≤ 0.076) (show (0:ℝ) ≤ d by positivity)]
  have m := h.pay (show (0:ℝ)<0.8 by norm_num) (fun i hi =>
    (h.localCost i hi).linear (T:=0.938) pd h.np h.kp b a
      (show (0:ℝ)<0.8 by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num))
  have u : (12:ℝ) ≤ d := by
    rw [h.size,Nat.cast_add] at sm
    by_contra! lt
    linarith only [not_le.mp sm,z,mul_le_mul lt.le h.ud pd.le (by norm_num)]
  linarith only [m,u,h.grid,x,mul_le_mul_of_nonneg_left
    (by linarith only [b,z,h.ud] :
      (L.card:ℝ)*δ+(Z:ℝ)*δ+δ ≤ 0.162) (show (0:ℝ) ≤ d by positivity)]


def bar (d : ℕ) : ℝ := if d = 1 then 0.8 else 0.84
def slope (d : ℕ) : ℝ := if d = 1 then 0.188 else 0.236

lemma light_line (h : Sheet L e v Z d δ P) (hi : i ∈ L)
    (lu : v i ≤ bar d) :
    e i ≤ slope d*v i+δ*P/((L.card:ℝ)*δ) := by
  unfold slope bar at *
  by_cases one : d = 1
  · rw [ite_eq_left one] at lu ⊢
    have b : (L.card:ℝ)*δ ≤ 0.032 := by
      rw [h.size,Nat.cast_add,one,Nat.cast_one]
      linarith only [h.ud,h.zMax]
    exact (h.localCost i hi).linear h.pd h.np h.kp b h.caps.1
      (show (0:ℝ)<0.97 by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (.inl lu) (by norm_num) (by norm_num)
  rw [ite_eq_right one] at lu ⊢
  have b : (L.card:ℝ)*δ ≤ 0.036 := by
    rw [h.size,Nat.cast_add]
    have s : (d:ℝ) ≤ 5 := by exact_mod_cast h.narrow
    linarith only [h.zMax,mul_le_mul s h.ud h.pd.le (by norm_num)]
  exact (h.localCost i hi).linear h.pd h.np h.kp b h.caps.1
    (show (0:ℝ)<0.97 by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.inl lu) (by norm_num) (by norm_num)

lemma count (h : Sheet L e v Z d δ P)
    (s : S ⊆ L) (hi : ∀ i ∈ S, bar d ≤ v i) :
    S.card ≤ d := by
  by_contra! bad
  obtain ⟨T,a,eq⟩ := S.exists_subset_card_eq bad
  have t := (sum_le_sum fun i m => hi i (a m)).trans (h.cum _ (a.trans s))
  rw [sum_const,nsmul_eq_mul,eq,Nat.cast_succ] at t
  have pd := h.pd
  have u := h.narrow
  have z := h.zd
  interval_cases d <;> norm_num [bar] at t <;> linarith only [t,h.ud]

lemma major (h : Sheet L e v Z d δ P)
    (s : S ⊆ L) (hi : ∀ i ∈ S, bar d ≤ v i) (lo : ∀ i ∈ L\S, v i ≤ bar d) :
    (d:ℝ)-0.7 ≤ S.card*0.75001 +
      slope d*(d+δ*(L.card:ℝ)*(L.card+1)/2 - S.card*bar d) := by
  have up := sum_le_sum (fun i hi => h.light_line (mem_sdiff.mp hi).1 (lo i hi))
  have low := sum_le_sum hi
  have m := sum_le_sum (fun i hi => (h.localCost i (s hi)).cap)
  rw [sum_const,nsmul_eq_mul] at low m
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at up
  have p := h.kp
  have j : (0:ℝ)<L.card := pos_of_mul_pos_left p h.pd.le
  have y : ((L\S).card:ℝ)*(δ*P/(L.card*δ)) ≤ P := by
    have v : ((L\S).card:ℝ) ≤ L.card := by exact_mod_cast (card_le_card sdiff_subset)
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right v (mul_nonneg h.pd.le h.np)]
  have f : 0 ≤ slope d := by unfold slope; split <;> norm_num
  have r : ∑ i ∈ L\S, v i ≤ d+δ*(L.card:ℝ)*(L.card+1)/2-S.card*bar d := by
    linarith only [h.cum _ (by rfl),low,sum_sdiff s (f:=v)]
  linarith only [h.high,up,m,y,sum_sdiff s (f:=e),mul_le_mul_of_nonneg_left r f]

lemma area (h : Sheet L e v Z d δ P) :
    δ*(L.card:ℝ)*(L.card+1) ≤
      1+(2*(d:ℝ)-2)*0.031+d*(d+1:ℝ)*0.001 := by
  have m : (1:ℝ) ≤ d := by exact_mod_cast h.zd
  rw [h.size,Nat.cast_add]
  linarith only [h.step,mul_le_mul_of_nonneg_left h.zMax (show 0≤2*(d:ℝ)-2 by linarith),
    mul_le_mul_of_nonneg_left h.ud (show (0:ℝ) ≤ d*(d+1:ℝ) by positivity)]

lemma heads (h : Sheet L e v Z d δ P) :
    ∃ S ⊆ L, S.card=d ∧ d≤3 ∧ (∀ i ∈ S, bar d ≤ v i) := by
  let S := L.filter fun i => bar d ≤ v i
  have s : S ⊆ L := filter_subset ..
  have hi (i) (a : i ∈ S) := (mem_filter.mp a).2
  have lo (i) (a : i ∈ L\S) : v i ≤ bar d := by
    obtain ⟨m,n⟩ := mem_sdiff.mp a
    exact le_of_not_ge (fun g => n (mem_filter.mpr ⟨m,g⟩))
  have l := h.major s hi lo
  have n := h.count s hi
  have area' := h.area
  have w := h.narrow
  have p := h.zd
  have u : (S.card:ℝ) ≤ d := by exact_mod_cast n
  refine ⟨S,s,?_,?_,hi⟩
  · by_contra! ne
    have j : (S.card:ℝ)+1 ≤ d := by exact_mod_cast (show S.card+1 ≤ d by omega)
    interval_cases d <;> push_cast at j <;> norm_num [bar,slope] at l area' <;> linarith only [l,j,area']
  · by_contra! ne
    interval_cases d <;> push_cast at u <;> norm_num [bar,slope] at l area' <;> linarith only [l,u,area']
end Sheet

structure Head (L S : Finset V) (e v : V → ℝ) (Z d : ℕ) (δ P : ℝ) (x : V) : Prop
    extends Sheet L e v Z d δ P where
  sub : S ⊆ L
  card : S.card=d
  small : d ≤ 3
  top : Sheet.bar d ≤ v x
  mem : x ∈ S
  least : ∀ i ∈ S, v x ≤ v i

namespace Head
variable (h : Head L S e v Z d δ P x)
include h

lemma price : Lens δ P (v x) (e x) := h.localCost _ (h.sub h.mem)

lemma low_sum : d*v x ≤ ∑ i ∈ S, v i := by
  have t := sum_le_sum h.least
  rw [sum_const,nsmul_eq_mul,h.card] at t
  exact t

lemma gap :
    δ*(max (Z:ℝ) 3) ≤ d*(1-v x)+δ*(d:ℝ)*(d-1)/2 := by
  linarith only [h.low_sum,h.few S h.sub h.card]

lemma tail (hi : i ∈ L\S) :
    v i ≤ d*(1-v x) + δ*(d+1:ℝ)*(d+2)/2 := by
  have sub := h.sub
  obtain ⟨n,g⟩ := mem_sdiff.mp hi
  have t := h.cum _ (insert_subset_iff.mpr ⟨n,sub⟩)
  rw [sum_insert g,card_insert_of_notMem g,h.card,Nat.cast_add,Nat.cast_one] at t
  linarith only [t,h.low_sum]

lemma afford {c B : ℝ} (a : 0 < α) (k : (Z:ℝ)*δ ≤ α)
    (p : 0 < f) (l : (Z:ℝ)*δ ≤ c*(α*f))
    (b : d*(1-v x) + δ*(d+1:ℝ)*(d+2)/2 + 4.01*δ*P + f ≤ 1)
    (pay : β + α + 4.01*c*((Z:ℝ)*δ) ≤ 1)
    (point : e x ≤ β*P+B) :
    (d:ℝ)-0.7 ≤ 0.75001*(d-1:ℝ) + B +
      c*(d*(1-v x)+δ*(L.card:ℝ)*(L.card+1)/2) := by
  have pd := h.pd
  have zp := h.zMin
  have pos := mul_pos zp pd
  have pp := h.np
  have pc := pos_of_mul_pos_left (pos.trans_le l) (mul_pos a p).le
  have ub (i) (hi : i ∈ L\S) : e i ≤ α*δ*P/((Z:ℝ)*δ)+c*(v i+4.01*δ*P) := by
    have q := h.localCost i (mem_sdiff.mp hi).1
    have mv := q.nonneg
    have j := q.center pd pp pos a k p (by linarith only [h.tail hi,b])
    exact j.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos a p)).mpr l) (by positivity)))
  have t := sum_le_sum ub
  have n : (L\S).card = Z := by
    have := card_sdiff_add_card_eq_card h.sub
    have := h.card
    have := h.size
    omega
  rw [sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,n,show (Z:ℝ)*(α*δ*P/(Z*δ))=α*P by field_simp] at t
  have m := sum_le_sum (s:=S.erase x) fun i hi =>
    (h.localCost i (h.sub (mem_erase.mp hi).2)).cap
  have ex : ((S.erase x).card:ℝ)+1=d := by
    exact_mod_cast (card_erase_add_one h.mem).trans h.card
  rw [sum_const,nsmul_eq_mul] at m
  have r : ∑ i ∈ L\S, v i ≤ d*(1-v x)+δ*(L.card:ℝ)*(L.card+1)/2 := by
    linarith only [h.cum _ (by rfl),sum_sdiff h.sub (f:=v),h.low_sum]
  linarith only [h.high,m,ex,sum_sdiff h.sub (f:=e),sum_erase_add _ e h.mem,t,
    point,mul_le_mul_of_nonneg_right pay pp,mul_le_mul_of_nonneg_left r pc.le]


lemma early (z : Z ≤ 6) : False := by
  have zu : (Z:ℝ) ≤ 6 := by exact_mod_cast z
  have t := h.zd
  have u := h.small
  have k : (Z:ℝ)*δ ≤ 0.006 := by linarith only [mul_le_mul zu h.ud h.pd.le (by norm_num)]
  have j : δ*P ≤ 0.0067 := by
    have p := h.load
    have n : (0:ℝ) ≤ L.card := by positivity
    have m : P ≤ 6.7 := by linarith
    linarith only [mul_le_mul h.ud m h.np (by norm_num)]
  have g := h.top
  have f : d*(1-v x) ≤ 0.48 := by
    interval_cases d <;> norm_num [Sheet.bar] at g ⊢ <;> linarith
  have l : δ*(d+1:ℝ)*(d+2)/2 ≤ 0.01 := by
    interval_cases d <;> norm_num <;> linarith only [h.ud]
  have area : δ*(L.card:ℝ)*(L.card+1)/2 ≤ 0.045 := by
    have p : (L.card:ℝ) ≤ 9 := by exact_mod_cast (show L.card ≤ 9 by rw [h.size]; omega)
    linarith only [mul_le_mul (mul_le_mul h.ud p (by positivity) (by norm_num))
      (add_le_add_left p 1) (by positivity) (by norm_num)]
  have j' {B : ℝ} := h.afford (B:=B) (α:=0.105) (c:=0.125) (β:=0.88) (f:=0.47)
    (by norm_num) (by linarith) (by norm_num) (by linarith)
    (by linarith only [j,f,l]) (by linarith)
  have w : (1:ℝ) ≤ d := by exact_mod_cast t
  by_cases m : δ*4 ≤ 1-v x
  · have a := j' (h.price.indexed h.pd (by norm_num) (by norm_num) m)
    norm_num at a
    linarith only [f,area,a,w]
  have b : d*(1-v x) ≤ 0.012 := by
    have d' : (d:ℝ) ≤ 3 := by exact_mod_cast u
    exact le_trans (mul_le_mul d' (show 1-v x ≤ 0.004 by linarith only [h.ud,not_le.mp m])
      (sub_nonneg.mpr h.price.one) (by norm_num)) (by norm_num)
  have g' := h.gap
  have g : δ*3 ≤ d*(1-v x)+δ*(d:ℝ)*(d-1)/2 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h.pd.le).trans g'
  interval_cases d
  · norm_num at g
    have a := j' (h.price.indexed h.pd (by norm_num) (show (0:ℝ)≤3 by norm_num) g)
    norm_num at a
    norm_num at b
    linarith only [a,b,area]
  · norm_num at g
    have a := j' (h.price.indexed h.pd (by norm_num) (show (0:ℝ)≤1 by norm_num)
      (by linarith only [g]))
    norm_num at a b
    linarith only [a,b,area]
  · have a := j' (show e x ≤ 0.88*P+0.75001 by linarith only [h.np,h.price.cap])
    norm_num at a b
    linarith only [a,b,area]

lemma late (z : 7 ≤ Z) : False := by
  have zu : (7:ℝ) ≤ Z := by exact_mod_cast z
  have t := h.zd
  have u := h.small
  have k := h.zMax
  have j := h.caps.1
  have g := h.top
  have gap : δ*7 ≤ d*(1-v x)+δ*(d:ℝ)*(d-1)/2 :=
    (mul_le_mul_of_nonneg_left (zu.trans (le_max_left _ _)) h.pd.le).trans h.gap
  have area := h.area
  have ud := h.ud
  interval_cases d
  · norm_num [Sheet.bar] at g gap area
    have pt := h.price.indexed h.pd (show (0:ℝ)<0.5 by norm_num) (show (0:ℝ)≤7 by norm_num)
      (by linarith only [gap])
    have p := h.afford (α:=0.47) (c:=0.1) (β:=0.5) (f:=0.66) (by norm_num)
      (by linarith only [k]) (by norm_num) (by linarith only [k])
      (by norm_num; linarith only [ud,g,j]) (by linarith only [k]) pt
    norm_num at p
    linarith only [area,p,g]
  · norm_num [Sheet.bar] at g gap area
    have pt := h.price.indexed h.pd (show (0:ℝ)<0.5 by norm_num) (show (0:ℝ)≤3 by norm_num)
      (by linarith only [gap])
    have p := h.afford (α:=0.47) (c:=0.123) (β:=0.5) (f:=0.54) (by norm_num)
      (by linarith only [k]) (by norm_num) (by linarith only [k])
      (by norm_num; linarith only [ud,g,j]) (by linarith only [k]) pt
    norm_num at p
    linarith only [area,p,g]
  · norm_num [Sheet.bar] at g gap area
    have pt := h.price.indexed h.pd (show (0:ℝ)<0.5 by norm_num) (show (0:ℝ)≤4/3 by norm_num)
      (by linarith only [gap])
    have p := h.afford (α:=0.47) (c:=0.174) (β:=0.5) (f:=0.38) (by norm_num)
      (by linarith only [k]) (by norm_num) (by linarith only [k])
      (by norm_num; linarith only [ud,g,j]) (by linarith only [k]) pt
    norm_num at p
    linarith only [area,p,g]

end Head

theorem Sheet.impossible (h : Sheet L e v Z d δ P) : False := by
  obtain ⟨S,s,n,k,t⟩ := h.heads
  have ne : S.Nonempty := card_pos.mp (n.symm ▸ h.zd)
  obtain ⟨x,hx,q⟩ := S.exists_min_image v ne
  have y : Head L S e v Z d δ P x := ⟨h,s,n,k,t x hx,hx,q⟩
  rcases le_or_gt Z 6 with j|j
  · exact y.early j
  · exact y.late j


end Launch
end
end Packet617

/- Integer estimates for the first reduction. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Launch

variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} 
  {r a Z d K : ℕ} {δ P u k f m c α β b F : ℝ} {g e : V → ℝ}
  {G : Web V} {D : Arcs V W} {N : SimpleGraph V}

open Local617

def view (N : SimpleGraph V) (C : Finset V) (δ : ℝ) (i : V) := 1-δ*deg Nᶜ C i

lemma tally (N : SimpleGraph V) (C S : Finset V) (δ : ℝ) :
    ∑ i ∈ S, view N C δ i = S.card-δ*cnt Nᶜ S C := by
  simp only [view,cnt,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,Nat.cast_sum]

lemma complement (h : Full (fromGraph N) C) : mass Nᶜ C = 0 := by
  apply indep_mass
  intro i hi j hj ne e
  exact e.2 ((h i hi j hj).resolve_left ne)

lemma sum_cap (pal : Palette N r) (pd : 0 < δ) (rate : (r:ℝ)*δ=1)
    (h : Full (fromGraph N) C) (n : C.card + d = r) (sc : S ⊆ Y\C) :
    ∑ i ∈ S, view N C δ i ≤ d+δ*(S.card:ℝ)*(S.card+1)/2 := by
  rw [tally]
  have dj : Disjoint C S := disjoint_right.mpr fun i hi => (mem_sdiff.mp (sc hi)).2
  have cost := pal.small_mass (C∪S)
  rw [mass_union _ dj,card_union_of_disjoint dj,complement h] at cost
  have w : 2*r*S.card ≤ 2*cnt Nᶜ S C + S.card*(S.card+1) + 2*r*d := by
    have r' : r-1+1=r := by have := pal.hr; omega
    linarith only [cost,mass_upper Nᶜ S,congrArg (· * S.card) r',congrArg (· * C.card) r',
      congrArg (· * r) r',congrArg (· * r) n,n,Nat.zero_le d]
  have v : 2*(r:ℝ)*S.card ≤ 2*cnt Nᶜ S C + (S.card:ℝ)*(S.card+1) + 2*r*d := by
    exact_mod_cast w
  linarith only [mul_le_mul_of_nonneg_left v pd.le,congrArg (· * (S.card:ℝ)) rate,
    congrArg (· * (d:ℝ)) rate]

lemma deep (h : Full (fromGraph N) C) (n : C.card + d = r)
    (sub : C ⊆ Y) (sc : S ⊆ Y\C) (f : Few N Y r a) (q : S.card=d) :
    2*a + d ≤ d^2 + 2*cnt Nᶜ S C := by
  have dj : Disjoint C S := disjoint_right.mpr fun i hi => (mem_sdiff.mp (sc hi)).2
  have cost := f (C∪S) (union_subset sub (sc.trans sdiff_subset))
    (by rw [card_union_of_disjoint dj,q,n])
  rw [mass_union _ dj,complement h] at cost
  have m := mass_upper Nᶜ S
  rw [q] at m
  omega

lemma sum_gap (pd : 0 < δ) (h : Full (fromGraph N) C) (n : C.card + d = r)
    (sub : C ⊆ Y) (sc : S ⊆ Y\C) (f : Few N Y r 3) (g : Few N Y r Z) (q : S.card=d) :
    (∑ i ∈ S, view N C δ i) + δ*(max (Z:ℝ) 3) ≤ d+δ*(d:ℝ)*(d-1)/2 := by
  rw [tally,q]
  have p : 2*max (Z:ℝ) 3 + d ≤ (d:ℝ)^2 + 2*cnt Nᶜ S C := by
    have j : Few N Y r (max Z 3) := by
      rcases le_total Z 3 with s|s
      · rwa [max_eq_right s]
      · rwa [max_eq_left s]
    exact_mod_cast deep h n sub sc j q
  linarith only [mul_le_mul_of_nonneg_left p pd.le]

structure Open (N : SimpleGraph V) (Y C J : Finset V)
    (δ P : ℝ) (g : V → ℝ) (D : Arcs V W) : Prop where
  book : Book (fromGraph N) Y C J (fun _ => δ) (fun _ => 0) g δ 0.49998 (δ*P) D
  pd : 0 < δ
  full : C.card * δ ≤ 1

namespace Open
variable (h : Open N Y C J δ P g D)
include h

lemma positive : 0 ≤ P := by
  apply nonneg_of_mul_nonneg_right _ h.pd
  exact (sum_nonneg fun j hj => mul_nonneg h.pd.le
    (h.book.positive _ (h.book.sub hj))).trans h.book.allocated

lemma tied : δ*(C\J).card ≤ 4.01*δ*P := by
  have a : (∑ i ∈ C\J, δ*g i) ≤ δ*P :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ =>
      mul_nonneg h.pd.le (h.book.positive _ (h.book.sub hi)))) h.book.allocated
  have z (i) (hi : i ∈ C\J) : δ*0.24999 ≤ δ*g i := by
    obtain ⟨hi,u⟩ := mem_sdiff.mp hi
    have t := h.book.large i (mem_sdiff.mpr ⟨h.book.sub hi,u⟩)
    exact mul_le_mul_of_nonneg_left (by linarith) h.pd.le
  have m := (sum_le_sum z).trans a
  rw [sum_const,nsmul_eq_mul] at m
  linarith only [m,mul_nonneg h.pd.le h.positive]

omit h in
lemma missing {x y : V} (a : Nᶜ.Adj x y) : ¬(fromGraph N).link x y :=
  fun e => a.2 (e.resolve_left a.1)

lemma point (hi : i ∈ Y\C) : Lens δ P (view N C δ i) (1-g i) := by
  obtain ⟨t,l⟩ := mem_sdiff.mp hi
  let _ : DecidablePred (Nᶜ.Adj i) := fun _ => Classical.propDecidable _
  have r := h.book.large i (mem_sdiff.mpr ⟨t,fun y => l (h.book.sub' y)⟩)
  have d := h.pd
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (by positivity),by linarith,?_,
    view N J δ i,?_,?_,?_⟩
  · have a : (deg Nᶜ C i:ℝ) ≤ C.card := by exact_mod_cast deg_bound Nᶜ C i
    linarith only [h.full,mul_le_mul_of_nonneg_left a d.le]
  · intro s ps
    have m := h.book.rough _ t (C.filter (Nᶜ.Adj i)) (filter_subset ..)
      (fun _ hj => missing (mem_filter.mp hj).2) _ ps
    simp only [sub_zero,mul_one,sum_const,nsmul_eq_mul] at m
    unfold view deg
    linarith only [m]
  · have a : (deg Nᶜ J i:ℝ) ≤ deg Nᶜ C i := by exact_mod_cast deg_mono Nᶜ h.book.sub' i
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left a d.le) _
  · have a : (deg Nᶜ C i:ℝ) ≤ deg Nᶜ J i + ((C\J).card:ℝ) := by
      have := deg_bound Nᶜ (C\J) i
      have := deg_split Nᶜ h.book.sub' i
      exact_mod_cast (show deg Nᶜ C i ≤ deg Nᶜ J i + (C\J).card by omega)
    unfold view
    linarith only [mul_le_mul_of_nonneg_left a d.le,h.tied]
  · intro s ps us
    have m := h.book.sharp _ t (J.filter (Nᶜ.Adj i)) (filter_subset ..)
      (fun _ hj => missing (mem_filter.mp hj).2) s 1 ps us
      (by rw [sum_const,nsmul_eq_mul]; exact h.full) (by linarith)
    simp only [sub_zero,mul_one,sum_const,nsmul_eq_mul,denom,div_one] at m
    unfold view deg
    linarith only [m]


lemma high (q : D.total ≤ δ*(Z+0.7)) (n : (Y\C).card = Z+d) :
    (d:ℝ)-0.7+P ≤ ∑ i ∈ Y\C, (1-g i) := by
  have p := h.book.value
  simp only [mul_zero,sum_const_zero,sub_zero,← mul_sum] at p
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,n,Nat.cast_add,mul_one]
  apply le_of_mul_le_mul_left _ h.pd
  linarith only [p,q]

lemma costly (pal : Palette N r) (rate : (r:ℝ)*δ=1) (ud : δ ≤ 0.001)
    (n : C.card+d=r) (pd : 1 ≤ d) (size : Y.card=r+Z) (z : 1 ≤ Z)
    (gap : Z*(Z+3)<r) (f : Few N Y r 3) (g' : Few N Y r Z) :
    δ*(Z+0.7) < D.total := by
  have m := h.book
  have l : (Y\C).card=Z+d := by
    have := card_sdiff_add_card_eq_card m.sub; omega
  have a : (Z:ℝ)*((Z:ℝ)+3)*δ ≤ 1 := by
    rw [← rate]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap.le) h.pd.le
  by_contra! q
  have y : Sheet (Y\C) (fun i => 1-g i) (view N C δ) Z d δ P :=
    ⟨pd,z,l,h.pd,ud,a,h.positive,fun _ hi => h.point hi,
      fun _ s => sum_cap pal h.pd rate m.cl n s,
      fun _ s => sum_gap h.pd m.cl n m.sub s f g',h.high q l⟩
  exact y.impossible
end Open

theorem seek [Fintype V] (M : Core N r X a) (rate : (r:ℝ)*δ=1) (pd : 0<δ)
    (ud : δ≤0.001) (sub : Y⊆X) (size : Y.card=r+Z) (z : 1≤Z) (gap : Z*(Z+3)<r)
    (f : Few N X r 3) (g' : Few N X r Z) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+0.7) := by
  obtain ⟨C,J,g,A,D,m⟩ := Desk.obtain_book (fromGraph N)
    (show Positive Y (fun _ => δ) from fun _ _ => pd)
    (show Nonneg Y (fun _ => 0) from fun _ _ => le_rfl) (show δ < 1 by linarith)
    (show (0.49998:ℝ)<1/2 by norm_num)
  have n := M.cl C (m.sub.trans sub)
    (fun i hi j hj ne => (m.cl i hi j hj).resolve_left ne)
  have nr : C.card ≤ r := by omega
  have h : Open N Y C J δ (A/δ) g D := by
    refine ⟨by rwa [mul_div_cancel₀ _ pd.ne'],pd,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nr) pd.le).trans_eq rate
  have q := h.costly M.pal rate ud (Nat.add_sub_of_le nr) (by have := M.hr; omega)
    size z gap (fun S s => f S (s.trans sub)) (fun S s => g' S (s.trans sub))
  obtain ⟨E,v,t,-⟩ := (Arcs.Pattern.of_book m).thin (by linarith) (by positivity) q.le
  exact ⟨E,C,v,t⟩

end Launch
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Loss

variable {δ z k A E τ t u v p h f x y ρ μ r a b c d N K S U L H F : ℝ}

/-- The costs on the supporting clique are split into the squared
dual cost A and the cost E of the lengths. -/
structure Window (δ z k A E τ : ℝ) : Prop where
  pd : 0 < δ
  ud : δ ≤ 0.001
  pz : 0 < z
  uz : z ≤ 0.032
  pk : 0 < k
  na : 0 ≤ A
  ne : 0 ≤ E
  small : A+E+0.24999*k ≤ z
  ue : E ≤ 0.0014
  ut : τ ≤ 0.96
  slope : τ+k ≤ 0.988

/-- Constraints on an individual point outside the clique. -/
structure Limit (k A E f a r : ℝ) : Prop where
  nf : 0 ≤ f
  price : 0 ≤ a
  cap : r ≤ 1-a
  charged : r ≤ 0.75001-0.5*a
  rough : (k+f)*(r-A/k) ≤ k*(1-a)+E
  centered : a ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧
      y ≤ 1-f+4.01*A+2.01*E ∧
      (1-y+(k/0.96)*y)*(r-A/(k/0.96)) ≤ (k/0.96)*y*(1-a)+E

def bill (δ z k τ f a r h : ℝ) :=
  (1-δ)*r + score δ (1+z-k) (f+max (z-k) 0) h + τ*h*a - 0.52*z*a

def ceiling (δ z k A E τ : ℝ) :=
  0.999*(k-z)^2 + (1-δ)*A + (0.999-τ+0.52*z)*E + 0.399*z^3+1.31*δ*z^2

namespace Window

variable (w : Window δ z k A E τ)
include w

lemma uk : k ≤ 0.129 := by
  linarith only [w.small,w.na,w.ne,w.uz]

lemma kz : k ≤ 4.001*z := by
  linarith only [w.small,w.na,w.ne,w.pk]

lemma x_bounds : 0 ≤ max (k-z) 0 ∧ max (k-z) 0 ≤ 0.751*k ∧
    k - max (k-z) 0 ≤ 0.032 ∧ (max (k-z) 0)^2 ≤ (k-z)^2 := by
  rcases le_total 0 (k-z) with h|h
  · rw [max_eq_left h]
    exact ⟨h,by linarith only [w.kz,w.pk],by linarith only [w.uz],le_rfl⟩
  · rw [max_eq_right h]
    exact ⟨le_rfl,by linarith only [w.pk],by linarith only [w.uz,h],by simpa using sq_nonneg (k-z)⟩

lemma due (f : ℝ) :
    1-max (k-z) 0-1.032*δ-f ≤ (1-δ)*(1+z-k)-(f+max (z-k) 0) := by
  have n : 1+z-k ≤ 1.032 := by linarith only [w.uz,w.pk]
  have e : z-k+max (k-z) 0 = max (z-k) 0 := by
    rcases le_total k z with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),add_zero]
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  linarith only [e,mul_le_mul_of_nonneg_left n w.pd.le]

lemma free : 0.999*(max (k-z) 0)^2 + (1-δ)*A + 0.039*E ≤ ceiling δ z k A E τ := by
  have n := w.pd
  have p := w.pz
  have e := w.ne
  unfold ceiling
  linarith only [w.x_bounds.2.2.2,mul_le_mul_of_nonneg_right w.ut e,
    mul_nonneg p.le e, pow_nonneg p.le 3,mul_nonneg n.le (sq_nonneg z)]


lemma small_miss (j : Limit k A E f a r) (ua : a ≤ 1) (uf : f ≤ 0.034) :
    k * bill δ z k τ f a r 0.7 ≤ ceiling δ z k A E τ := by
  have n : 0 ≤ 1-δ := by linarith only [w.ud]
  have v : (1-δ)*r ≤ 0.75001-0.5*a := by
    linarith only [mul_le_mul_of_nonneg_left j.charged n,
      mul_nonneg w.pd.le (show 0 ≤ 0.75001-0.5*a by linarith only [ua])]
  have u : (1-δ)*r ≤ 1-a := by
    linarith only [mul_le_mul_of_nonneg_left j.cap n,mul_nonneg w.pd.le (sub_nonneg.mpr ua)]
  have c : (1-δ)*r + τ*0.7*a-0.52*z*a ≤ 0.50001 + 0.35*(0.988-k)-0.26*z := by
    have b := mul_le_mul_of_nonneg_right w.slope j.price
    rcases le_total a 0.5 with l|l
    · linarith only [v,b,mul_le_mul_of_nonneg_left l
        (show 0 ≤ 0.7*(0.988-k)-0.52*z-0.5 by linarith only [w.uk,w.uz])]
    · linarith only [u,b,mul_le_mul_of_nonneg_left l
        (show 0 ≤ 1+0.52*z-0.7*(0.988-k) by linarith only [w.pk,w.pz])]
  let d := max (k-z) 0
  have e : bill δ z k τ f a r 0.7 ≤ -0.015-0.61*k+1.66*d := by
    unfold bill score d
    linarith only [w.due f,w.ud,uf,c,le_max_left (k-z) (0:ℝ)]
  have s : k*(-0.015-0.61*k+1.66*d) ≤ 0.999*d^2 := by
    linarith only [sq_nonneg (d-0.751*k),mul_le_mul_of_nonneg_left w.x_bounds.2.1 w.pk.le,
      mul_le_mul_of_nonneg_left w.uk w.pk.le,w.pk]
  exact (mul_le_mul_of_nonneg_left e w.pk.le).trans
    (s.trans (le_trans (by linarith only [mul_nonneg n w.na,w.ne] :
      0.999*d^2 ≤ 0.999*d^2+(1-δ)*A+0.039*E) w.free))


lemma allowance {p : ℝ} (ep : p*k^2 = E) (f : ℝ) (c : ℝ)
    (nc : 0 ≤ c) (j : ∀ k : ℝ, 0.0014*(0.961*k-0.039*f) ≤ c*k^2) :
    p*(0.961*k-0.039*f) ≤ c := by
  apply le_of_mul_le_mul_right _ (pow_pos w.pk 2)
  rcases le_total (0.961*k-0.039*f) 0 with h|h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos w.ne h,
      congrArg (· * (0.961*k-0.039*f)) ep,mul_nonneg nc (sq_nonneg k)]
  · linarith only [mul_le_mul_of_nonneg_right w.ue h,j k,congrArg (· * (0.961*k-0.039*f)) ep]

lemma left {p : ℝ} (ep : p*k^2 = E) (x : ℝ) :
    k/(k+0.034) + 2*x*k - x^2*(k+0.034) +
      p*(0.961*k-0.039*0.034) + 2*0.034 ≤ 0.997 := by
  have b : 0 < k+0.034 := by linarith only [w.pk]
  by_cases e : k ≤ 0.045
  · have t := w.allowance ep 0.034 0.245 (by norm_num) fun k => by
      linarith only [sq_nonneg (0.49*k-0.0013454)]
    have u : k/(k+0.034) + 2*x*k - x^2*(k+0.034) ≤ 0.68 := by
      apply le_of_mul_le_mul_right _ b
      linarith only [div_mul_cancel₀ k b.ne',sq_nonneg ((k+0.034)*x-k),
        mul_le_mul_of_nonneg_left e w.pk.le,e]
    linarith only [u,t]
  · have t : p*(0.961*k-0.039*0.034) ≤ 0.032 := by
      have np := nonneg_of_mul_nonneg_left (ep.ge.trans' w.ne) (pow_pos w.pk 2)
      have y : p*k ≤ 0.032 := by
        apply le_of_mul_le_mul_right _ w.pk
        linarith only [ep,w.ue,e]
      linarith only [y,np]
    have u : k/(k+0.034) + 2*x*k - x^2*(k+0.034) ≤ 0.897 := by
      apply le_of_mul_le_mul_right _ b
      linarith only [div_mul_cancel₀ k b.ne',sq_nonneg ((k+0.034)*x-k),
        mul_le_mul_of_nonneg_left w.uk w.pk.le,w.uk]
    linarith only [u,t]

lemma right {p : ℝ} (ep : p*k^2 = E) (ux : x ≤ 0.751) (kx : k-k*x ≤ 0.032) :
    k/(k+0.42) + 2*x*k - x^2*(k+0.42) +
      p*(0.961*k-0.039*0.42) + 2*0.42 ≤ 0.997 := by
  have t := w.allowance ep 0.42 0.02 (by norm_num) fun k => by
    linarith only [sq_nonneg (k-0.033635)]
  have b : 0 < k+0.42 := by linarith only [w.pk]
  let u := (k+0.42)*x-k
  have v : 0.992*k-0.05754 ≤ u^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith only [ux])
    have l : 0.42*x-0.032 ≤ u := by unfold u; linarith only [kx]
    linarith only [mul_le_mul_of_nonneg_right ux (sq_nonneg u),sq_nonneg (u-0.27),
      l,kx,ux]
  have y : k/(k+0.42) + 2*x*k - x^2*(k+0.42) ≤ 0.137 := by
    apply le_of_mul_le_mul_right _ b
    unfold u at v
    linarith only [div_mul_cancel₀ k b.ne',v,mul_le_mul_of_nonneg_left w.uk w.pk.le]
  linarith only [t,y]

lemma interpolate {p : ℝ} (ep : p*k^2 = E) (ux : x ≤ 0.751) (kx : k-k*x ≤ 0.032)
    (l : 0.034 ≤ f) (u : f ≤ 0.42) :
    k/(k+f)+2*x*k-x^2*(k+f)+p*(0.961*k-0.039*f)+2*f ≤ 0.997 := by
  have m := mul_le_mul_of_nonneg_left (w.left ep x) (sub_nonneg.mpr u)
  have n := mul_le_mul_of_nonneg_left (w.right ep ux kx) (sub_nonneg.mpr l)
  have e : 0.386*(k/(k+f)) ≤ (0.42-f)*(k/(k+0.034)) + (f-0.034)*(k/(k+0.42)) := by
    have pk := w.pk
    have pf : 0 < f := by linarith only [l]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  linarith only [m,n,e]

lemma middle (j : Limit k A E f a r) (ua : a ≤ 1) (l : 0.034 ≤ f) (u : f ≤ 0.42) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ k * bill δ z k τ f a r h ≤ ceiling δ z k A E τ := by
  let x := max (k-z) 0 / k
  let p := E/k^2
  let h := k/(k+f)
  have pk := w.pk
  have pf := j.nf
  have b : 0 < k+f := by positivity
  have nh : 0 ≤ h := by unfold h; positivity
  have uh : h ≤ 1 := (div_le_one b).mpr (by linarith)
  have er : h*(k+f) = k := div_mul_cancel₀ _ b.ne'
  have xe : k*x = max (k-z) 0 := mul_div_cancel₀ _ pk.ne'
  have he : p*k^2 = E := div_mul_cancel₀ _ (pow_pos pk 2).ne'
  have ux : x ≤ 0.751 := (div_le_iff₀ pk).mpr w.x_bounds.2.1
  have nx : 0 ≤ x := div_nonneg w.x_bounds.1 pk.le
  have m := w.interpolate he ux (by rw [xe]; exact w.x_bounds.2.2.1) l u
  have mx : h + 2*x*k - 0.999*x^2*(k+f)+p*(0.961*k-0.039*f)+2*f ≤ 0.9979 := by
    have g := mul_le_mul (pow_le_pow_left₀ nx ux 2)
      (by linarith only [w.uk,u] : k+f ≤ 0.55) b.le (by norm_num)
    unfold h
    linarith only [m,g]
  have c : (1-δ)*r ≤ (1-δ)*(A/k)+h*(1-a)+E/(k+f) := by
    have g : r-A/k ≤ h*(1-a)+E/(k+f) := by
      apply le_of_mul_le_mul_right _ b
      linarith only [j.rough,congrArg (· *(1-a)) er,div_mul_cancel₀ E b.ne']
    have n := add_nonneg (mul_nonneg nh (sub_nonneg.mpr ua)) (div_nonneg w.ne b.le)
    linarith only [mul_le_mul_of_nonneg_left g (by linarith only [w.ud] : 0 ≤ 1-δ),
      mul_nonneg w.pd.le n]
  have s : bill δ z k τ f a r h ≤ (1-δ)*(A/k)+E/(k+f)+h*(h+2*x*k+2*f-0.9979) := by
    have e : 0.99895-x*k-f ≤ (1-δ)*(1+z-k)-(f+max (z-k) 0) := by linarith only [xe,w.due f,w.ud]
    unfold bill score
    linarith only [c,mul_le_mul_of_nonneg_left e nh,mul_le_mul_of_nonneg_right w.ut
      (mul_nonneg nh j.price),mul_nonneg w.pz.le j.price,mul_nonneg nh j.price,nh]
  refine ⟨h,nh,uh,le_trans ?_ w.free⟩
  rw [← xe]
  have t : k*(E/(k+f)) = h*E := by unfold h; ring
  have g := mul_le_mul_of_nonneg_left mx (mul_nonneg pk.le nh)
  have z1 := congrArg (· * (k*x^2)) er
  have z2 := congrArg (· * (p*k)) er
  have z3 := congrArg (h * ·) he
  linarith only [g,z1,z2,z3,t,he,mul_le_mul_of_nonneg_left s pk.le,
    congrArg ((1-δ)*·) (mul_div_cancel₀ A pk.ne')]


lemma bend (Kz : K*0.96=k)
    (ex : x=max (k-z) 0) (ev : v=1.08*z+2*(x+1.032*δ+4.01*A+2.01*E))
    (ny : 0 ≤ y) (uy : y ≤ 0.58 + 4.01*A+2.01*E)
    (nr : 0 ≤ ρ) (er : ρ*(1-y+K*y) = K*y) :
    ρ*(1-2*y+ρ+v) ≤ K*y*(1+v)-0.663*ρ*y := by
  have pos : 0 < K := by linarith only [Kz,w.pk]
  have u : K ≤ 0.135 := by linarith only [Kz,w.uk]
  have yn : y+k ≤ 0.709 := by linarith only [uy,w.na,w.ne,w.small,w.uz,w.pk]
  have rl : K*y ≤ ρ := by
    linarith only [er,mul_le_mul_of_nonneg_right u (mul_nonneg nr ny),mul_nonneg nr ny]
  have rr : ρ ≤ y*(0.337+K-(1-K)*v) := by
    rcases le_total k z with l|l
    · rw [max_eq_right (by linarith only [l] : k-z ≤ 0)] at ex
      have cv : v ≤ 0.294-1.92*K := by
        linarith only [Kz,ev,ex,w.uz,w.ud,w.small,w.ne,w.pk]
      have nv : 0 ≤ v := by linarith only [ex,ev,w.pz,w.na,w.ne,w.pd]
      have s : ρ ≤ 3.45*K*y := by
        linarith only [er,mul_le_mul_of_nonneg_left yn nr,mul_nonneg nr (mul_nonneg pos.le ny),
          mul_nonneg nr w.pk.le,nr]
      rw [mul_comm _ y] at s
      exact s.trans (mul_le_mul_of_nonneg_left (by
        linarith only [cv,mul_nonneg pos.le nv,Kz,l,w.uz]) ny)
    · rw [max_eq_left (by linarith only [l] : 0 ≤ k-z)] at ex
      have cv : v ≤ 0.23 := by linarith only [ev,ex,w.uz,w.ud,w.small,w.ne,w.pk]
      have b : 0.291+1.538*K ≤ 1-y+K*y := by
        have t := mul_le_mul_of_nonneg_right yn (show 0 ≤ 1-K by linarith only [u])
        linarith only [t,Kz,congrArg (· * K) Kz,mul_le_mul_of_nonneg_left w.uk pos.le,pos]
      have t : K ≤ (0.107+1.23*K)*(0.291+1.538*K) := by
        linarith only [sq_nonneg (K-0.128),pos]
      have s : ρ ≤ y*(0.107+1.23*K) := by
        apply le_of_mul_le_mul_right _ (show 0 < 0.291+1.538*K by positivity)
        linarith only [er,mul_le_mul_of_nonneg_left b nr,mul_le_mul_of_nonneg_left t ny]
      exact s.trans (mul_le_mul_of_nonneg_left (by
        linarith only [mul_le_mul_of_nonneg_left cv (show 0 ≤ 1-K by linarith only [u])]) ny)
  linarith only [mul_le_mul_of_nonneg_left rr nr,mul_le_mul_of_nonneg_right rl ny,
    er,congrArg (· * v) er]


lemma subsidy (Kz : K*0.96=k) (ny : 0 ≤ y) (uy : y ≤ 0.709)
    (ed : d=1-y+K*y) (er : ρ*d = K*y) :
    k*(E/d-E*y-0.053*ρ*y) ≤ (0.988-τ)*E := by
  have pk := w.pk
  have pos : 0 < K := by linarith only [Kz,pk]
  have pd : 0 < d := by linarith only [ed,uy,mul_nonneg pos.le ny]
  have v : E/d-E*y-0.053*ρ*y ≤ E + (E-0.053*K)*(y^2/d) := by
    apply le_of_mul_le_mul_right _ pd
    linarith only [div_mul_cancel₀ E pd.ne',
      congrArg ((E-0.053*K)*·) (div_mul_cancel₀ (y^2) pd.ne'),
      congrArg (· * (E*(1+y))) ed,congrArg (· * y) er,
      mul_nonneg (mul_nonneg w.ne pos.le) ny,
      mul_nonneg (mul_nonneg w.ne pos.le) (sq_nonneg y)]
  by_cases e : E ≤ 0.053*K
  · have t := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e)
      (div_nonneg (sq_nonneg y) pd.le)
    exact (mul_le_mul_of_nonneg_left (show E/d-E*y-0.053*ρ*y ≤ E by linarith only [v,t])
      pk.le).trans (by linarith only [mul_le_mul_of_nonneg_right w.slope w.ne])
  have g : y^2/d ≤ 1.75 := by
    rw [div_le_iff₀ pd]
    linarith only [ed,uy,pow_le_pow_left₀ ny uy 2,mul_nonneg pos.le ny]
  have m := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (le_of_not_ge e))
  have h : (2.75*k-0.028)*E ≤ 1.75*0.053*K*k := by
    rcases le_total 0 (2.75*k-0.028) with l|l
    · linarith only [mul_le_mul_of_nonneg_left w.ue l,sq_nonneg (k-0.02),
        congrArg (· * k) Kz,pk]
    · exact (mul_nonpos_of_nonpos_of_nonneg l w.ne).trans (by positivity)
  linarith only [mul_le_mul_of_nonneg_left v pk.le,mul_le_mul_of_nonneg_left m pk.le,h,
    mul_le_mul_of_nonneg_right w.ut w.ne]

lemma linear (ex : x=max (k-z) 0)
    (ev : v=1.08*z+2*(x+1.032*δ+4.01*A+2.01*E)) :
    k*(1+v)-1.0368*z+0.96*E ≤ 1.295*x+0.257*A+1.089*E := by
  have nx : 0 ≤ x := ex.symm ▸ w.x_bounds.1
  have v0 : (k-z)*(1+v) ≤ 1.23*x := by
    rcases le_total k z with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (show 0 ≤ 1+v by linarith only [ev,nx,w.pz,w.pd,w.na,w.ne])).trans (by positivity)
    · rw [max_eq_left (sub_nonneg.mpr h)] at ex
      have cv : v ≤ 0.23 := by linarith only [ev,ex,w.uz,w.ud,w.small,w.ne,w.pk]
      linarith only [mul_le_mul_of_nonneg_left cv nx,congrArg (· * v) ex,ex]
  linarith only [v0,congrArg (· * z) ev,mul_le_mul_of_nonneg_right w.uz nx,
    mul_le_mul_of_nonneg_right w.uz w.na,mul_le_mul_of_nonneg_right w.uz w.ne,
    mul_le_mul_of_nonneg_right w.uz w.pz.le,mul_le_mul_of_nonneg_right w.ud w.pz.le,
    w.na,w.ne,nx,w.pz]

lemma curvature {u : ℝ} (nx : 0 ≤ x) (nu : 0 ≤ u) :
    u*(1.295*x+0.257*A+1.089*E)-0.61*u^2 ≤
      0.96*(0.81*x^2+0.022*A+0.011*E) := by
  have g : A ≤ 0.032 := by linarith only [w.uz,w.small,w.ne,w.pk]
  linarith only [sq_nonneg (x-0.834*u),sq_nonneg (A-0.195*u),sq_nonneg (E-0.073*u),
    mul_le_mul_of_nonneg_left g w.na,mul_le_mul_of_nonneg_left w.ue w.ne,
    mul_nonneg nx nu,mul_nonneg w.na nu,mul_nonneg w.ne nu,sq_nonneg u]

lemma base (ex : x=max (k-z) 0) (ed : d=x+1.032*δ+4.01*A+2.01*E) :
    k*((0.54*z)^2+1.08*z*d) ≤
      0.189*x^2+0.0179*A+0.52*z*E+0.399*z^3+1.31*δ*z^2 := by
  have nx : 0 ≤ x := ex.symm ▸ w.x_bounds.1
  have bk : k ≤ z+x := by linarith only [ex,le_max_left (k-z) (0:ℝ)]
  have pz := w.pz.le
  have nd := w.pd.le
  have b : (1.3716*z^2+1.11456*δ*z)*x ≤ 0.154*x^2+0.103*z^3+0.18*δ*z^2 := by
    linarith only [sq_nonneg (x-4.46*z^2-3.63*δ*z),
      mul_le_mul_of_nonneg_right w.uz (pow_nonneg pz 3),
      mul_le_mul_of_nonneg_right w.ud (mul_nonneg nd (sq_nonneg z)),
      mul_le_mul_of_nonneg_right w.uz (mul_nonneg nd (sq_nonneg z)),
      mul_nonneg (sq_nonneg z) nx,mul_nonneg (mul_nonneg nd pz) nx,
      pow_nonneg pz 3,mul_nonneg nd (sq_nonneg z)]
  have a := mul_le_mul w.uk w.uz pz (by norm_num)
  rw [ed]
  linarith only [b,mul_le_mul_of_nonneg_right a w.na,
    mul_le_mul_of_nonneg_right w.uk (mul_nonneg pz w.ne),
    mul_le_mul_of_nonneg_right bk (sq_nonneg z),
    mul_le_mul_of_nonneg_right bk (mul_nonneg nd pz),
    mul_le_mul_of_nonneg_right bk (mul_nonneg nx pz),
    mul_le_mul_of_nonneg_right w.uz (sq_nonneg x),
    w.na,mul_nonneg pz w.ne,sq_nonneg x,pow_nonneg pz 3,mul_nonneg nd (sq_nonneg z)]

lemma combined (Kz : K*0.96=k)
    (ex : x=max (k-z) 0) (ed : d=x+1.032*δ+4.01*A+2.01*E)
    (ny : 0 ≤ y) (uy : y ≤ 0.58 + 4.01*A+2.01*E)
    (nr : 0 ≤ ρ) (er : ρ*(1-y+K*y) = K*y) :
    k*((0.54*z)^2+1.08*z*d + ρ*(1-2*y+ρ+1.08*z+2*d)
      -1.08*z*y + E/(1-y+K*y)) + 0.96*(1-δ)*A ≤ ceiling δ z k A E τ := by
  let v := 1.08*z+2*d
  have ev : v=1.08*z+2*(x+1.032*δ+4.01*A+2.01*E) := by rw [← ed]
  have nx : 0 ≤ x := ex.symm ▸ w.x_bounds.1
  have ux : x^2 ≤ (k-z)^2 := ex.symm ▸ w.x_bounds.2.2.2
  have pk := w.pk.le
  have t := w.bend Kz ex ev ny uy nr er
  have m := w.subsidy Kz ny (by linarith only [uy,w.na,w.ne,w.small,w.uz,w.pk]) rfl er
  have n := w.linear ex ev
  have u := w.curvature nx (mul_nonneg pk ny)
  have rl : K*y ≤ ρ := by
    have l : K ≤ 1 := by linarith only [Kz,w.uk]
    linarith only [er,mul_le_mul_of_nonneg_right l (mul_nonneg nr ny)]
  have g : k*(K*y*(1+v)-0.61*ρ*y-1.08*z*y+E*y) ≤
      0.81*x^2+0.022*A+0.011*E := by
    linarith only [u,mul_le_mul_of_nonneg_left n (mul_nonneg pk ny),
      mul_le_mul_of_nonneg_left rl (mul_nonneg pk ny),
      congrArg (· * (k*y*(1+v))) Kz,congrArg (· * (k*y*y)) Kz]
  unfold ceiling
  unfold v at t g
  linarith only [mul_le_mul_of_nonneg_left t pk,w.base ex ed,g,m,ux,
    mul_le_mul_of_nonneg_right w.ud w.na,w.na]

lemma large_miss (j : Limit k A E f a r) (ua : a ≤ 1) (uf : 0.42 ≤ f) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ k * bill δ z k τ f a r h ≤ ceiling δ z k A E τ := by
  obtain ⟨y,ny,_,uy,b⟩ := j.centered ua
  let K := k/0.96
  let x := max (k-z) 0
  let d := x+1.032*δ+4.01*A+2.01*E
  let D := 1-y+K*y
  let ρ := K*y/D
  have nx := w.x_bounds.1
  have l : 0 < K := div_pos w.pk (by norm_num)
  have eq : K*0.96=k := div_mul_cancel₀ k (by norm_num)
  have yl : y ≤ 0.58+4.01*A+2.01*E := by linarith only [uy,uf]
  have yh : y ≤ 0.709 := by linarith only [yl,w.na,w.ne,w.small,w.uz,w.pk]
  have g := mul_nonneg l.le ny
  have p : 0.291 ≤ D := by unfold D; linarith only [g,yh]
  have pd : 0 < D := by linarith only [p]
  have nr : 0 ≤ ρ := div_nonneg g pd.le
  have er : ρ*D = K*y := div_mul_cancel₀ _ pd.ne'
  have ur : ρ ≤ 0.4 := by
    linarith only [er,mul_le_mul_of_nonneg_left p nr,
      mul_le_mul (by linarith only [w.uk,eq] : K ≤ 0.135) yh ny (by norm_num)]
  have m : r-A/K ≤ ρ*(1-a)+E/D := by
    apply le_of_mul_le_mul_right _ pd
    change D*(r-A/K) ≤ K*y*(1-a)+E at b
    linarith only [b,congrArg (· * (1-a)) er,div_mul_cancel₀ E pd.ne']
  have c : (1-δ)*r ≤ (1-δ)*(A/K)+ρ*(1-a)+E/D := by
    have n := add_nonneg (mul_nonneg nr (sub_nonneg.mpr ua)) (div_nonneg w.ne pd.le)
    linarith only [mul_le_mul_of_nonneg_left m (by linarith only [w.ud] : 0 ≤ 1-δ),
      mul_nonneg w.pd.le n]
  have h : y-d ≤ (1-δ)*(1+z-k)-(f+max (z-k) 0) := by unfold d x; linarith only [w.due f,uy]
  have t : 0 ≤ ρ+0.54*z := by linarith only [nr,w.pz]
  have u : bill δ z k τ f a r (ρ+0.54*z) ≤ (1-δ)*(A/K) +
      ((0.54*z)^2+1.08*z*d + ρ*(1-2*y+ρ+1.08*z+2*d)-1.08*z*y + E/D) := by
    unfold bill score
    linarith only [c,mul_le_mul_of_nonneg_right h t,
      mul_le_mul_of_nonneg_right w.ut (mul_nonneg t j.price),
      mul_nonneg nr j.price,mul_nonneg w.pz.le j.price]
  refine ⟨_,t,by linarith only [ur,w.uz],le_trans (mul_le_mul_of_nonneg_left u w.pk.le) ?_⟩
  have a' : k*(A/K) = 0.96*A := by unfold K; have := w.pk; field_simp
  apply le_trans _ (w.combined (K:=K) (x:=x) (d:=d) eq rfl rfl ny yl nr er)
  unfold D
  linarith only [congrArg ((1-δ)*·) a']

theorem estimate (j : Limit k A E f a r) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ k * bill δ z k τ f a r h ≤ ceiling δ z k A E τ := by
  by_cases e : a ≤ 1
  · rcases le_total f 0.034 with l|l
    · exact ⟨_,by norm_num,by norm_num,w.small_miss j e l⟩
    rcases le_total f 0.42 with u|u
    · exact w.middle j e l u
    exact w.large_miss j e u
  have u : 0 ≤ 1-δ := by linarith only [w.ud]
  refine ⟨0,le_rfl,by norm_num,le_trans ?_ w.free⟩
  have b : bill δ z k τ f a r 0 ≤ 0 := by
    unfold bill score
    linarith only [mul_nonpos_of_nonneg_of_nonpos u (show r ≤ 0 by linarith only [e,j.cap]),
      mul_nonneg w.pz.le j.price]
  linarith only [mul_nonpos_of_nonneg_of_nonpos w.pk.le b,mul_nonneg u w.na,w.ne,
    sq_nonneg (max (k-z) 0)]

end Window

end Loss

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

namespace Loss

variable {z k A E τ T : ℝ} {i : V} {φ : V → ℝ}

structure Ledger (G : Web V) (Y C J : Finset V) (w f g : V → ℝ)
    (δ A E : ℝ) (D : Arcs V W) : Prop where
  pw : Positive Y w
  nf : Nonneg Y f
  book : Book G Y C J w f g δ 0.49998 A D
  paid : ∑ i ∈ C, w i*f i = E

namespace Ledger

variable (h : Ledger G Y C J w f g δ A E D)
include h

lemma na : 0 ≤ A :=
  le_trans (sum_nonneg fun i hi => mul_nonneg (h.pw.nn i (h.book.sub hi))
    (h.book.positive _ (h.book.sub hi))) h.book.allocated

lemma ne : 0 ≤ E :=
  le_trans (sum_nonneg fun i hi => mul_nonneg (h.pw.nn i (h.book.sub hi))
    (h.nf _ (h.book.sub hi))) h.paid.le

lemma subcost {P : Finset V} (s : P ⊆ C) : (∑ i ∈ P, w i*f i) ≤ E :=
  le_trans (sum_le_sum_of_subset_of_nonneg s
    (fun i hi _ => mul_nonneg (h.pw.nn i (h.book.sub hi)) (h.nf _ (h.book.sub hi)))) h.paid.le

lemma tied : (∑ i ∈ C\J, w i) ≤ 4.01*A+2.01*E := by
  have u : (∑ i ∈ C\J, w i*g i) ≤ A :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i hi _ => mul_nonneg (h.pw.nn _ (h.book.sub hi)) (h.book.positive _ (h.book.sub hi))))
      h.book.allocated
  have t : 0.49998 * (∑ i ∈ C\J, w i) ≤
      2*(∑ i ∈ C\J, w i*g i)+(∑ i ∈ C\J, w i*f i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    have j := h.book.large i (mem_sdiff.mpr ⟨h.book.sub m,n⟩)
    linarith only [mul_le_mul_of_nonneg_left j (h.pw.nn _ (h.book.sub m))]
  linarith only [u,t,h.subcost (P:=C\J) sdiff_subset,h.na,h.ne]


lemma missed_cost (i : V) (P : Finset V) (s : P ⊆ C) :
    holes G P w i*(1-f i)-E ≤ ∑ j ∈ missed G P i, w j*(1-f i-f j) := by
  have t := h.subcost (P:=missed G P i) ((filter_subset ..).trans s)
  unfold holes
  simp only [mul_sub _ (1-f i) (f _),sum_sub_distrib,← sum_mul]
  linarith only [t]

lemma hit (i : V) : holes G C w i ≤ holes G J w i+4.01*A+2.01*E := by
  have disj : Disjoint (missed G J i) (C\J) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 (mem_filter.mp u).1
  have s : missed G C i ⊆ missed G J i ∪ (C\J) := by
    intro j hj
    obtain ⟨l,r⟩ := mem_filter.mp hj
    by_cases e : j ∈ J
    · exact mem_union_left _ (mem_filter.mpr ⟨e,r⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨l,e⟩)
  have v : missed G J i ∪ (C\J) ⊆ C :=
    union_subset ((filter_subset ..).trans h.book.sub') sdiff_subset
  have b := sum_le_sum_of_subset_of_nonneg (f:=w) s fun j hj _ => h.pw.nn _ (h.book.sub (v hj))
  rw [sum_union disj] at b
  unfold holes
  linarith only [b,h.tied]


lemma limit (i : V) (hi : i ∈ Y\C) (pd : 0 ≤ δ)
    (cc : ∑ j ∈ C, w j = 1+z-k) (pk : 0 < k) (uk : k ≤ 0.96)
    (ua : f i ≤ 1) :
    Limit k A E (max (holes G C w i-max (z-k) 0) 0) (f i) (1-g i-f i) := by
  obtain ⟨iy,ni⟩ := mem_sdiff.mp hi
  have pc : Positive C w := h.pw.mono h.book.sub
  have phc : 0 ≤ holes G C w i := sum_nonneg fun j hj => pc.nn _ (mem_filter.mp hj).1
  let c := max (z-k) 0
  have nc : 0 ≤ c := le_max_right _ _
  have nn := h.book.positive i iy
  have u := h.book.large i (mem_sdiff.mpr ⟨iy,fun e => ni (h.book.sub' e)⟩)
  refine ⟨le_max_right ..,h.nf i iy,by linarith only [nn],by linarith only [u],?_,?_⟩
  · have e := h.book.rough i iy (missed G C i) (filter_subset ..)
      (fun j hj => (mem_filter.mp hj).2) _ pk
    have t : (k+holes G C w i)*(1-g i-f i-A/k) ≤ k*(1-f i)+E := by
      have b := (h.missed_cost i C (Subset.rfl)).trans e
      unfold holes
      unfold holes at b
      linarith only [b]
    rcases le_total (1-g i-f i-A/k) 0 with l|l
    · exact (mul_nonpos_of_nonneg_of_nonpos (add_nonneg pk.le (le_max_right ..)) l).trans
        (add_nonneg (mul_nonneg pk.le (sub_nonneg.mpr ua)) h.ne)
    have d : max (holes G C w i-c) 0 ≤ holes G C w i :=
      max_le (sub_le_self _ nc) phc
    exact (mul_le_mul_of_nonneg_right (add_le_add_right d k) l).trans t
  intro _
  let F := holes G J w i
  have pf : 0 ≤ F := sum_nonneg fun j hj => pc.nn _ (h.book.sub' (mem_filter.mp hj).1)
  have uc : (∑ j ∈ C, w j) ≤ 1+c := by linarith only [cc,show z-k ≤ c from le_max_left ..]
  have sf : F ≤ ∑ j ∈ C, w j :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans h.book.sub')
      fun _ hj _ => pc.nn _ hj
  have b : 0 < 1+c := by linarith only [nc]
  let y := 1-F/(1+c)
  have ny : 0 ≤ y := sub_nonneg.mpr ((div_le_one b).mpr (sf.trans uc))
  have uy : y ≤ 1 := sub_le_self _ (div_nonneg pf b.le)
  have e : (1-y)*(1+c) = F := by unfold y; rw [sub_sub_cancel,div_mul_cancel₀ _ b.ne']
  refine ⟨y,ny,uy,?_,?_⟩
  · have t : holes G C w i ≤ F+4.01*A+2.01*E := h.hit i
    change y ≤ 1-max (holes G C w i-c) 0+4.01*A+2.01*E
    rcases le_total (holes G C w i-c) 0 with l|l
    · rw [max_eq_right l]
      linarith only [uy,h.na,h.ne]
    rw [max_eq_left l]
    linarith only [e,t,mul_nonneg ny nc]
  let K := k/0.96
  have p : 0 < K := by unfold K; positivity
  have t := h.book.sharp i iy (missed G J i) (filter_subset ..)
    (fun j hj => (mem_filter.mp hj).2) K (1+c) p
    (by apply le_trans _ (le_add_of_nonneg_right nc); exact (div_le_one (by norm_num)).mpr uk)
    uc (by linarith only [pd,nc])
  have m : F*(1-f i)-E ≤ (F+K*y)*(g i+A/K) :=
    (h.missed_cost i J h.book.sub').trans t
  have l : 1-y ≤ F := by linarith only [e,mul_nonneg (sub_nonneg.mpr uy) nc]
  rcases le_total (1-g i-f i-A/K) 0 with r|r
  · exact (mul_nonpos_of_nonneg_of_nonpos
        (add_nonneg (sub_nonneg.mpr uy) (mul_nonneg p.le ny)) r).trans
        (add_nonneg (mul_nonneg (mul_nonneg p.le ny) (sub_nonneg.mpr ua)) h.ne)
  change (1-y+K*y)*(1-g i-f i-A/K) ≤ K*y*(1-f i)+E
  linarith only [m,mul_le_mul_of_nonneg_right l r]


lemma individual (m : Window δ z k A E τ) (i : V) (hi : i ∈ Y\C)
    (cc : ∑ j ∈ C, w j = 1+z-k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      k*((1-δ)*(1-g i-f i)+score δ (1+z-k) (holes G C w i) t+
        τ*t*f i-0.52*z*f i) ≤ ceiling δ z k A E τ := by
  rcases le_total (f i) 1 with l|l
  · have j := h.limit i hi m.pd.le cc m.pk (by linarith only [m.uk]) l
    obtain ⟨t,nt,ut,b⟩ := m.estimate j
    refine ⟨t,nt,ut,le_trans (mul_le_mul_of_nonneg_left ?_ m.pk.le) b⟩
    unfold bill score
    linarith only [mul_le_mul_of_nonneg_right
      (le_max_left (holes G C w i-max (z-k) 0) 0) nt]
  have u : 0 ≤ 1-δ := by linarith only [m.ud]
  have n := h.book.positive i (mem_sdiff.mp hi).1
  have gc : 0 ≤ ceiling δ z k A E τ := by
    linarith only [m.free,mul_nonneg u h.na,h.ne,sq_nonneg (max (k-z) 0)]
  refine ⟨0,le_rfl,by norm_num,le_trans (mul_nonpos_of_nonneg_of_nonpos m.pk.le ?_) gc⟩
  unfold score
  linarith only [mul_nonpos_of_nonneg_of_nonpos u
    (show 1-g i-f i ≤ 0 by linarith only [l,n]),mul_nonneg m.pz.le (h.nf i (mem_sdiff.mp hi).1)]


lemma budget :
    (∑ i ∈ Y\C, w i*g i)+(∑ i ∈ Y\C, w i*f i)+A+E ≤ D.total+D.margin Y w f := by
  have m := h.book.value
  rw [Arcs.margin]
  simp only [sub_mul,sum_sub_distrib]
  rw [← sum_sdiff h.book.sub (f:=fun i => w i*f i), h.paid]
  linarith only [m]

lemma small (s : D.total+D.margin Y w f ≤ z) (ek : (∑ i ∈ Y\C, w i) = k) :
    A+E+0.24999*k ≤ z := by
  have t : 0.24999*(∑ i ∈ Y\C, w i) ≤
      (∑ i ∈ Y\C, w i*g i)+(∑ i ∈ Y\C, w i*f i) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    have j := h.book.large i (mem_sdiff.mpr ⟨m,fun t => n (h.book.sub' t)⟩)
    linarith only [mul_le_mul_of_nonneg_left j (h.pw.nn _ m),mul_nonneg (h.pw.nn i m) (h.nf i m)]
  linarith only [ek,t,h.budget,s]


lemma aggregate (ek : (∑ i ∈ Y\C, w i) = k)
    (cc : ∑ j ∈ C, w j = 1+z-k) (pd : 0 < δ) (ud : δ ≤ 0.001)
    (pz : 0 < z) (uz : z ≤ 0.032)
    (sm : A+E+0.24999*k ≤ z) (ue : E ≤ 0.0014) (ut : τ ≤ 0.96)
    (slope : τ+k ≤ 0.988) :
    ∃ φ, Nonneg (Y\C) φ ∧ (∀ i ∈ Y\C, φ i ≤ 1) ∧
      (∑ i ∈ Y\C, w i*((1-δ)*(1-g i-f i)+score δ (1+z-k) (holes G C w i) (φ i)+
        τ*φ i*f i-0.52*z*f i)) ≤ ceiling δ z k A E τ := by
  rcases (Y\C).eq_empty_or_nonempty with e|n
  · refine ⟨fun _ => 0,fun _ _ => le_rfl,fun _ _ => zero_le_one,?_⟩
    rw [e,sum_empty]
    have u : 0 ≤ 1-δ := by linarith
    have v : 0 ≤ 0.999-τ+0.52*z := by linarith only [ut,pz]
    unfold ceiling
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity)
      (mul_nonneg u h.na)) (mul_nonneg v h.ne)) (by positivity)) (by positivity)
  have pk : 0 < k := ek ▸ sum_pos (h.pw.mono sdiff_subset) n
  have m : Window δ z k A E τ := ⟨pd,ud,pz,uz,pk,h.na,h.ne,sm,ue,ut,slope⟩
  choose! φ l r b using fun i hi => h.individual m i hi cc
  refine ⟨φ,l,r,?_⟩
  have a := sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (b i hi) (h.pw.nn i (mem_sdiff.mp hi).1)
  rw [← sum_mul,ek] at a
  rw [← mul_le_mul_iff_right₀ pk, mul_sum]
  apply le_trans _ a
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

lemma apply_bound (pd : 0 < δ) (ud : δ ≤ 0.001)
    (pz : 0 < z) (uz : z ≤ 0.032)
    (sz : ∑ i ∈ Y, w i = 1+z)
    (pal : Pal G Y w l δ) (len : ∀ i ∈ Y, 1 ≤ l i)
    (ef : f = fun i => 2.635*δ*(l i-1))
    (up : lengthCost Y w l ≤ T) (top : T ≤ 0.523)
    (rate : 2*(1+z)+T ≤ τ*2.635) (ut : τ ≤ 0.96) (slope : τ+4.001*z ≤ 0.988)
    (s : D.total+D.margin Y w f ≤ z) :
    (1-δ)*(z-D.total-D.margin Y w f) ≤
      0.399*z^3+1.31*δ*z^2+0.52*z*(2.635*δ*T) := by
  let k := ∑ i ∈ Y\C, w i
  have sub := h.book.sub
  have nk : 0 ≤ k := sum_nonneg fun i hi => h.pw.nn _ (mem_sdiff.mp hi).1
  have a : k + (∑ i ∈ C, w i) = 1+z := (sum_sdiff sub).trans sz
  have cc : (∑ i ∈ C, w i) = 1+z-k := by linarith only [a]
  have sm := h.small (k:=k) s rfl
  have kz : k ≤ 4.001*z := by linarith only [nk,h.na,h.ne,sm]
  have la (P : Finset V) : ∑ i ∈ P, w i*f i = 2.635*δ*lengthCost P w l := by
    rw [lengthCost,ef,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have pa : E = 2.635*δ*lengthCost C w l := h.paid.symm.trans (la C)
  have bill : (∑ i ∈ Y\C, w i*f i)+E ≤ 2.635*δ*T := by
    rw [← h.paid,sum_sdiff sub,la]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  have ue : E ≤ 0.0014 := by
    have n : 0 ≤ ∑ i ∈ Y\C, w i*f i := sum_nonneg fun i hi => mul_nonneg
      (h.pw.nn i (mem_sdiff.mp hi).1) (h.nf i (mem_sdiff.mp hi).1)
    linarith only [n,bill,mul_le_mul_of_nonneg_left top pd.le,ud]
  obtain ⟨φ,nn,yy,b⟩ := h.aggregate (k:=k) rfl cc pd ud pz uz sm ue ut
    (by linarith only [kz,slope])
  have p := pal.score pd.le h.pw len sub h.book.cl cc
    (show k ≤ 1 by linarith only [kz,uz]) nn yy
    (show 2*(∑ i ∈ Y, w i)+lengthCost Y w l ≤ τ*2.635 by rw [sz]; linarith only [rate,up])
  have ex : (∑ i ∈ Y\C, w i*(τ*φ i*f i)) = τ*(2.635*δ)*extra (Y\C) w l φ := by
    rw [ef,extra,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have lhs : (1-δ)*(k-(∑ i ∈ Y\C, w i*g i)-(∑ i ∈ Y\C, w i*f i)) +
      (∑ i ∈ Y\C, w i*score δ (1+z-k) (holes G C w i) (φ i)) +
      τ*(2.635*δ)*extra (Y\C) w l φ-0.52*z*(∑ i ∈ Y\C, w i*f i) ≤
        ceiling δ z k A E τ := by
    rw [← ex]
    apply le_trans _ b
    unfold k
    simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  unfold ceiling at lhs
  linarith only [p,lhs,congrArg (τ*·) pa,mul_le_mul_of_nonneg_left bill pz.le,
    mul_le_mul_of_nonneg_left h.budget (show 0 ≤ 1-δ by linarith only [ud]),
    mul_le_mul_of_nonneg_right ud h.ne,mul_le_mul_of_nonneg_right ud (sq_nonneg (k-z))]

end Ledger

def fee (A T : ℝ) := 0.401*A+0.046+1.375*T

structure Region (δ z A T : ℝ) : Prop where
  pd : 0 < δ
  ud : δ ≤ 0.001
  pz : 0 < z
  uz : z ≤ 0.032
  nt : 0 ≤ T
  na : 0 ≤ A
  safe : A+1.914*T ≤ 1
  curve : z^2 ≤ δ*(A+0.008)

namespace Region
variable (m : Region δ z A T)
include m

lemma price : (2*(1+z)+T)/2.635 ≤ 0.96 ∧
    (2*(1+z)+T)/2.635+4.001*z ≤ 0.988 := by
  have b : z^2+0.001914*T ≤ 0.001008 := by
    linarith only [m.curve,m.safe,mul_le_mul_of_nonneg_right m.ud m.na,m.ud]
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2.635)]
    linarith only [b,sq_nonneg (z-0.001914)]
  · rw [← le_sub_iff_add_le,div_le_iff₀ (by norm_num : (0:ℝ)<2.635)]
    linarith only [b,sq_nonneg (1000*z-0.957*(2+4.001*2.635))]

lemma ut : T ≤ 0.523 := by linarith only [m.safe,m.na]

lemma rescale {q d : ℝ} (nq : 0 ≤ q) (nd : 0 ≤ d)
    (u : (1-δ)*(z-q-2.635*δ*d) ≤ 0.399*z^3+1.31*δ*z^2+0.52*z*(2.635*δ*T)) :
    z-q ≤ δ*(2.64*d+fee A T*q) := by
  by_cases e : z-q-2.635*δ*d ≤ 0
  · unfold fee
    linarith only [e,mul_nonneg m.pd.le nd,mul_nonneg m.pd.le
      (mul_nonneg (by linarith only [m.na,m.nt] : 0 ≤ 0.401*A+0.046+1.375*T) nq)]
  have v : z-q ≤ δ*(2.635*d+(0.4*A+0.0455+1.372*T)*z) := by
    have pz := m.pz.le
    linarith only [u,mul_le_mul_of_nonneg_right m.ud (le_of_not_ge e),
      mul_le_mul_of_nonneg_left m.curve pz,
      mul_le_mul_of_nonneg_left m.uz (mul_nonneg m.pd.le pz),
      mul_nonneg m.pd.le (mul_nonneg pz m.nt),
      mul_nonneg m.pd.le (mul_nonneg pz m.na),mul_nonneg m.pd.le pz]
  have b : δ*(0.4*A+0.0455+1.372*T) ≤ 0.0012 := by
    linarith only [m.safe,m.ut,m.na,m.nt,m.ud,
      mul_le_mul_of_nonneg_right m.ud m.na,mul_le_mul_of_nonneg_right m.ud m.nt]
  unfold fee
  linarith only [v,mul_le_mul_of_nonneg_right b
    (show 0 ≤ z-q by linarith only [e,mul_nonneg m.pd.le nd]),mul_nonneg m.pd.le nd,
    mul_nonneg m.pd.le nq,mul_nonneg m.pd.le (mul_nonneg m.na nq),
    mul_nonneg m.pd.le (mul_nonneg m.nt nq)]

end Region

lemma empty (G : Web V) (pw : Positive Y w) (δ : ℝ) :
    (Arcs.empty V).Pattern G Y ∅ w δ := by
  refine ⟨Arcs.empty_valid G pw.nn δ,empty_subset _,by simp [Full],
    by simp [Arcs.empty],by simp [Arcs.empty],?_⟩
  intro v _
  simp only [Arcs.empty,sum_empty]
  exact sum_nonneg fun i hi => mul_nonneg (pw.nn _ hi) (sq_nonneg _)

theorem ordinary [Fintype V] (pal : Pal G Y w l δ) (pw : Positive Y w)
    (len : ∀ i ∈ Y, 1 ≤ l i) (pd : 0 < δ) (ud : δ ≤ 0.001)
    (sz : ∑ i ∈ Y, w i = 1+z)
    (up : lengthCost Y w l ≤ T) (nt : 0 ≤ T) (na : 0 ≤ A)
    (safe : A+1.914*T ≤ 1)
    (reg : 0 < z → z ≤ 0.032 ∧ z^2 ≤ δ*(A+0.008)) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W) (C : Finset V),
      D.Pattern G Y C w δ ∧ D.total ≤ max z 0 ∧
      z-D.total ≤ δ*(2.64*D.defect Y w l+fee A T*D.total) := by
  have nf : 0 ≤ fee A T := by unfold fee; positivity
  have nn (W : Type) (D : Arcs V W) (h : D.Valid G Y w δ) :
      0 ≤ δ*(2.64*D.defect Y w l+fee A T*D.total) :=
    mul_nonneg pd.le (add_nonneg (mul_nonneg (by norm_num) (h.defect_nn len))
      (mul_nonneg nf h.total_nn))
  rcases le_or_gt z 0 with e|pz
  · have v := empty G pw δ
    refine ⟨V,inferInstance,Arcs.empty V,∅,v,by simp [Arcs.empty_total],?_⟩
    exact le_trans (by simpa [Arcs.empty_total] using e) (nn V _ v.toValid)
  have m : Region δ z A T := ⟨pd,ud,pz,(reg pz).1,nt,na,safe,(reg pz).2⟩
  let f := fun i => 2.635*δ*(l i-1)
  have nnf : Nonneg Y f := fun i hi => mul_nonneg (by positivity) (sub_nonneg.mpr (len _ hi))
  obtain ⟨C,J,g,A₀,D,b⟩ := Desk.obtain_book G pw nnf (show δ<1 by linarith only [ud])
    (show (0.49998:ℝ)<1/2 by norm_num)
  have h := Arcs.Pattern.of_book b
  rw [max_eq_left pz.le]
  rcases le_total z D.total with q|q
  · obtain ⟨F,v,n,_⟩ := h.thin (by linarith only [ud]) pz q
    exact ⟨_,inferInstance,F,C,v,n.le,(by rw [n]; linarith : z-F.total ≤ 0).trans
      (nn _ _ v.toValid)⟩
  refine ⟨_,inferInstance,D,C,h,q,m.rescale h.total_nn (h.defect_nn len) ?_⟩
  have u : D.margin Y w f = 2.635*δ*D.defect Y w l := by
    rw [Arcs.margin,Arcs.defect,mul_sum]
    exact sum_congr rfl fun i _ => by unfold f; ring
  rw [← u]
  by_cases e : D.total+D.margin Y w f ≤ z
  · have p : Ledger G Y C J w f g δ A₀ (∑ i ∈ C, w i*f i) D := ⟨pw,nnf,b,rfl⟩
    exact p.apply_bound pd ud pz m.uz sz pal len rfl up m.ut
      (div_mul_cancel₀ _ (by norm_num : (2.635:ℝ)≠0)).ge m.price.1 m.price.2 e
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [ud])
    (by linarith only [e])).trans (by positivity)

end Loss

end
end Packet617

end Bounty
