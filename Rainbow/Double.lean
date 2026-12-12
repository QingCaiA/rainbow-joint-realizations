import Rainbow.Triple

/-! Computing the local test before subdivision, with weights for all
parallel edges, and projecting it to ordinary chromatic obstructions. -/
namespace Rainbow.Joint
open Finset Routes
open scoped Classical
variable {W E : Type*} {a b : E → W}

/-- A single order and a single partition, with parallel edges counted. -/
def Layered (a b : E → W) : Prop :=
  ∃ (s : W → Bool) (r : W → ℕ), ∀ (x : W) (I : Finset E),
    (∀ i ∈ I, ∃ y, x ≠ y ∧ s x = s y ∧ r x ≤ r y ∧ Parallel a b i x y) →
    I.card ≤ (if s x then 2 else 1)

def ColourableAt (a b : E → W) (m p : ℕ) : Prop :=
  ∃ f : W → ℕ, (∀ x, f x < p) ∧
    ∀ x y, x ≠ y → Multiplicity a b m x y → f x ≠ f y

private lemma at_ends {i : E} {x y : W} (ne : x ≠ y) :
    Parallel a b i x y ↔ Adj a b (.inr i) (.inl x) ∧ Adj a b (.inr i) (.inl y) := by
  constructor
  · rintro (h|h) <;> simp [Adj,h]
  rintro ⟨(u|u),(v|v)⟩
  · exact (ne (u.trans v.symm)).elim
  · exact .inl ⟨u.symm,v.symm⟩
  · exact .inr ⟨v.symm,u.symm⟩
  exact (ne (u.trans v.symm)).elim

private lemma unique_end {i : E} {x y z : W} (ne : x ≠ y)
    (h : Parallel a b i x y) (k : Parallel a b i x z) : y = z := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases k with ⟨k₁,k₂⟩|⟨k₁,k₂⟩
  · exact h₂.symm.trans k₂
  · exact (ne (k₂.symm.trans h₂)).elim
  · exact (ne (k₁.symm.trans h₁)).elim
  exact h₁.symm.trans k₁

variable [Fintype W] [Fintype E]

/-- Even the reverse implication holds for the tests themselves.
Every midpoint has degree at most two, so can be placed on the true side. -/
theorem local_iff_layered : Local univ (Adj a b) ↔ Layered a b := by
  constructor
  · rintro ⟨s,r,lim⟩
    refine ⟨fun x => s (.inl x),fun x => r (.inl x),?_⟩
    intro x I edges
    have h := lim (.inl x) (mem_univ _) (I.image Sum.inr) (subset_univ _) (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨y,ne,eq,le,p⟩ := edges i hi
      obtain ⟨u,v⟩ := (at_ends ne).mp p
      exact ⟨u,.inl y,mem_univ _,fun e => ne (Sum.inl.inj e.symm),eq,le,v⟩)
    rwa [card_image_of_injective _ Sum.inr_injective] at h
  rintro ⟨s,r,lim⟩
  refine ⟨Sum.elim s (fun _ => true),Sum.elim r (fun _ => 0),?_⟩
  rintro (x|i) _ Z _ good
  · let I := univ.filter fun i : E => Sum.inr i ∈ Z
    have sub : Z ⊆ I.image Sum.inr := by
      rintro (y|i) hz
      · exact (good _ hz).1.elim
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩)
    refine (card_le_card sub).trans (card_image_le.trans (lim x I ?_))
    intro i hi
    obtain ⟨u,(y|j),_,ne,eq,le,v⟩ := good _ (mem_filter.mp hi).2
    · have xy : x ≠ y := fun e => ne (congrArg Sum.inl e.symm)
      exact ⟨y,xy,eq,le,(at_ends xy).mpr ⟨u,v⟩⟩
    exact v.elim
  have sub : Z ⊆ ({.inl (a i),.inl (b i)} : Finset (W ⊕ E)) := by
    rintro (x|j) hz
    · rcases (good _ hz).1 with h|h <;> simp [h]
    exact (good _ hz).1.elim
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem layered_obstruction (bad : ¬ Layered a b) : Linear8 univ (Adj a b) :=
  linear_base (fun h => bad (local_iff_layered.mp h))

omit [Fintype W] [Fintype E] in
private lemma project_weight {m d : ℕ} {x : W} {U : Finset W}
    (ne : ∀ y ∈ U, x ≠ y) (edges : ∀ y ∈ U, Multiplicity a b m x y)
    (lim : ∀ I : Finset E, (∀ i ∈ I, ∃ y ∈ U, Parallel a b i x y) → I.card ≤ d) :
    U.card*m ≤ d := by
  choose! I size good using edges
  have dis : Set.PairwiseDisjoint (↑U : Set W) I := by
    intro y hy z hz yz
    exact disjoint_left.mpr fun i hi hj =>
      yz (unique_end (ne y hy) (good y hy i hi) (good z hz i hj))
  have upper := lim (U.biUnion I) (by
    intro i hi
    obtain ⟨y,hy,mem⟩ := mem_biUnion.mp hi
    exact ⟨y,hy,good y hy i mem⟩)
  rw [card_biUnion dis] at upper
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum size).trans upper

/- Greedy deletion as in Barrier.paint_conflict, applied to indexed
multiplicities rather than to the unweighted conflict relation. -/
omit [Fintype W] [Fintype E] in
private lemma paint_side {m d p : ℕ} {r : W → ℕ} {T : Finset W}
    (budget : d < p*m)
    (lim : ∀ x ∈ T, ∀ I : Finset E,
      (∀ i ∈ I, ∃ y ∈ T, x ≠ y ∧ r x ≤ r y ∧ Parallel a b i x y) → I.card ≤ d) :
    ∃ f : W → ℕ, (∀ x ∈ T, f x < p) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Multiplicity a b m x y → f x ≠ f y := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|nt
    · exact ⟨fun _ => 0,by simp [e]⟩
    obtain ⟨x,hx,lo⟩ := exists_min_image T r nt
    let U := T.filter fun y => x ≠ y ∧ Multiplicity a b m x y
    have wt : U.card*m ≤ d := by
      apply project_weight (a:=a) (b:=b) (x:=x)
        (fun _ hy => (mem_filter.mp hy).2.1) (fun _ hy => (mem_filter.mp hy).2.2)
      intro I hI
      apply lim x hx I
      intro i hi
      obtain ⟨y,hy,e⟩ := hI i hi
      obtain ⟨yt,ne,_⟩ := mem_filter.mp hy
      exact ⟨y,yt,ne,lo y yt,e⟩
    have few : U.card < p := lt_of_not_ge fun h =>
      (not_le_of_gt budget) ((Nat.mul_le_mul_right m h).trans wt)
    obtain ⟨g,b,proper⟩ := ih (T.erase x) (erase_ssubset hx) (by
      intro v hv I hi
      apply lim v (mem_erase.mp hv).2 I
      intro i h
      obtain ⟨y,hy,yes⟩ := hi i h
      exact ⟨y,(mem_erase.mp hy).2,yes⟩)
    obtain ⟨i,hi,out⟩ := not_subset.mp
      (show ¬ range p ⊆ U.image g from fun h => by
        have ht := (card_le_card h).trans_lt (card_image_le.trans_lt few)
        rw [card_range] at ht
        exact lt_irrefl _ ht)
    refine ⟨fun y => if y = x then i else g y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact mem_range.mp hi
      exact b _ (mem_erase.mpr ⟨by assumption,hy⟩)
    intro y hy z hz yz mult
    by_cases yx : y = x
    · subst y
      simp only [if_pos rfl,if_neg yz.symm]
      exact fun e => out (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,yz,mult⟩,e.symm⟩)
    by_cases zx : z = x
    · subst z
      simp only [if_pos rfl,if_neg yx]
      exact fun e => out (mem_image.mpr
        ⟨y,mem_filter.mpr ⟨hy,yz.symm,reverse_multiple mult⟩,e⟩)
    simp only [if_neg zx,if_neg yx]
    exact proper _ (mem_erase.mpr ⟨yx,hy⟩) _ (mem_erase.mpr ⟨zx,hz⟩) yz mult

omit [Fintype E] in
theorem layered_colourable (h : Layered a b) {m p q : ℕ}
    (left : 1 < p*m) (right : 2 < q*m) : ColourableAt a b m (p+q) := by
  obtain ⟨s,r,lim⟩ := h
  let side (i : Bool) := univ.filter fun x => s x = i
  have in_side (x) : x ∈ side (s x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have bound (i : Bool) (x) (hx : x ∈ side i) (I : Finset E)
      (hi : ∀ j ∈ I, ∃ y ∈ side i, x ≠ y ∧ r x ≤ r y ∧ Parallel a b j x y) :
      I.card ≤ (if i then 2 else 1) := by
    have u := lim x I (by
      intro j hj
      obtain ⟨y,hy,ne,rest⟩ := hi j hj
      exact ⟨y,ne,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,rest⟩)
    rwa [(mem_filter.mp hx).2] at u
  obtain ⟨f,fb,fc⟩ := paint_side (r:=r) left (bound false)
  obtain ⟨g,gb,gc⟩ := paint_side (r:=r) right (bound true)
  refine ⟨fun x => if s x then p + g x else f x,?_,?_⟩
  · intro x
    have hx := in_side x
    cases e : s x <;> rw [e] at hx <;> simp only [e,Bool.false_eq_true,if_false,if_true]
    · exact (fb _ hx).trans_le (Nat.le_add_right ..)
    exact Nat.add_lt_add_left (gb _ hx) _
  intro x y ne mult
  have hx := in_side x
  have hy := in_side y
  cases e : s x <;> cases v : s y <;> rw [e] at hx <;> rw [v] at hy <;>
    simp only [e,v,Bool.false_eq_true,if_false,if_true]
  · exact fc _ hx _ hy ne mult
  · have := fb _ hx; omega
  · have := fb _ hy; omega
  exact fun eq => gc _ hx _ hy ne mult (Nat.add_left_cancel eq)

theorem chromatic_test (h : Local univ (Adj a b)) :
    ColourableAt a b 1 5 ∧ ColourableAt a b 2 3 ∧ ColourableAt a b 3 2 := by
  have lay := local_iff_layered.mp h
  exact ⟨layered_colourable lay (p:=2) (q:=3) (by decide) (by decide),
    layered_colourable lay (p:=1) (q:=2) (by decide) (by decide),
    layered_colourable lay (p:=1) (q:=1) (by decide) (by decide)⟩

theorem chromatic_obstruction
    (bad : ¬ ColourableAt a b 1 5 ∨ ¬ ColourableAt a b 2 3 ∨ ¬ ColourableAt a b 3 2) :
    Linear8 univ (Adj a b) := by
  apply linear_base
  intro loc
  obtain ⟨one,two,three⟩ := chromatic_test loc
  exact bad.elim (fun f => f one) fun h => h.elim (fun f => f two) (fun f => f three)

omit [Fintype W] [Fintype E] in
private lemma clique_bad {m p : ℕ} {T : Finset W} (big : p < T.card)
    (full : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Multiplicity a b m x y) :
    ¬ ColourableAt a b m p := by
  rintro ⟨f,lim,ok⟩
  have inj : Set.InjOn f ↑T := by
    intro x hx y hy eq
    exact Classical.byContradiction fun ne => ok x y ne (full x hx y hy ne) eq
  have sub : T.image f ⊆ range p := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lim x)
  have bd := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at bd
  exact (not_le_of_gt big) bd

theorem six_clique {T : Finset W} (big : 6 ≤ T.card)
    (full : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ i, Parallel a b i x y) :
    Linear8 univ (Adj a b) := by
  apply chromatic_obstruction
  left
  apply clique_bad big
  intro x hx y hy ne
  obtain ⟨i,h⟩ := full x hx y hy ne
  exact ⟨{i},by simp,fun j hj => (mem_singleton.mp hj).symm ▸ h⟩

theorem double_clique {T : Finset W} (big : 4 ≤ T.card)
    (full : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Multiplicity a b 2 x y) :
    Linear8 univ (Adj a b) :=
  chromatic_obstruction (.inr (.inl (clique_bad big full)))

end Rainbow.Joint
