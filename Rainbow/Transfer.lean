import Rainbow.Template

/-!
Pullback to a conflict colouring of one side of a forest partition.
Adapted from Graph.lean, EmbedGraph.lean and SplitOne.lean in
rainbow-cactus-chains at c63e5d4c37aa4b33aa83ae88769b9818a56e77d0.
The proof below treats the closing edge directly, so no orientation
or decomposition of the target is required as input.
-/

open Finset
namespace Rainbow.Tiers
variable {W V C : Type*}

/-- A non-induced rainbow copy. The edge comparison is up to reversal. -/
def Copy (c : V → V → C) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- A simple cycle of length at least three in the indicated vertex set. -/
def HasCycle (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ (l : ℕ) (a : ℕ → W), 3 ≤ l ∧ a l = a 0 ∧ Set.InjOn a ↑(range l) ∧
    ∀ i < l, a i ∈ X ∧ G (a i) (a (i+1))

/-- Both induced parts are forests. Two different vertices in R
with a common neighbour outside R must have distinct labels under
one global assignment using at most p labels on R. -/
def Split [DecidableEq W] (p : ℕ) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ R ⊆ X, ¬ HasCycle G R ∧ ¬ HasCycle G (X \ R) ∧
    ∃ g : W → ℕ, (R.image g).card ≤ p ∧
      ∀ x ∈ X \ R, ∀ y ∈ R, ∀ z ∈ R, G x y → G x z → g y = g z → y = z

variable {G : W → W → Prop} {X R : Finset W} {c : V → V → C} {Y : Finset V}

private theorem part_acyclic {f : W → V}
    (vf : Set.InjOn f ↑X)
    (ef : ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (sub : R ⊆ X) (loc : ∀ x ∈ R, f x ∈ Y)
    (no : ∀ l, 3 ≤ l → ¬ RingIn c Y ∅ l) : ¬ HasCycle G R := by
  rintro ⟨l,a,hl,cl,inj,edges⟩
  have first (i : ℕ) (hi : i ∈ range l) : a i ∈ X := sub (edges i (mem_range.mp hi)).1
  have second (i : ℕ) (hi : i ∈ range l) : a (i+1) ∈ X := by
    have := mem_range.mp hi
    by_cases last : i+1 = l
    · rw [last,cl]
      exact first 0 (mem_range.mpr (by omega))
    exact first _ (mem_range.mpr (by omega))
  have index (k m : ℕ) (hk : k ∈ range l) (hm : m ∈ range l)
      (eq : a k = a (m+1)) : k = m+1 ∨ k = 0 ∧ m+1 = l := by
    have := mem_range.mp hm
    by_cases last : m+1 = l
    · rw [last,cl] at eq
      exact Or.inr ⟨inj hk (mem_range.mpr (by omega)) eq,last⟩
    exact Or.inl (inj hk (mem_range.mpr (by omega)) eq)
  apply no l hl
  refine ⟨fun i => f (a i),congrArg f cl,?_,?_,fun i hi =>
    ⟨loc _ (edges i hi).1,by simp⟩⟩
  · intro i hi j hj eq
    exact inj hi hj (vf (first i hi) (first j hj) eq)
  · intro i hi j hj eq
    rcases ef _ (first i hi) _ (second i hi) (edges i (mem_range.mp hi)).2
      _ (first j hj) _ (second j hj) (edges j (mem_range.mp hj)).2 eq with same|rev
    · exact inj hi hj same.1
    have a1 := index i j hi hj rev.1
    have a2 := index j i hj hi rev.2.symm
    omega

/-- The same host labels work simultaneously at every outside vertex. -/
theorem copy_split [DecidableEq W] [DecidableEq V] [Fintype V] [DecidableEq C]
    {p : ℕ} (h : Template p c) (emb : Copy c X G) : Split p X G := by
  obtain ⟨Y,b,limit,row,yn,zn⟩ := h
  obtain ⟨f,vf,ef⟩ := emb
  let R := X.filter fun x => f x ∈ Y
  have sub : R ⊆ X := filter_subset _ _
  have insideY (x) (hx : x ∈ R) : f x ∈ Y := (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ X \ R) : f x ∉ Y := fun a =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a⟩)
  refine ⟨R,sub,part_acyclic vf ef sub insideY yn,
    part_acyclic vf ef sdiff_subset (fun x hx => mem_sdiff.mpr ⟨mem_univ _,outside x hx⟩)
      zn,b ∘ f,?_,?_⟩
  · apply le_trans _ limit
    apply card_le_card
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem b (insideY x hx)
  intro x hx y hy z hz xy xz label
  have xs := (mem_sdiff.mp hx).1
  have eq := row _ (outside x hx) _ (insideY y hy) _ (insideY z hz) label
  rcases ef x xs y (sub hy) xy x xs z (sub hz) xz eq with same|rev
  · exact same.2
  exact rev.2.trans rev.1

end Rainbow.Tiers
