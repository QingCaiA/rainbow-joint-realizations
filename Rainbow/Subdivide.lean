import Rainbow.Holes
import Rainbow.PackingLaw

/-! Subdivide every labelled edge, retaining distinct vertices for parallel edges. -/
noncomputable section
namespace Rainbow.Routes
open Finset
open scoped Classical
variable {W E A B V C : Type*} {c : V → V → C} {a b : E → W} {d : ℕ}

def Adj (a b : E → W) (u v : W ⊕ E) : Prop :=
  Sum.elim (fun x => Sum.elim (fun _ => False) (fun i => x = a i ∨ x = b i) v)
    (fun i => Sum.elim (fun x => x = a i ∨ x = b i) (fun _ => False) v) u

def End (a b : E → W) (i : E) (x : W) := x = a i ∨ x = b i

theorem subdivided_paths [Fintype W] [Fintype E] (ne : ∀ i, a i ≠ b i) :
    Packets univ (Adj a b) (Sum.inl ∘ a : E → W ⊕ E) (Sum.inl ∘ b) := by
  let H (i : E) (u v : W ⊕ E) := (u = .inl (a i) ∨ u = .inl (b i)) ∧ v = .inr i
  refine ⟨H,?_,?_,fun i => ⟨fun h => ne i (Sum.inl.inj h),
    .inr ⟨.inr i,by simp,by simp,⟨.inl rfl,rfl⟩,⟨.inr rfl,rfl⟩⟩⟩⟩
  · rintro i _ _ ⟨h|h,rfl⟩ <;> subst_vars <;> simp [Adj]
  rintro i j u v ⟨h,rfl⟩ (z|z)
  · exact Sum.inr.inj z.2
  rcases z.1 with z|z <;> cases z

/-- Separate vertex and colour injectivity, for incremental placement. -/
structure Placed (c : V → V → C) (a b : E → W) (f : W → V) (g : E → V)
    (I : Finset E) : Prop where
  fresh : ∀ i ∈ I, ∀ x, g i ≠ f x
  inj : Set.InjOn g ↑I
  unique : ∀ i ∈ I, ∀ j ∈ I, ∀ x y, End a b i x → End a b j y →
    c (f x) (g i) = c (f y) (g j) → i = j ∧ x = y

variable [Fintype W] [Fintype E]

theorem realize_copy {f : W → V} {g : E → V} (sym : ∀ x y, c x y = c y x)
    (inj : Function.Injective f) (pass : Placed c a b f g univ) :
    Graph.Copy c univ (Adj a b) := by
  refine ⟨Sum.elim f g,?_,?_⟩
  · rintro (x|i) _ (y|j) _ h
    · exact congrArg Sum.inl (inj h)
    · exact (pass.fresh j (mem_univ _) x h.symm).elim
    · exact (pass.fresh i (mem_univ _) y h).elim
    exact congrArg Sum.inr (pass.inj (mem_univ _) (mem_univ _) h)
  rintro (x|i) _ (u|v) _ h (y|j) _ (w|z) _ k e <;>
    simp only [Adj,Sum.elim_inl,Sum.elim_inr] at h k e <;> try contradiction
  · obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
    exact .inl ⟨rfl,rfl⟩
  · rw [sym (g j)] at e
    obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
    exact .inr ⟨rfl,rfl⟩
  · rw [sym (g i)] at e
    obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
    exact .inr ⟨rfl,rfl⟩
  rw [sym (g i),sym (g j)] at e
  obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
  exact .inl ⟨rfl,rfl⟩

theorem place_available [Nonempty V] {f : W → V} {Z : V → V → Prop}
    (rich : ∀ i, Available c Z d (f (a i)) (f (b i)))
    (room : Fintype.card W + 3*Fintype.card E ≤ d) (I : Finset E) :
    ∃ g, Placed c a b f g I ∧ ∀ i ∈ I, ∀ x, End a b i x → ¬ Z (f x) (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V,by constructor <;> simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨g,hg,clear⟩ := ih
    let T := univ.image f ∪ I.image g
    let left := I.image (fun j => c (f (a j)) (g j))
    let right := I.image (fun j => c (f (b j)) (g j))
    let F := T.image (c (f (a i))) ∪ (left ∪ right)
    have small : F.card ≤ d := by
      have u : T.card ≤ (univ : Finset W).card + I.card :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
      have z : F.card ≤ T.card + (I.card + I.card) :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le
          ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
      rw [card_univ] at u
      have := card_le_univ I
      omega
    obtain ⟨v,_,_,az,bz,diff,l,r⟩ := rich i F small
    have new : v ∉ T := fun h => l (mem_union_left _ (mem_image_of_mem _ h))
    have avoid (x : W) (hx : End a b i x) : c (f x) v ∉ F := by
      rcases hx with rfl|rfl
      · exact l
      exact r
    have old (j : E) (hj : j ∈ I) (x : W) (hx : End a b j x) : c (f x) (g j) ∈ F := by
      apply mem_union_right
      rcases hx with rfl|rfl
      · exact mem_union_left _ (mem_image_of_mem (fun j => c (f (a j)) (g j)) hj)
      exact mem_union_right _ (mem_image_of_mem (fun j => c (f (b j)) (g j)) hj)
    let h := Function.update g i v
    have at_i : h i = v := Function.update_self ..
    have eq (j : E) (hj : j ∈ I) : h j = g j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have out (j : E) (hj : j ∈ I) : v ≠ g j :=
      fun e => new (mem_union_right _ (mem_image.mpr ⟨j,hj,e.symm⟩))
    have pass : ∀ j ∈ insert i I, ∀ x, End a b j x → ¬ Z (f x) (h j) := by
      intro j hj x u
      rcases mem_insert.mp hj with rfl|hj
      · rw [at_i]
        rcases u with rfl|rfl
        · exact az
        exact bz
      rw [eq j hj]
      exact clear j hj x u
    refine ⟨h,⟨?_,?_,?_⟩,pass⟩
    · intro j hj x
      rcases mem_insert.mp hj with rfl|hj
      · rw [at_i]
        exact fun e => new (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,e.symm⟩))
      rw [eq j hj]
      exact hg.fresh j hj x
    · intro j hj0 k hk0 e
      rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
      · rfl
      · rw [at_i,eq k hk] at e
        exact (out _ hk e).elim
      · rw [at_i,eq j hj] at e
        exact (out _ hj e.symm).elim
      rw [eq j hj,eq k hk] at e
      exact hg.inj hj hk e
    intro j hj0 k hk0 x y hx hy e
    rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
    · rw [at_i] at e
      refine ⟨rfl,?_⟩
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · rfl
      · exact (diff e).elim
      · exact (diff e.symm).elim
      rfl
    · rw [at_i,eq k hk] at e
      exact (avoid x hx (e.symm ▸ old k hk y hy)).elim
    · rw [at_i,eq j hj] at e
      exact (avoid y hy (e ▸ old j hj x hx)).elim
    rw [eq j hj,eq k hk] at e
    exact hg.unique j hj k hk x y hx hy e
end Rainbow.Routes
