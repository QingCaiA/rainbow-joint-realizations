import Rainbow.Subdivide
import Rainbow.Forcing
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace Rainbow.Routes
open Finset Filter
open scoped Classical

variable {A B E V C : Type*} [Fintype A] [Fintype B] [Fintype E]
    {c : V → V → C} {d : ℕ}

/-- Arbitrary edge maps. Equal pairs give parallel edges before subdivision. -/
abbrev Sub (a : E → A) (b : E → B) :=
  Adj (Sum.inl ∘ a : E → A ⊕ B) (Sum.inr ∘ b)

noncomputable def cost (A B E : Type*) [Fintype A] [Fintype B] [Fintype E] :=
  Fintype.card A + Fintype.card B + 3*Fintype.card E

def Routed (c : V → V → C) (Z D : V → V → Prop) (a : E → A) (b : E → B) :=
  ∃ (f : A ⊕ B → V) (g : E → V), Function.Injective f ∧
    Placed c (Sum.inl ∘ a) (Sum.inr ∘ b) f g univ ∧
    (∀ x y, ¬ D (f (.inr y)) (f (.inl x))) ∧
    ∀ i, ¬ Z (f (.inl (a i))) (g i) ∧ ¬ Z (f (.inr (b i))) (g i)

theorem routed_copy {Z D : V → V → Prop} {a : E → A} {b : E → B}
    (sym : ∀ x y, c x y = c y x) (pass : Routed c Z D a b) :
    Graph.Copy c univ (Sub a b) := by
  obtain ⟨_,_,inj,good,_⟩ := pass
  exact realize_copy sym inj good

theorem from_block [Nonempty V] {S : Finset V} {p t : ℕ} {Z D : V → V → Prop}
    (grid : Block (fun x y => Available c Z d x y ∧ ¬ D x y) S p t)
    (a : E → A) (b : E → B) (left : Fintype.card A ≤ p) (right : Fintype.card B ≤ t)
    (size : cost A B E ≤ d) : Routed c Z D a b := by
  classical
  obtain ⟨I,_,hi,J,_,hj,dis,rich⟩ := grid
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := ↥I) (by simpa [hi])
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := ↥J) (by simpa [hj])
  let h : A ⊕ B → V := Sum.elim (fun x => (f x).val) (fun y => (g y).val)
  have inj : Function.Injective h := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (f.injective (Subtype.ext e))
    · exact (disjoint_left.mp dis (f x).property
        (show (f x).val ∈ J from (show (f x).val = (g y).val from e).symm ▸ (g y).property)).elim
    · exact (disjoint_left.mp dis (f y).property
        (show (f y).val ∈ J from (show (g x).val = (f y).val from e) ▸ (g x).property)).elim
    exact congrArg Sum.inr (g.injective (Subtype.ext e))
  let l : E → A ⊕ B := Sum.inl ∘ a
  let r : E → A ⊕ B := Sum.inr ∘ b
  have av (i : E) : Available c Z d (h (l i)) (h (r i)) := by
    intro F u
    obtain ⟨z,yz,xz,y,x,ne,v,w⟩ :=
      (rich _ (f (a i)).property _ (g (b i)).property).1 F u
    exact ⟨z,xz,yz,x,y,ne.symm,w,v⟩
  obtain ⟨m,pass,clean⟩ := place_available av (by simpa [cost] using size) univ
  exact ⟨h,m,inj,pass,fun x y => (rich _ (f x).property _ (g y).property).2,
    fun i => ⟨clean i (mem_univ _) _ (.inl rfl),clean i (mem_univ _) _ (.inr rfl)⟩⟩

/-- One vector for all maps of the indicated sizes and both kinds of damage. -/
theorem subdivision_budget (p t d : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / divisor d⌋₊
    ∃ (u : ℕ) (w : Fin k → ℕ), k ≤ 8*ratio d*u ∧
      (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ Z D : Fin n → Fin n → Prop, (∀ x y, Z x y ↔ Z y x) →
      volume univ Z ≤ 2*(n^2/k+1) → 2*volume univ D ≤ u^2 →
      ∀ (a : E → A) (b : E → B), Fintype.card A ≤ p → Fintype.card B ≤ t →
        cost A B E ≤ d → Routed c Z D a b := by
  filter_upwards [robust_budget d p t] with k hk
  obtain ⟨u,w,hn,_,rel,ws,ok,all⟩ := hk
  haveI : Nonempty (Fin ⌊cubeScale k / divisor d⌋₊) := ⟨⟨0,hn⟩⟩
  exact ⟨u,w,rel,ws,ok,fun c hc Z D sym cut loss =>
    from_block (all c hc Z D sym cut loss)⟩

def Middle {W : Type*} [Fintype W] (G : W → W → Prop) :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal univ G k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k

theorem middle_of_obstruction (a : E → A) (b : E → B)
    {I : Type*} {x y : I → (A ⊕ B) ⊕ E}
    (paths : Packets univ (Sub a b) x y) (no : ¬ Slots x y) :
    Middle (Sub a b) := by
  classical
  let L := divisor (cost A B E)
  have hL : 0 < L := divisor_pos _
  have h := subdivision_budget (A := A) (B := B) (E := E)
    (Fintype.card A) (Fintype.card B) (cost A B E)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k low hk
  have up := obstruction paths no hk
  have ex : ∃ N, Graph.Universal univ (Sub a b) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
    apply (Nat.floor_lt (by positivity)).mp
    by_contra! le
    obtain ⟨_,w,_,ws,_,hit⟩ := low
    obtain ⟨c,sc,m,nc⟩ := Nat.find_spec ex _ le w ws
    exact nc (routed_copy sc (hit c ⟨sc,m⟩ (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => Iff.rfl) (by simp [volume,Book.count,Book.sel])
      (by simp [volume,Book.count,Book.sel]) a b le_rfl le_rfl le_rfl))
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  linarith only [hn,h',big]

theorem middle (a : E → A) (b : E → B)
    {U : Finset (A ⊕ B)} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, Sum.inl (a i) ∈ U ∧ Sum.inr (b i) ∈ U)
    (busy : 2*U.card ≤ I.card) : Middle (Sub a b) := by
  let l : E → A ⊕ B := Sum.inl ∘ a
  let r : E → A ⊕ B := Sum.inr ∘ b
  have ne : ∀ i, l i ≠ r i := fun _ h => by cases h
  apply middle_of_obstruction a b (subdivided_paths ne)
  intro sl
  let f : A ⊕ B → (A ⊕ B) ⊕ E := Sum.inl
  have bd := capacity sl (fun i eq => ne i (Sum.inl.inj eq)) (pos.image f) I
    (fun i hi => ⟨mem_image_of_mem f (inside i hi).1,mem_image_of_mem f (inside i hi).2⟩)
  rw [card_image_of_injective _ (show Function.Injective f from fun _ _ e => Sum.inl.inj e)] at bd
  omega

theorem many_edges (a : E → A) (b : E → B)
    (pos : 0 < Fintype.card A + Fintype.card B)
    (busy : 2*(Fintype.card A + Fintype.card B) ≤ Fintype.card E) :
    Middle (Sub a b) :=
  middle a b (U := univ) (card_pos.mp (by simpa using pos)) univ
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (by simpa)

abbrev Complete (s t : ℕ) := Sub (Prod.fst : Fin s × Fin t → Fin s) Prod.snd

theorem complete_order (s t : ℕ) (pos : 0 < s+t) (busy : 2*(s+t) ≤ s*t) :
    Middle (Complete s t) := by
  apply many_edges
  · simpa using pos
  simpa using busy

theorem both_large (s t : ℕ) (hs : 4 ≤ s) (ht : 4 ≤ t) :
    Middle (Complete s t) := by
  apply complete_order s t (by omega)
  have a := Nat.mul_le_mul_left s ht
  have b := Nat.mul_le_mul_right t hs
  linarith

end Rainbow.Routes
