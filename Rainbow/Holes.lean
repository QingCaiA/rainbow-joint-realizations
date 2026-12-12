import Rainbow.Erasure
import Rainbow.Rich
import Mathlib.Data.Fintype.Option

/-! Host-edge damage and auxiliary-pair damage are different operations. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t p a h : ℕ} {x y v w z : V}
  {R : V → V → Prop}


variable {D Z : V → V → Prop}

/-- Z marks unusable host edges. -/
def masked (c : V → V → C) (Z : V → V → Prop) (x y : V) : Option C :=
  if Z x y then none else some (c x y)

def Available (c : V → V → C) (Z : V → V → Prop) (q : ℕ) (x y : V) :=
  ∀ F : Finset C, F.card ≤ q → ∃ z, x ≠ z ∧ y ≠ z ∧
    ¬ Z x z ∧ ¬ Z y z ∧ c x z ≠ c y z ∧ c x z ∉ F ∧ c y z ∉ F

theorem survives (rich : Rich (masked c Z) (q+1) x y) : Available c Z q x y := by
  intro F hf
  let G := insert none (F.image (some : C → Option C))
  have hg : G.card ≤ q+1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans hf) _)
  obtain ⟨z,hx,hy,ne,i,j⟩ := rich G hg
  have u : ¬ Z x z := fun h => i (by simp [masked,h,G])
  have v : ¬ Z y z := fun h => j (by simp [masked,h,G])
  simp only [masked,if_neg u,if_neg v] at ne i j
  exact ⟨z,hx,hy,u,v,fun e => ne (congrArg some e),
    fun h => i (mem_insert_of_mem (mem_image_of_mem _ h)),
    fun h => j (mem_insert_of_mem (mem_image_of_mem _ h))⟩

theorem masked_caps (H : Caps c S B b A) (sym : ∀ x y, Z x y ↔ Z y x)
    (cut : volume S Z ≤ 2*A) :
    Caps (masked c Z) S (B.image some) b A := by
  have normal (i : C) : mass (masked c Z) S {some i} ≤ mass c S {i} := by
    apply card_le_card
    rintro ⟨x,y⟩ e
    obtain ⟨u,v,ne,col⟩ := mem_pairs.mp e
    by_cases h : Z x y
    · simp [masked,h] at col
    exact mem_pairs.mpr ⟨u,v,ne,by simpa [masked,h] using col⟩
  refine ⟨?_,H.pos,H.sq,?_,?_⟩
  · intro x y
    unfold masked
    simp only [sym x y,H.sym x y]
  · rintro (_|i)
    · rw [mass_rows]
      apply le_trans _ cut
      refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
      obtain ⟨v,_,k⟩ := mem_nbr.mp hy
      exact mem_sel.mpr ⟨v,by by_contra h; simp [masked,h] at k⟩
    exact (normal i).trans (H.all i)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (normal j).trans (H.small j hj)

theorem masked_loss (c : V → V → C) (Z : V → V → Prop) (S : Finset V) (B : Finset C) :
    mass c S B ≤ mass (masked c Z) S (B.image some) + volume S Z := by
  rw [mass_rows,mass_rows,volume,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨v,ne,k⟩ := mem_nbr.mp hy
  by_cases h : Z x y
  · exact mem_union_right _ (mem_sel.mpr ⟨v,h⟩)
  exact mem_union_left _ (mem_nbr.mpr ⟨v,ne,by rw [masked,if_neg h]; exact mem_image_of_mem _ k⟩)

def Robust (c : V → V → C) (S : Finset V) (q p t b A : ℕ) :=
  ∀ Z D : V → V → Prop, (∀ x y, Z x y ↔ Z y x) → volume S Z ≤ 2*A →
    2*volume S D ≤ b^2 → Block (fun x y => Available c Z q x y ∧ ¬ D x y) S p t

theorem resilient [Fintype C] (H : Caps c S B b A)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (big : 4*p ≤ b) (few : price (q+1) p t ≤ b) (fit : price (q+1) p t*S.card ≤ b^2)
    (excess : factor (q+1)*b^2 + 2*A < mass c S B) : Robust c S q p t b A := by
  intro Z D sym cut loss
  obtain ⟨P⟩ := off_rich (masked c Z) S (q+1)
  have h := masked_loss c Z S B
  obtain ⟨I,si,hi,J,sj,hj,dis,e⟩ := force_block (masked_caps H sym cut) P
    (fun _ z => distinct z rfl) cap size room big few fit (by omega) loss
  exact ⟨I,si,hi,J,sj,hj,dis,fun i u j v => ⟨survives (e i u j v).1,(e i u j v).2⟩⟩

end Rainbow.Routes
