import Rainbow.Outside

/-! Rich pairs and their hitting lists. -/
namespace Rainbow.Routes
open Finset Book Filter
open scoped Classical
variable {V C : Type*} {c : V → V → C} {x y : V} {d : ℕ}

def Rich (c : V → V → C) (d : ℕ) (x y : V) :=
  ∀ F : Finset C, F.card ≤ d → ∃ z, x ≠ z ∧ y ≠ z ∧
    c x z ≠ c y z ∧ c x z ∉ F ∧ c y z ∉ F

theorem flip (h : Rich c d x y) : Rich c d y x := by
  intro F hF
  obtain ⟨z,xz,yz,dif,s,t⟩ := h F hF
  exact ⟨z,yz,xz,dif.symm,t,s⟩

theorem distinct (h : Rich c d x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,_,dif,_⟩ := h ∅ (by simp)
  exact dif rfl

theorem off_rich (c : V → V → C) (S : Finset V) (d : ℕ) :
    Nonempty (Outside c S d (Rich c d)) := by
  have pick (x y : V) : ∃ F : Finset C, F.card ≤ d ∧
      (¬ Rich c d x y → ∀ z, x ≠ z → y ≠ z → c x z = c y z ∨
        c x z ∈ F ∨ c y z ∈ F) := by
    by_cases h : Rich c d x y
    · exact ⟨∅,by simp,fun bad => (bad h).elim⟩
    unfold Rich at h
    push_neg at h
    obtain ⟨F,hF,deny⟩ := h
    refine ⟨F,hF,fun _ z xz yz => ?_⟩
    by_contra! e
    exact e.2.2 (deny z xz yz e.1 e.2.1)
  choose L h using pick
  exact ⟨L,fun x _ y _ => (h x y).1,fun x _ y _ no z _ => (h x y).2 no z⟩

end Rainbow.Routes
