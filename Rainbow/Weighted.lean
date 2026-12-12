import Rainbow.Crossing

/-! A weighted bound for a family of sets with the cross alternative. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t p a h : ℕ} {x y v w z : V}
  {R : V → V → Prop}


theorem weighted_cover {I : Type*} (U : Finset I) (w : I → ℕ) (F : I → I → Prop)
    (total : ∀ x ∈ U, ∀ y ∈ U, F x y ∨ F y x)
    (bound : ∀ x ∈ U, ∑ y ∈ sel U (F x), w y ≤ h) :
    ∑ x ∈ U, w x ≤ 2*h := by
  let g (x y : I) := if F x y then w x * w y else 0
  have cost : (∑ x ∈ U, ∑ y ∈ U, g x y) ≤ (∑ x ∈ U, w x)*h := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    have u := Nat.mul_le_mul_left (w x) (bound x hx)
    rw [mul_sum,sel,sum_filter] at u
    exact u
  have pairs : (∑ x ∈ U, w x)*(∑ x ∈ U, w x) ≤
      ∑ x ∈ U, ∑ y ∈ U, (g x y + g y x) := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rcases total x hx y hy with k|k
    · exact (show w x * w y ≤ g x y by simp [g,k]).trans (Nat.le_add_right ..)
    exact (show w x * w y ≤ g y x by simp [g,k,mul_comm]).trans (Nat.le_add_left ..)
  simp only [sum_add_distrib] at pairs
  rw [sum_comm (f := fun x y => g y x)] at pairs
  by_cases e : ∑ x ∈ U, w x = 0
  · rw [e]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  linarith only [pairs,cost]

/-- Only the weight of rows missing few members of the OTHER small neighbourhood matters. -/
theorem weighted_tail [Fintype C] (H : Caps c S B b A) (P : Outside c S q R)
    (U : Finset V) (sub : U ⊆ S) (w : V → ℕ)
    (bound : ∀ x ∈ U, ∑ y ∈ sel U
      (fun y => (nbr c S B x \ sel S (R y)).card ≤ width q*b), w y ≤ h) :
    ∑ y ∈ U, w y ≤ 2*h :=
  weighted_cover U w _ (fun _ hx _ hy => alternative H P (sub hx) (sub hy)) bound

end Rainbow.Routes
