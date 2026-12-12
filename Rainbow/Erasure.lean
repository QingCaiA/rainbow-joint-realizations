import Rainbow.Estimate

/-! Deletion of candidate pairs before choosing the endpoints. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t p a h : ℕ} {x y v w z : V}
  {R : V → V → Prop}


variable {D : V → V → Prop}

def volume (S : Finset V) (D : V → V → Prop) := ∑ x ∈ S, count S (D x)

/-- Columns first. The forbidden ordered pairs run from rows to columns. -/
def Block (R : V → V → Prop) (S : Finset V) (p t : ℕ) :=
  ∃ I ⊆ S, I.card = p ∧ ∃ J ⊆ S, J.card = t ∧ Disjoint I J ∧
    ∀ i ∈ I, ∀ j ∈ J, R j i

theorem narrow_of_failure (diag : ∀ x, ¬ R x x) (no : ¬ Block R S p t) :
    Narrow R S S p t := by
  intro I sub hi
  by_contra! many
  obtain ⟨J,sj,hj⟩ := exists_subset_card_eq many.le
  exact no ⟨I,sub,hi,J,fun _ k => (mem_sel.mp (sj k)).1,hj,
    disjoint_left.mpr fun x u v => diag x ((mem_sel.mp (sj v)).2 x u),
    fun i u _ v => (mem_sel.mp (sj v)).2 i u⟩

def price (q p t : ℕ) := (8*width q)^p*t

/-- A one-sided moment, after erasures. -/
theorem control_after (bad : Narrow (fun x y => R x y ∧ ¬ D x y) S S p t)
    (big : 4*p ≤ b) (pos : 0 < b) :
    Control R S q b (price q p t) (fun x => 2*count S (D x)) := by
  intro T sub a ab hi
  let E (x y : V) := R x y ∧ ¬ D x y
  let U := sel S (fun x => 2*count S (D x) ≤ a ∧ a < count T (R x))
  have st (x : V) (hx : x ∈ U) : a^p ≤ 4^p * (count T (E x)-p)^p := by
    rw [← mul_pow]
    obtain ⟨_,u,v⟩ := mem_sel.mp hx
    have bound : count T (R x) ≤ count T (E x) + count S (D x) := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro y hy
      obtain ⟨ty,r⟩ := mem_sel.mp hy
      by_cases h : D x y
      · exact mem_union_right _ (mem_sel.mpr ⟨sub ty,h⟩)
      exact mem_union_left _ (mem_sel.mpr ⟨ty,r,h⟩)
    exact Nat.pow_le_pow_left (by omega) _
  have u := below U _ st
  rw [← mul_sum] at u
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pos.trans_le ab) p)
  apply u.trans
  have su : U ⊆ S := fun _ k => (mem_sel.mp k).1
  have test : Narrow E S T p t := fun I hI => bad I (hI.trans sub)
  calc
    _ ≤ 4^p * (T.card^p*t) := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset su).trans (moment test))
    _ ≤ 4^p * ((2*width q*a)^p*t) := by gcongr
    _ = _ := by unfold price; rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_assoc]; ring

/-- With no target graph, no fixed exponent, and no symmetry assumption on R or D. -/
theorem force_block [Fintype C] (H : Caps c S B b A) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (big : 4*p ≤ b) (few : price q p t ≤ b) (fit : price q p t*S.card ≤ b^2)
    (excess : factor q*b^2 < mass c S B) (loss : 2*volume S D ≤ b^2) :
    Block (fun x y => R x y ∧ ¬ D x y) S p t := by
  by_contra no
  have h := narrow_of_failure (fun x z => diag x z.1) no
  exact not_le_of_gt excess (bounded_mass H P diag (control_after h big H.pos)
    (by rw [← mul_sum]; exact loss) few fit cap size room)

end Rainbow.Routes
