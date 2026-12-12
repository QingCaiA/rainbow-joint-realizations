import Rainbow.Weighted

/-! Nonuniform row losses. No symmetry of the relation is used. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t p a h : ℕ} {x y v w z : V}
  {R : V → V → Prop}


variable {d : V → ℕ}

/-- At scale a ignore rows with allowance above a. -/
def Control (R : V → V → Prop) (S : Finset V) (q b h : ℕ) (d : V → ℕ) :=
  ∀ T ⊆ S, ∀ a ≥ b, T.card ≤ 2*width q*a →
    count S (fun x => d x ≤ a ∧ a < count T (R x)) ≤ h

theorem allowance_count (ctrl : Control R S q b h d) (budget : ∑ x ∈ S, d x ≤ b^2)
    (sub : T ⊆ S) (pos : 0 < b) (ab : b ≤ a) (hi : T.card ≤ 2*width q*a) :
    count S (fun x => a < count T (R x)) ≤ h + b := by
  let U := sel S (fun x => a < d x)
  have su : U ⊆ S := fun _ hx => (mem_sel.mp hx).1
  have low : U.card*b ≤ ∑ x ∈ U, d x :=
    below U _ fun _ hx => ab.trans (mem_sel.mp hx).2.le
  have paid : U.card ≤ b :=
    Nat.le_of_mul_le_mul_right (low.trans ((sum_le_sum_of_subset su).trans
      (budget.trans_eq (sq b)))) pos
  apply le_trans _ (Nat.add_le_add (ctrl T sub a ab hi) paid)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨sx,hx⟩ := mem_sel.mp hx
  rcases le_or_gt (d x) a with u|u
  · exact mem_union_left _ (mem_sel.mpr ⟨sx,u,hx⟩)
  exact mem_union_right _ (mem_sel.mpr ⟨sx,u⟩)

def credit (S : Finset V) (q : ℕ) (d : V → ℕ) (u : ℕ) :=
  ∑ x ∈ S, min u (2*width q*d x)

theorem credit_step (S : Finset V) (q : ℕ) (d : V → ℕ) {u v w : ℕ}
    (parts : v+w = u) (hi : u ≤ 2*width q*a) :
    credit S q d v + (∑ x ∈ S, if a < d x then w else 0) ≤ credit S q d u := by
  unfold credit
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases r : a < d x
  · have := hi.trans (Nat.mul_le_mul_left _ r.le)
    rw [if_pos r]
    omega
  rw [if_neg r]
  omega

variable [Fintype C]

theorem band (H : Caps c S B b A) (P : Outside c S q R) (ctrl : Control R S q b h d)
    (ab : b ≤ a) :
    count S (fun x => d x ≤ a ∧ 2*width q*a < (nbr c S B x).card) ≤ 2*h := by
  let U := sel S (fun x => d x ≤ a ∧ 2*width q*a < (nbr c S B x).card)
  have su : U ⊆ S := fun _ hu => (mem_sel.mp hu).1
  suffices u : ∑ _ ∈ U, (1:ℕ) ≤ 2*h by simpa [count,U] using u
  refine weighted_tail H P U su (fun _ => 1) fun x hx => ?_
  rw [sum_const,smul_eq_mul,mul_one]
  obtain ⟨T,ts,et⟩ := exists_subset_card_eq (mem_sel.mp hx).2.2.le
  have sub : T ⊆ S := fun _ hz => (mem_nbr.mp (ts hz)).1
  apply le_trans _ (ctrl T sub a ab et.le)
  apply card_le_card
  intro y hy
  obtain ⟨uy,small⟩ := mem_sel.mp hy
  refine mem_sel.mpr ⟨su uy,(mem_sel.mp uy).2.1,?_⟩
  have le : T.card ≤ (nbr c S B x \ sel S (R y)).card + count T (R y) := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases r : R y z
    · exact mem_union_right _ (mem_sel.mpr ⟨hz,r⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ts hz,fun v => r (mem_sel.mp v).2⟩)
  have big : a < width q*a := by
    have ha := H.pos.trans ab
    unfold width
    linarith only [ha,Nat.zero_le (q*a)]
  linarith only [le,et,small,big,Nat.mul_le_mul_left (width q) ab]

/-- Truncation at successively halved levels pays a row's allowance only once. -/
theorem trimmed_sum {I : Type*} (S : Finset I) (f d : I → ℕ) (M b h u : ℕ)
    (tails : ∀ a ≥ b, count S (fun x => d x ≤ a ∧ M*a < f x) ≤ h) :
    ∑ x ∈ S, (min (M*u) (f x) - 2*M*(b+d x)) ≤ 2*M*h*u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases sm : u ≤ 2*b
    · apply le_trans _ (Nat.zero_le _)
      apply Nat.le_of_eq
      apply sum_eq_zero
      intro x _
      exact Nat.sub_eq_zero_of_le ((min_le_left ..).trans
        ((Nat.mul_le_mul_left M sm).trans (by
          linarith only [Nat.zero_le (M*d x)])))
    let a := u/2
    have ha : a < u := by unfold a; omega
    let F := fun x => d x ≤ a ∧ M*a < f x
    have small : count S F ≤ h := tails a (by unfold a; omega)
    have cost : (∑ x ∈ S, if F x then M*u else 0) ≤ h*(M*u) := by
      have t : ∑ _ ∈ sel S F, M*u ≤ h*(M*u) := by
        rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ small
      rw [sel,sum_filter] at t
      apply le_trans _ t
      apply sum_le_sum
      intro x _
      unfold F
      split_ifs <;> omega
    have one (x : I) (_ : x ∈ S) :
        min (M*u) (f x) - 2*M*(b+d x) ≤
        (min (M*a) (f x) - 2*M*(b+d x)) + if F x then M*u else 0 := by
      by_cases z : F x
      · rw [if_pos z]; omega
      rw [if_neg z,add_zero]
      by_cases k : d x ≤ a
      · have : f x ≤ M*a := le_of_not_gt fun l => z ⟨k,l⟩
        omega
      have le := Nat.mul_le_mul_left M (show u ≤ 2*(b+d x) by unfold a at k; omega)
      rw [← mul_assoc,mul_comm M 2] at le
      omega
    apply le_trans (sum_le_sum one)
    rw [sum_add_distrib]
    apply (Nat.add_le_add (ih a ha) cost).trans
    linarith only [Nat.mul_le_mul_left (M*h) (show 2*a ≤ u by unfold a; omega)]

theorem terminal (H : Caps c S B b A) (P : Outside c S q R) (ctrl : Control R S q b h d)
    (sub : T ⊆ S) :
    ∑ x ∈ T, (nbr c S B x).card ≤
      4*width q*(T.card*b + ∑ x ∈ S, d x) + 8*width q*h*S.card := by
  let f := fun x => (nbr c S B x).card
  let M := 2*width q
  let g := fun x => min (M*S.card) (f x) - 2*M*(b+d x)
  have cap : (∑ x ∈ T, g x) ≤ 2*M*(2*h)*S.card :=
    (sum_le_sum_of_subset sub).trans (trimmed_sum S f d M b (2*h) S.card (fun _ => band H P ctrl))
  have one (x : V) (_ : x ∈ T) : f x ≤ 2*M*(b+d x) + g x := by
    have big : f x ≤ M*S.card := (card_le_card (filter_subset _ _)).trans
      (Nat.le_mul_of_pos_left _ (by unfold M width; omega))
    unfold g
    rw [min_eq_right big]
    omega
  apply le_trans (sum_le_sum one)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (sum_le_sum_of_subset (f := d) sub) _)) cap).trans
  unfold M
  ring_nf
  exact le_rfl

end Rainbow.Routes
