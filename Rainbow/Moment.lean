import Rainbow.Spines
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A rectangular moment bound with distinct neighbours. -/
namespace Rainbow.Routes
open Finset Book
open scoped Classical
variable {V W : Type*} {S : Finset V} {T : Finset W}
    {p t a m b : ℕ} {R : V → W → Prop}

def Narrow (R : V → W → Prop) (S : Finset V) (T : Finset W) (p t : ℕ) :=
  ∀ I ⊆ T, I.card = p → count S (fun x => ∀ y ∈ I, R x y) ≤ t

theorem moment (bad : Narrow R S T p t) :
    ∑ x ∈ S, (count T (R x) - p)^p ≤ T.card^p*t := by
  induction p generalizing S T with
  | zero =>
    have h := bad ∅ (empty_subset _) rfl
    simpa [count,sel] using h
  | succ p ih =>
    let F (x : V) (y : W) := if R x y then (count (T.erase y) (R x) - p)^p else 0
    have row (x : V) : (count T (R x) - (p+1))^(p+1) ≤ ∑ y ∈ T, F x y := by
      have h : (count T (R x) - (p+1))^(p+1) ≤
          ∑ _ ∈ sel T (R x), (count T (R x) - (p+1))^p := by
        rw [sum_const, smul_eq_mul, pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      apply h.trans
      unfold sel
      rw [sum_filter]
      refine sum_le_sum fun y _ => ?_
      unfold F
      split
      · apply Nat.pow_le_pow_left
        have hs : sel T (R x) ⊆ insert y (sel (T.erase y) (R x)) := by
          intro z hz
          obtain ⟨hz,u⟩ := mem_sel.mp hz
          by_cases e : z = y
          · exact mem_insert.mpr (.inl e)
          exact mem_insert_of_mem (mem_sel.mpr ⟨mem_erase.mpr ⟨e,hz⟩,u⟩)
        have := (card_le_card hs).trans (card_insert_le _ _)
        unfold count
        omega
      · exact le_rfl
    have col (y : W) (hy : y ∈ T) : ∑ x ∈ S, F x y ≤ T.card^p*t := by
      have h : Narrow R (sel S (fun x => R x y)) (T.erase y) p t := by
        intro I hi he
        have no : y ∉ I := fun e => (mem_erase.mp (hi e)).1 rfl
        apply le_trans _ (bad (insert y I) (insert_subset hy (hi.trans (erase_subset ..)))
          (by rw [card_insert_of_not_mem no,he]))
        apply card_le_card
        intro x hx
        obtain ⟨s,u⟩ := mem_sel.mp hx
        obtain ⟨m',r⟩ := mem_sel.mp s
        refine mem_sel.mpr ⟨m',fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · exact r
        exact u z hz
      have e := ih h
      unfold sel at e
      rw [sum_filter] at e
      exact e.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card (erase_subset ..)) _))
    apply (sum_le_sum fun x _ => row x).trans
    rw [sum_comm,pow_succ',mul_assoc]
    exact times _ _ col

end Rainbow.Routes
