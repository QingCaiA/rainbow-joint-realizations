import Rainbow.Mirror

/-! Complementary cuts solve a two-label residual problem while preserving
the charges on the opposite side of the rectangle. -/
namespace Rainbow.Joint
open Finset Cuts Book
variable {b k : ℕ}

private lemma tail_count (u : ℕ) (h : u ≤ b) :
    (∑ x : Fin b, if x.val < u then 0 else 1) = b-u := by
  by_cases e : u = b
  · subst u
    simp
  let i : Fin b := ⟨u,by omega⟩
  have eq : (univ.filter fun x : Fin b => ¬ x.val < u) = Ici i := by
    ext x
    simp [i,Fin.le_def]
  have z : (Ici i).card = b-u := Fin.card_Ici i
  rw [← z,← eq,card_filter]
  exact sum_congr rfl fun x _ => by by_cases e : x.val < u <;> simp [e]

private lemma one_column (p : Fin b → Fin k) (j d : Fin k) {u : ℕ} (hu : u ≤ b) :
    (∑ x : Fin b, if (if x.val < u then p x else d) = j then 1 else 0) =
      (∑ x : Fin b, if x.val < u ∧ p x = j then 1 else 0) +
      (if j = d then b-u else 0) := by
  rw [← tail_count u hu]
  by_cases e : j = d
  · rw [if_pos e,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases t : x.val < u <;> simp [t,e]
  rw [if_neg e,add_zero]
  exact sum_congr rfl fun x _ => by by_cases t : x.val < u <;> simp [t,Ne.symm e]

private lemma pair (p : Fin b → Fin k) (hp : ∀ x, p x.rev = p x)
    (s t j : Fin k) {u : ℕ} (hu : u ≤ b) :
    (∑ x : Fin b, if (if x.val < b-u then p x else s) = j then 1 else 0) +
    (∑ x : Fin b, if (if x.val < u then p x else t) = j then 1 else 0) =
      ((if j = s then u else 0) + (if j = t then b-u else 0)) +
        ∑ x, if p x = j then 1 else 0 := by
  rw [one_column p j s (Nat.sub_le _ _),one_column p j t hu,Nat.sub_sub_self hu]
  have e : (∑ x : Fin b, if x.val < b-u ∧ p x = j then 1 else 0) =
      ∑ x : Fin b, if ¬ x.val < u ∧ p x = j then 1 else 0 := by
    apply Fintype.sum_equiv Fin.revPerm
    intro x
    change _ = if ¬ x.rev.val < u ∧ p x.rev = j then 1 else 0
    rw [hp,Fin.val_rev]
    split_ifs <;> omega
  rw [e]
  have z : (∑ x : Fin b, if ¬ x.val < u ∧ p x = j then 1 else 0) +
      (∑ x : Fin b, if x.val < u ∧ p x = j then 1 else 0) =
      ∑ x, if p x = j then 1 else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases h : x.val < u <;> simp [h]
  omega

/-- A sorted list of cuts. Equal cuts may be arbitrarily permuted. -/
theorem staircase (hk : 1 ≤ k) (hb : 0 < b)
    (p : Fin b → Fin k) (hp : ∀ x, p x.rev = p x)
    (w : Money k) (hw : (∑ i,w i) = (2*k)*b) :
    ∃ (u : Fin (4*k) → ℕ) (d : Fin (4*k) → Fin k), Monotone u ∧
      ∀ j, (∑ x : Fin b, ∑ y, if (if x.val < u y then p x else d y) = j then 1 else 0) =
        w j + ∑ x, if p x = j then 2*k else 0 := by
  obtain ⟨t,s,h,le,cost⟩ := Unequal.assign hk hb (fun _ : Fin (2*k) => 0)
    (U:=univ) (w:=w) (by simp) (by simpa using hw)
    ((card_le_card (subset_univ _)).trans (by simp; omega))
  let Y := Fin (2*k) × Bool
  let U := fun i : Y => if i.2 then b-h i.1 else h i.1
  let D := fun i : Y => if i.2 then s i.1 else t i.1
  let e : Fin (4*k) ≃ Y := Fintype.equivOfCardEq (by simp [Y]; omega)
  let f := (Tuple.sort (U ∘ e)).trans e
  refine ⟨U ∘ f,D ∘ f,Tuple.monotone_sort (U ∘ e),fun j => ?_⟩
  let C := fun (i : Y) (x : Fin b) => if (if x.val < U i then p x else D i) = j then 1 else 0
  rw [sum_comm]
  refine (Fintype.sum_equiv f _ (fun i => ∑ x, C i x) (fun _ => rfl)).trans ?_
  have step (i : Fin (2*k)) :
      (∑ l : Bool, ∑ x, C (i,l) x) =
        ((if j = s i then h i else 0) + (if j = t i then 0+b-h i else 0)) +
          ∑ x, if p x = j then 1 else 0 := by
    rw [Fintype.sum_bool,zero_add]
    exact pair p hp (s i) (t i) j (le i (mem_univ _))
  unfold Y
  rw [Fintype.sum_prod_type]
  simp_rw [step]
  rw [sum_add_distrib,← cost j,sum_comm (s := (univ : Finset (Fin (2*k))))]
  exact congrArg (w j + ·) (sum_congr rfl fun x _ => by by_cases t : p x = j <;> simp [t])
end Rainbow.Joint
