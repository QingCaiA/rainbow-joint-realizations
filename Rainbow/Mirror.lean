import Rainbow.PaintRows
import Mathlib.Data.Fin.Tuple.Sort

/-! A row and its reflection buy a single primary label. -/
namespace Rainbow.Joint
open Finset Cuts Book
variable {b k : ℕ}

private lemma reflect_sum (f g : Fin b → ℕ)
    (h : ∀ x, f x + f x.rev = g x + g x.rev) :
    ∑ x, f x = ∑ x, g x := by
  have e (u : Fin b → ℕ) : ∑ x : Fin b, u x.rev = ∑ x, u x :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  have z := sum_congr (s₁ := (univ : Finset (Fin b))) rfl (fun x _ => h x)
  simp only [sum_add_distrib,e] at z
  omega

private noncomputable def merged (v : Fin b → ℕ) (x : Fin b) : ℕ :=
  if x < x.rev then v x + v x.rev else if x = x.rev then v x else 0

private lemma merged_sum (v : Fin b → ℕ) :
    ∑ x, merged v x = ∑ x, v x := by
  apply reflect_sum
  intro x
  rcases lt_trichotomy x x.rev with h|h|h
  · simp [merged,h,not_lt_of_ge h.le,h.ne.symm]
  · simp [merged,← h]
  · simp [merged,h,not_lt_of_ge h.le,h.ne.symm,add_comm]

private lemma merged_cost (v : Fin b → ℕ) (p : Fin b → Fin k) (j : Fin k) :
    bill univ (merged v) p j =
      bill univ v (fun x => p (min x x.rev)) j := by
  apply reflect_sum
  intro x
  rcases lt_trichotomy x x.rev with h|h|h
  · by_cases t : p x = j <;>
      simp [merged,h,not_lt_of_ge h.le,h.ne.symm,min_eq_left h.le,min_eq_right h.le,t]
  · simp [merged,← h]
  · by_cases t : p x.rev = j <;>
      simp [merged,h,not_lt_of_ge h.le,h.ne.symm,min_eq_left h.le,min_eq_right h.le,t,add_comm]

private lemma price_limit (x : Fin b) :
    price (fun u : Fin b => u) x = b - 1 - x.val := by
  rw [star_price,show (univ.filter fun y => x < y) = Ioi x by ext; simp,Fin.card_Ioi]

/-- Star labels are fixed before the residual budget is known. -/
theorem reserve (hk : 1 ≤ k) (hb : 4*k ≤ b) (w : Money k)
    (hw : (∑ i,w i) = edges (b + 4*k)) :
    ∃ (p : Fin b → Fin k) (q : Fin (4*k) → Fin k) (m : Money k),
      (∀ x, p x.rev = p x) ∧ (∑ i,m i) = (2*k)*b ∧
      ∀ i, w i = bill univ (price (fun y : Fin (4*k) => y)) q i +
        (bill univ (price (fun x : Fin b => x)) p i +
        (∑ x, if p x = i then 2*k else 0) + m i) := by
  let a := price (fun x : Fin b => x)
  let z := price (fun y : Fin (4*k) => y)
  let v := fun x => a x + 2*k
  have total : (∑ i,w i) = (∑ y,z y) + ((∑ x,merged v x)+(2*k)*b) := by
    rw [merged_sum]
    unfold v a z
    rw [hw,cross,sum_add_distrib,total_price,total_price,sum_const,card_univ,
      Fintype.card_fin,Fintype.card_fin,smul_eq_mul]
    ring
  have room : k*(b+4*k) ≤ (2*k)*b := by
    calc
      _ ≤ k*(b+b) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨q,u,su,bq⟩ := pay hk z w univ (by simp) total (by
    intro U _ i _
    have lim : z i ≤ b+4*k := by unfold z; rw [price_limit]; omega
    exact ((Nat.mul_le_mul_left k lim).trans room).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨t,m,sm,bt⟩ := pay hk (merged v) u univ (by simp) su (by
    intro U _ x _
    have lim : merged v x ≤ b+4*k := by
      simp only [merged,v,a,price_limit,Fin.val_rev]
      split_ifs <;> omega
    exact ((Nat.mul_le_mul_left k lim).trans room).trans (Nat.le_add_left _ _))
  let p := fun x : Fin b => t (min x x.rev)
  refine ⟨p,q,m,fun x => by simp [p,min_comm],sm,fun i => ?_⟩
  rw [bq,bt,merged_cost]
  change _ + (bill univ v p i + _) = _ + _
  have e : bill univ v p i = bill univ a p i + ∑ x, if p x = i then 2*k else 0 := by
    unfold bill
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases h : p x = i <;> simp [v,h]
  rw [e]

end Rainbow.Joint
