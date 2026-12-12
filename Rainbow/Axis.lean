import Rainbow.PaintRows
import Rainbow.Graph
/-! The two-column device of Book.Paired, with k pairs and a rectangular
residual account. No restriction to matched blocks or merging of ranks. -/
namespace Rainbow.Barrier
open Finset Cuts Book
variable {k n b : ℕ}
abbrev Col (k : ℕ) := Fin k × Bool

private theorem fill (hk : 1 ≤ k) (hb : 1 ≤ b)
    (p : Fin b → Fin k) (w : Money k) (hw : (∑ j,w j) = k*b) :
    ∃ (d : Col k → Fin k) (g : Fin b → Col k → Fin k),
      (∀ x y, g x y = p x ∨ g x y = d y) ∧
      ∀ j, (∑ x, ∑ y, if g x y = j then 1 else 0) =
        w j + ∑ x, if p x = j then k else 0 := by
  obtain ⟨f,hf,shape⟩ := Rectangle.fill hk (A := (univ : Finset (Fin k)))
    (B := (univ : Finset (Fin b))) (w := w) (by simpa) (by simpa using hw)
    (card_le_card (subset_univ _))
  choose l r hr using fun i => shape i (mem_univ _)
  let d := fun y : Col k => if y.2 then l y.1 else r y.1
  let g := fun (x : Fin b) (y : Col k) =>
    if (f y.1 x = l y.1 ↔ y.2 = true) then f y.1 x else p x
  refine ⟨d,g,?_,?_⟩
  · rintro x ⟨i,t⟩
    have pair := hr i x (mem_univ _)
    cases t <;> by_cases a : f i x = l i <;> simp [g,d,a]
    exact .inr (pair.resolve_left a)
  intro j
  have row (x : Fin b) : (∑ y, if g x y = j then 1 else 0) =
      (∑ i, if f i x = j then 1 else 0) + (if p x = j then k else 0) := by
    have single (i : Fin k) :
        (∑ t : Bool, if g x (i,t) = j then 1 else 0) =
          (if f i x = j then 1 else 0) + (if p x = j then 1 else 0) := by
      rw [Fintype.sum_bool]
      by_cases a : f i x = l i <;> simp [g,a,add_comm]
    unfold Col
    rw [Fintype.sum_prod_type]
    simp_rw [single]
    rw [sum_add_distrib]
    by_cases a : p x = j <;> simp [a]
  simp_rw [row]
  rw [sum_add_distrib,sum_comm,← hf j]
  simp only [card_filter]

private lemma limit {X : Type*} [LinearOrder X] [Fintype X] (x : X) :
    price (fun z : X => z) x ≤ Fintype.card X := by
  rw [star_price]
  exact card_le_univ _

theorem axis_allocation (hk : 1 ≤ k) (hb : 2*k ≤ b) (w : Money k)
    (hw : (∑ i,w i) = edges (b + 2*k)) :
    ∃ (p : Fin b → Fin k) (d q : Fin (2*k) → Fin k) (g : Fin b → Fin (2*k) → Fin k),
      (∀ x y, g x y = p x ∨ g x y = d y) ∧
      ∀ j, mass (Book.paint p (fun y => y) q g) univ {j} = 2*w j := by
  let a := price (fun x : Fin b => x)
  let z := price (fun y : Fin (2*k) => y)
  let u := fun x => a x + k
  have cs : Fintype.card (Fin (2*k)) = 2*k := Fintype.card_fin _
  have su : (∑ x,u x) = edges b + b*k := by
    unfold u a
    rw [sum_add_distrib,total_price,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have total : (∑ i,w i) = (∑ i,z i) + ((∑ x,u x)+k*b) := by
    unfold z
    rw [total_price,cs,hw,cross,su]
    ring
  have ok (U : Finset (Fin (2*k))) (_ : ∀ x ∈ U, ∀ y, x < y → y ∈ U)
      (x : Fin (2*k)) (_ : x ∈ U) : k*z x ≤ (∑ i ∈ U,z i) + ((∑ i,u i)+k*b) :=
    (Nat.mul_le_mul_left k ((limit x).trans (cs.le.trans hb))).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  obtain ⟨q,v,sv,qcost⟩ := pay hk z w univ (by simp) total ok
  have fit (U : Finset (Fin b)) (up : ∀ x ∈ U, ∀ y, x < y → y ∈ U)
      (x : Fin b) (hx : x ∈ U) : k*u x ≤ (∑ i ∈ U,u i)+k*b := by
    have ax : a x ≤ U.card := by
      unfold a
      rw [star_price]
      exact card_le_card fun y hy => up _ hx _ (mem_filter.mp hy).2
    have lo : U.card*k ≤ ∑ i ∈ U, u i := by
      simpa using sum_le_sum (s:=U) (fun i _ => show k ≤ u i from Nat.le_add_left _ _)
    unfold u
    rw [mul_add,mul_comm k (a x)]
    exact Nat.add_le_add ((Nat.mul_le_mul_right k ax).trans lo) (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨p,m,sm,pcost⟩ := pay hk u v univ (by simp) sv fit
  obtain ⟨d,g,mode,gcost⟩ := fill hk (by omega : 1 ≤ b) p m sm
  let e : Fin (2*k) ≃ Col k := Fintype.equivOfCardEq (by simp [Col,mul_comm])
  let g' := fun x => g x ∘ e
  have paid (j) : (∑ x, ∑ y, if g' x y = j then 1 else 0) =
        m j + ∑ x, if p x = j then k else 0 := by
    rw [← gcost]
    exact sum_congr rfl fun x _ => Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨p,d ∘ e,q,g',fun x y => mode x (e y),fun j => ?_⟩
  have bill_eq : bill univ u p j = bill univ a p j + ∑ x, if p x = j then k else 0 := by
    unfold bill
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases e : p x = j <;> simp [e,u]
  have pm : mass (Book.paint p (fun y => y) q g') univ {j} =
      2 * bill univ a p j + 2 * bill univ z q j +
        2*(∑ x, ∑ y, if g' x y = j then 1 else 0) := by
    convert paint_mass p (fun y => y) q g' j using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  rw [pm,paid,qcost,pcost,bill_eq]
  unfold z a
  ring

/-- Each colour on an edge between the parts comes from one endpoint.
The row endpoint shares its label with its later neighbours in its own part. -/
def Axis {V C : Type*} (c : V → V → C) (s : V → Bool) (p q : V → C) (r : V → ℕ) :=
  (∀ x y, c x y = c y x) ∧
  (∀ x y, s x ≠ s y → c x y = p x ∨ c x y = p y) ∧
  ∀ x y, s x = s y → r x ≤ r y → c x y = if s x then q x else p x

theorem axis (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (w : Money k) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Tiers.Exact w c ∧ ∃ s p q r, Axis c s p q r := by
  let b := n-2*k
  have eq : b + 2*k = n := by unfold b; omega
  obtain ⟨p,d,q,g,mode,paid⟩ := axis_allocation hk (by omega : 2*k ≤ b) w (by rw [eq]; exact hw)
  let e : Fin n ≃ Fin b ⊕ Fin (2*k) := Fintype.equivOfCardEq (by simp [eq])
  let c := Book.paint p (fun y => y) q g
  refine ⟨fun x y => c (e x) (e y),⟨fun x y => paint_sym _ _ _ _ _ _,
    fun i => (Unequal.transport e c i).trans (paid i)⟩,
    (Sum.elim (fun _ => false) (fun _ => true)) ∘ e, (Sum.elim p d) ∘ e,
    (Sum.elim p q) ∘ e, (Sum.elim Fin.val Fin.val) ∘ e,fun x y => paint_sym _ _ _ _ _ _,?_,?_⟩
  · intro x y
    simp only [Function.comp_apply]
    cases e x with
    | inl i => cases e y with
      | inl j => simp
      | inr j => exact fun _ => mode i j
    | inr i => cases e y with
      | inl j => exact fun _ => (mode j i).symm
      | inr j => simp
  intro x y
  simp only [Function.comp_apply]
  cases e x with
  | inl i => cases e y with
    | inr j => simp
    | inl j => exact fun _ h => congrArg p (min_eq_left (show i ≤ j from h))
  | inr i => cases e y with
    | inl j => simp
    | inr j => exact fun _ h => congrArg q (min_eq_left (show i ≤ j from h))
end Rainbow.Barrier
