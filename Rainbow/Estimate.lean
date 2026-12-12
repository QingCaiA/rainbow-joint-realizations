import Rainbow.Profile
/-! A mass bound with an arbitrary row concentration parameter. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable [Fintype C] {r : V → C} {a : ℕ}

open Filter

noncomputable def factor (q : ℕ) := 24*(width q*q) + 2*(4*(width q)^2 + 14*width q + rate q + 1)

private lemma product_bound {L : ℕ} (hb : 0 < b)
    (h : L^2*b ≤ 16*(width q*q)^2*n) (room : n^3 ≤ b^4) :
    n*L*(Nat.sqrt b+1) ≤ 8*(width q*q)*b^2 := by
  have f : 1 ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by simpa using hb)
  have sq : (Nat.sqrt b+1)^2 ≤ 4*b := by
    have g := Nat.pow_le_pow_left (show Nat.sqrt b+1 ≤ 2*Nat.sqrt b by omega) 2
    linarith only [g,Nat.sqrt_le' b]
  apply (Nat.mul_self_le_mul_self_iff).mp
  calc
    _ = n^2*L^2*(Nat.sqrt b+1)^2 := by ring
    _ ≤ n^2*L^2*(4*b) := Nat.mul_le_mul_left _ sq
    _ = 4*n^2*(L^2*b) := by ring
    _ ≤ 4*n^2*(16*(width q*q)^2*n) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by linarith only [Nat.mul_le_mul_left (64*(width q*q)^2) room]

/-- Small-colour mass bound from short lists except on a sparse relation. -/
theorem profile_bound (H : Caps c S B b A) {E : V → V → Prop} (P : Outside c S q E)
    (diag : ∀ x, ¬ E x x) {d : V → ℕ} (thin : Control E S q b t d)
    (budget : ∑ x ∈ S, d x ≤ b^2) (big : t ≤ b)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4) :
    mass c S B ≤ 24*(width q*q)*b^2 +
      2*(4*width q*(width q*b^2 + ∑ x ∈ S, d x) + 8*width q*t*S.card +
        (rate q*b^2 + (t*S.card + 2*width q*∑ x ∈ S, d x))) := by
  obtain ⟨U,su,small,D,L,bd,short,old⟩ := profile_layers H P diag thin budget big cap (Subset.refl S)
  let R (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∈ D x ∧ c x y ∈ D y
  let bad (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x
  let Z (x y : V) := (x ∈ U ∧ y ∈ nbr c S B x) ∨ (y ∈ S \ U ∧ bad x y)
  have both' : (∑ x ∈ S, count S (R x)) ≤ 24*(width q*q)*b^2 := by
    apply le_trans (both (Subset.refl S) D H.small short (Nat.lt_succ_sqrt b).le)
    linarith only [product_bound H.pos bd room]
  have loss : (∑ x ∈ S, count (S \ U) (bad x)) ≤ rate q*b^2 + (t*S.card + credit S q d S.card) := by
    rw [← Nat.sub_le_iff_le_add]
    have p := old
    apply Nat.le_of_mul_le_mul_left _ H.pos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card+b by have := H.pos; omega)
    change b*(S.card+b)*((∑ x ∈ S, count (S \ U) (bad x)) - (t*S.card + credit S q d S.card)) ≤ _ at p
    linarith only [p,Nat.mul_le_mul_left (S.card*rate q) size,Nat.zero_le (rate q*b^4)]
  have endcost : (∑ x ∈ S, (if x ∈ U then (nbr c S B x).card else 0)) ≤
      4*width q*(width q*b^2 + ∑ x ∈ S, d x) + 8*width q*t*S.card := by
    rw [sum_ite_mem,inter_eq_right.mpr su]
    apply (terminal H P thin su).trans
    have sm : U.card*b ≤ width q*b^2 := by rw [sq,← mul_assoc]; exact Nat.mul_le_mul_right _ small
    gcongr
  have paid : credit S q d S.card ≤ 2*width q*∑ x ∈ S, d x := by
    rw [credit,mul_sum]; exact sum_le_sum fun _ _ => min_le_right ..
  have zz : (∑ x ∈ S, count S (Z x)) ≤
      (4*width q*(width q*b^2 + ∑ x ∈ S, d x) + 8*width q*t*S.card) +
        (rate q*b^2 + (t*S.card + 2*width q*∑ x ∈ S, d x)) := by
    have step (x : V) : count S (Z x) ≤
        (if x ∈ U then (nbr c S B x).card else 0) + count (S \ U) (bad x) := by
      by_cases h : x ∈ U
      · rw [if_pos h]
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro y hy
        obtain ⟨_,u|v⟩ := mem_sel.mp hy
        · exact mem_union_left _ u.2
        · exact mem_union_right _ (mem_sel.mpr v)
      · rw [if_neg h,zero_add]
        exact card_le_card fun y hy => mem_sel.mpr
          ((mem_sel.mp hy).2.resolve_left (fun u => h u.1))
    apply le_trans (sum_le_sum (fun x _ => step x))
    rw [sum_add_distrib]
    exact Nat.add_le_add endcost (loss.trans (Nat.add_le_add_left (Nat.add_le_add_left paid _) _))
  have step (x : V) (hx : x ∈ S) : (nbr c S B x).card ≤
      count S (R x) + (count S (Z x) + count S (fun y => Z y x)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨sy,ne,col⟩ := mem_nbr.mp hy
    have col' : c y x ∈ B := (H.sym x y) ▸ col
    by_cases i : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,.inl ⟨i,hy⟩⟩))
    by_cases j : y ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inl ⟨j,mem_nbr.mpr ⟨hx,ne.symm,col'⟩⟩⟩))
    by_cases l : c x y ∈ D x
    · by_cases r' : c x y ∈ D y
      · exact mem_union_left _ (mem_sel.mpr ⟨sy,ne,col,l,r'⟩)
      rw [H.sym] at r'
      exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inr ⟨mem_sdiff.mpr ⟨hx,i⟩,ne.symm,col',r'⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,
      .inr ⟨mem_sdiff.mpr ⟨sy,j⟩,ne,col,l⟩⟩))
  rw [mass_rows]
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_add_distrib,← swap_count S S Z]
  linarith only [both',zz,Nat.zero_le (b^2)]

theorem bounded_mass (H : Caps c S B b A) {E : V → V → Prop} (P : Outside c S q E)
    (diag : ∀ x, ¬ E x x) {d : V → ℕ} (thin : Control E S q b t d)
    (budget : ∑ x ∈ S, d x ≤ b^2) (big : t ≤ b) (price : t*S.card ≤ b^2)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4) :
    mass c S B ≤ factor q*b^2 := by
  have h := profile_bound H P diag thin budget big cap size room
  unfold factor
  linarith only [h,price,Nat.mul_le_mul_left (width q) price,Nat.mul_le_mul_left (width q) budget]

end Rainbow.Routes
