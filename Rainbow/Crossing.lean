import Rainbow.Outside

/-! Opposite small neighbourhoods force incompatible lists. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Book
open scoped Classical
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t p a h : ℕ} {x y v w z : V}
  {R : V → V → Prop}


/-- Count the entries that fail the list on just one side of a rectangle. -/
theorem missed (H : Caps c S B b A) (P : Outside c S q R) (hx : x ∈ S)
    (xs : X ⊆ S) (ys : Y ⊆ nbr c S B x) (ok : ∀ v ∈ X, ¬ R x v) :
    (∑ v ∈ X, count Y (fun z => ¬ (v ≠ z ∧ c v z ∈ P.L x v))) ≤
      X.card * (1+q*b) + Y.card*b := by
  let F (v z : V) := v = z ∨ z ∈ nbr c S (P.L x v ∩ B) x
  let G (v z : V) := v ∈ nbr c S {c x z} z
  have one (v : V) (hv : v ∈ X) : count Y (F v) ≤ 1+q*b := by
    have le : (nbr c S (P.L x v ∩ B) x).card ≤ q*b :=
      (row_palette fun i hi => degree_bound H.sym hx (H.small i (mem_inter.mp hi).2)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (P.size x hx v (xs hv))))
    have sub : sel Y (F v) ⊆ insert v (nbr c S (P.L x v ∩ B) x) :=
      fun _ hz => mem_insert.mpr ((mem_sel.mp hz).2.imp_left Eq.symm)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  have two (z : V) (hz : z ∈ Y) : count X (fun v => G v z) ≤ b := by
    obtain ⟨sz,_,i⟩ := mem_nbr.mp (ys hz)
    exact (card_le_card (show sel X (fun v => G v z) ⊆ nbr c S {c x z} z from
      fun _ u => (mem_sel.mp u).2)).trans (degree_bound H.sym sz (H.small _ i))
  have step (v : V) (hv : v ∈ X) :
      count Y (fun z => ¬ (v ≠ z ∧ c v z ∈ P.L x v)) ≤ count Y (F v) + count Y (G v) := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    obtain ⟨hz,no⟩ := mem_sel.mp hz
    obtain ⟨sz,xz,i⟩ := mem_nbr.mp (ys hz)
    by_cases e : v = z
    · exact mem_union_left _ (mem_sel.mpr ⟨hz,.inl e⟩)
    rcases P.hit x hx v (xs hv) (ok v hv) z sz xz e with u|u|u
    · exact mem_union_right _ (mem_sel.mpr ⟨hz,mem_nbr.mpr
        ⟨xs hv,Ne.symm e,mem_singleton.mpr ((H.sym z v).trans u.symm)⟩⟩)
    · exact mem_union_left _ (mem_sel.mpr ⟨hz,.inr (mem_nbr.mpr ⟨sz,xz,mem_inter.mpr ⟨u,i⟩⟩)⟩)
    exact (no ⟨e,u⟩).elim
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,swap_count X Y G]
  exact Nat.add_le_add (times X _ one) (times Y _ two)

/-- No disjointness is required. Each neighbourhood is tested against the OTHER row. -/
theorem crossing [Fintype C] (H : Caps c S B b A) (P : Outside c S q R)
    (hx : x ∈ S) (hy : y ∈ S) (nx : X ⊆ nbr c S B x) (ny : Y ⊆ nbr c S B y)
    (gx : ∀ v ∈ X, ¬ R y v) (gy : ∀ z ∈ Y, ¬ R x z) :
    X.card * Y.card ≤ (X.card+Y.card) * (1+(7*q+1)*b) := by
  have xs : X ⊆ S := fun _ h => (mem_nbr.mp (nx h)).1
  have ys : Y ⊆ S := fun _ h => (mem_nbr.mp (ny h)).1
  let D (v : V) := P.L x v ∪ P.L y v
  let T := X ∪ Y
  let F (v z : V) := v ≠ z ∧ c v z ∈ (univ : Finset C) ∧ c v z ∈ D v ∧ c v z ∈ D z
  let G (v z : V) := ¬ (v ≠ z ∧ c v z ∈ P.L y v)
  let J (z v : V) := ¬ (z ≠ v ∧ c z v ∈ P.L x z)
  have sub : T ⊆ S := union_subset xs ys
  have short : ∀ v ∈ T, (D v).card ≤ 2*q := by
    intro v hv
    exact (card_union_le _ _).trans ((Nat.add_le_add (P.size x hx v (sub hv))
      (P.size y hy v (sub hv))).trans (by omega))
  have covered : (∑ v ∈ X, count Y (F v)) ≤ 3*(X.card+Y.card)*(2*q)*b := by
    have f : (∑ v ∈ T, count T (F v)) ≤ 3*T.card*(2*q)*b :=
      both sub D (fun i _ => H.all i) short (by rw [← sq]; exact H.sq)
    have u : X ⊆ T := subset_union_left
    have v : Y ⊆ T := subset_union_right
    apply le_trans (sum_le_sum (s := X) fun i _ =>
      card_le_card (show sel Y (F i) ⊆ sel T (F i) from fun _ he =>
        mem_sel.mpr ⟨v (mem_sel.mp he).1,(mem_sel.mp he).2⟩))
    apply le_trans (sum_le_sum_of_subset (f := fun i => count T (F i)) u)
    exact f.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (card_union_le _ _))))
  have step (v : V) (_ : v ∈ X) :
      Y.card ≤ count Y (F v) + (count Y (G v) + count Y (fun z => J z v)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases h : G v z
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hz,h⟩))
    by_cases k : J z v
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hz,k⟩))
    obtain ⟨ne,i⟩ := not_not.mp h
    have j := (not_not.mp k).2
    rw [H.sym z v] at j
    exact mem_union_left _ (mem_sel.mpr ⟨hz,ne,mem_univ _,mem_union_right _ i,mem_union_left _ j⟩)
  have u := below X _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count Y X J] at u
  exact u.trans ((Nat.add_le_add covered (Nat.add_le_add (missed H P hy xs ny gx)
    (missed H P hx ys nx gy))).trans (by ring_nf; exact le_rfl))

/-- For a sufficiently large neighbourhood one of the two cross remainders is small. -/
theorem alternative [Fintype C] (H : Caps c S B b A) (P : Outside c S q R)
    (hx : x ∈ S) (hy : y ∈ S) :
    (nbr c S B x \ sel S (R y)).card ≤ width q*b ∨
    (nbr c S B y \ sel S (R x)).card ≤ width q*b := by
  by_contra! fail
  obtain ⟨X,nx,ex⟩ := exists_subset_card_eq fail.1.le
  obtain ⟨Y,ny,ey⟩ := exists_subset_card_eq fail.2.le
  have h := crossing H P hx hy (nx.trans sdiff_subset) (ny.trans sdiff_subset)
    (fun _ u e => (mem_sdiff.mp (nx u)).2
      (mem_sel.mpr ⟨(mem_nbr.mp (mem_sdiff.mp (nx u)).1).1,e⟩))
    (fun _ u e => (mem_sdiff.mp (ny u)).2
      (mem_sel.mpr ⟨(mem_nbr.mp (mem_sdiff.mp (ny u)).1).1,e⟩))
  rw [ex,ey,← mul_two,mul_assoc (width q*b) 2] at h
  have hb := H.pos
  have pm : 0 < width q*b := by unfold width; positivity
  have le := Nat.le_of_mul_le_mul_left h pm
  unfold width at le
  linarith only [hb,le,Nat.zero_le (q*b)]

end Rainbow.Routes
