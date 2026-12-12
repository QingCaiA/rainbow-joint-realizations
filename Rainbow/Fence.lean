import Rainbow.Paired

/-! One vertex label and one ordered group label per pole. -/
namespace Rainbow.Routes
open Finset Book
open scoped Classical
variable {V C X Y : Type*} {t : ℕ}

def Fence (c : V → V → C) (S : Finset V) :=
  ∃ (p : V → C) (r : V → ℕ) (q : ℕ → C), ∀ x ∈ S, ∀ y ∈ S,
    let P : Finset C := {p x,p y,q (min (r x) (r y))}
    c x y ∈ P ∧ ∀ z ∈ S, c x z ≠ c y z → c x z ∈ P ∨ c y z ∈ P

private lemma basic {Z : Type*} [LinearOrder Z] (f : Z → C) (a b z : Z)
    (h : f (min a z) ≠ f (min b z)) :
    f (min a z) = f (min a b) ∨ f (min b z) = f (min a b) := by
  by_cases u : min a b ≤ z
  · rcases le_total a b with e|e
    · rw [min_eq_left e] at u ⊢
      exact .inl (by rw [min_eq_left u])
    rw [min_eq_right e] at u ⊢
    exact .inr (by rw [min_eq_left u])
  have d := (lt_of_not_ge u).le
  exact (h (by rw [min_eq_right (d.trans (min_le_left ..)),min_eq_right (d.trans (min_le_right ..))])).elim

theorem indexed_paint {I : Type*} [LinearOrder I] [Fintype X] [Fintype Y] [LinearOrder X]
    {p : X → C} {d : Y → C} {u : X → I} {v : Y → I}
    {f : X → Y → C} (h : Format u v p d f) (q : I → C)
    (ρ : I → ℕ) (g : ℕ → C) (read : ∀ i j : I, g (min (ρ i) (ρ j)) = q (min i j)) :
    Fence (paint p v q f) univ := by
  let l := Sum.elim p d
  let r : X ⊕ Y → ℕ := Sum.elim (fun x => ρ (u x)) (fun y => ρ (v y))
  have mix (x : X) (y : Y) (z : X ⊕ Y)
      (ne : paint p v q f (.inl x) z ≠ paint p v q f (.inr y) z) :
      let P : Finset C := {p x,d y,q (min (u x) (v y))}
      paint p v q f (.inl x) z ∈ P ∨ paint p v q f (.inr y) z ∈ P := by
    cases z with
    | inl z =>
      change p (min x z) ≠ f z y at ne
      rcases le_total x z with e|e
      · exact .inl (by simp [paint,min_eq_left e])
      rcases h z y with a|⟨_,a⟩
      · exact (ne (by rw [min_eq_right e,a])).elim
      exact .inr (by simp [paint,a])
    | inr z =>
      rcases h x z with a|⟨e,_⟩
      · exact .inl (by simp [paint,a])
      exact .inr (by simp [paint,e,min_comm])
  refine ⟨l,r,g,?_⟩
  rintro (x|x) _ (y|y) _
  · have edge : p (min x y) = p x ∨ p (min x y) = p y := by
      rcases le_total x y with e|e
      · exact .inl (by rw [min_eq_left e])
      exact .inr (by rw [min_eq_right e])
    refine ⟨by rcases edge with e|e <;> simp [l,paint,e],?_⟩
    rintro (z|z) _ ne
    · rcases basic p x y z ne with a|a
      · left; rcases edge with e|e <;> simp [paint,l,a,e]
      · right; rcases edge with e|e <;> simp [paint,l,a,e]
    rcases h x z with a|⟨_,a⟩
    · left; simp [paint,l,a]
    rcases h y z with b|⟨_,b⟩
    · right; simp [paint,l,b]
    exact (ne (a.trans b.symm)).elim
  · simp only [l,r,Sum.elim_inl,Sum.elim_inr,read]
    exact ⟨by rcases h x y with a|⟨_,a⟩ <;> simp [paint,a],fun z _ => mix x y z⟩
  · simp only [l,r,Sum.elim_inl,Sum.elim_inr,read]
    refine ⟨by rcases h y x with a|⟨_,a⟩ <;> simp [paint,a],fun z _ ne => ?_⟩
    simpa only [min_comm (v x) (u y),insert_comm (d x) (p y)] using (mix y x z ne.symm).symm
  · simp only [l,r,Sum.elim_inl,Sum.elim_inr,read]
    refine ⟨by simp [paint],?_⟩
    rintro (z|z) _ ne
    · rcases h z x with a|⟨_,a⟩
      · rcases h z y with b|⟨_,b⟩
        · exact (ne (a.trans b.symm)).elim
        right; simp [paint,b]
      left; simp [paint,a]
    rcases basic q (v x) (v y) (v z) ne with e|e
    · left; simp [paint,e]
    right; simp [paint,e]

theorem fenced_paint [Fintype X] [Fintype Y] [LinearOrder X]
    {p : X → C} {d : Y → C} {u : X → Fin t} {v : Y → Fin t}
    {f : X → Y → C} (h : Format u v p d f) (q : Fin t → C) (defaultC : C) :
    Fence (paint p v q f) univ := by
  let g := fun n => if a : n < t then q ⟨n,a⟩ else defaultC
  have read (i j : Fin t) : g (min i.val j.val) = q (min i j) := by
    change g (min i j).val = _
    simp [g]
    exact congrArg q (Fin.ext rfl)
  exact indexed_paint h q Fin.val g read

end Rainbow.Routes
