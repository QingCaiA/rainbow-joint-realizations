import Rainbow.Lift

/-! All nine length-two paths on three hubs, three per pair. An explicit
old endpoint colouring separates the unordered and ordered tests. -/
namespace Rainbow.Joint.Three
open Finset Barrier Routes
abbrev E := Fin 3 × Fin 3
abbrev V := Fin 3 ⊕ E
noncomputable def a (e : E) : Fin 3 := ⟨(e.1.val+1)%3,by omega⟩
noncomputable def b (e : E) : Fin 3 := ⟨(e.1.val+2)%3,by omega⟩
abbrev G := Adj a b

theorem distinct : ∀ e, a e ≠ b e := by decide
theorem thick (e : E) : Triple a b e := by
  let f := fun j : Fin 3 => (e.1,j)
  have fi : Function.Injective f := fun _ _ eq => (Prod.mk.inj eq).2
  refine ⟨univ.image f,by rw [card_image_of_injective _ fi]; simp,?_⟩
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact .inl ⟨rfl,rfl⟩

theorem odd : ¬ Bip a b := by
  rintro ⟨s,h⟩
  have x : s 1 ≠ s 2 := h (0,0)
  have y : s 2 ≠ s 0 := h (1,0)
  have z : s 0 ≠ s 1 := h (2,0)
  cases e : s 0 <;> cases f : s 1 <;> cases g : s 2 <;> simp_all

noncomputable def rank : V → ℕ := Sum.elim (fun x => 10+2*x.val)
  (fun e => if e = (0,0) then 13 else 3*e.1.val+e.2.val)
noncomputable def side : V → Bool := Sum.elim (fun x => decide (x ≠ 0))
  (fun e => decide (e.1 ≠ 0 ∨ e.2 = 0))
noncomputable def p (x : V) := (rank x,false)
noncomputable def q (x : V) := (rank x,true)
noncomputable def takes (i : Fin 3) (e : E) : Bool := decide (e.1 = 0 ∧ e.2 = i)
noncomputable def cross (x y : V) : ℕ × Bool :=
  let fallback := (min (rank x) (rank y),false)
  let fee := fun i e => if takes i e then p (.inl i) else p (.inr e)
  Sum.elim (fun i => Sum.elim (fun _ => fallback) (fee i) y)
    (fun e => Sum.elim (fun i => fee i e) (fun _ => fallback) y) x

noncomputable def c (x y : V) : ℕ × Bool :=
  if side x = side y then (min (rank x) (rank y),side x) else cross x y

theorem axis : Axis c side p q rank := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    by_cases e : side x = side y
    · simp [c,e,min_comm]
    simp only [c,if_neg e,if_neg (Ne.symm e)]
    cases x <;> cases y <;> simp [cross,min_comm]
  · intro x y e
    rw [c,if_neg e]
    cases x <;> cases y <;> simp only [cross,p,Sum.elim_inl,Sum.elim_inr]
    · simp [min_eq_left_iff,min_eq_right_iff,le_total]
    · split <;> simp
    · split <;> simp
    · simp [min_eq_left_iff,min_eq_right_iff,le_total]
  intro x y e le
  rw [c,if_pos e,min_eq_left le]
  unfold p q
  cases side x <;> rfl

set_option maxHeartbeats 2000000 in
private lemma table : ∀ i j : E, ∀ x y : Fin 3,
    (x = a i ∨ x = b i) → (y = a j ∨ y = b j) →
    c (.inl x) (.inr i) = c (.inl y) (.inr j) → i = j ∧ x = y := by
  have aa : ∀ i j : E, c (.inl (a i)) (.inr i) = c (.inl (a j)) (.inr j) → i = j := by
    decide +kernel
  have bb : ∀ i j : E, c (.inl (b i)) (.inr i) = c (.inl (b j)) (.inr j) → i = j := by
    decide +kernel
  have ab : ∀ i j : E, c (.inl (a i)) (.inr i) ≠ c (.inl (b j)) (.inr j) := by
    decide +kernel
  rintro i j x y (rfl|rfl) (rfl|rfl) e
  · exact ⟨aa i j e,congrArg a (aa i j e)⟩
  · exact (ab i j e).elim
  · exact (ab j i e.symm).elim
  exact ⟨bb i j e,congrArg b (bb i j e)⟩

theorem old_copy : Graph.Copy c univ G := by
  apply realize_copy (f := Sum.inl) (g := Sum.inr) axis.1 Sum.inl_injective
  exact ⟨(fun _ _ _ e => by cases e),Sum.inr_injective.injOn,fun i _ j _ => table i j⟩

theorem separation : Compatible univ G ∧ ¬ Local univ G ∧ Linear8 univ G := by
  have bad : ¬ TripleBip a b := fun ⟨s,h⟩ => odd ⟨s,fun i => h i (thick i)⟩
  have ord : Graph.OrderedSplit univ G := by
    convert ordered_subdivision (a:=a) (b:=b) using 1
  have neg : ¬ Local univ G := by
    intro h
    apply bad
    apply local_triple distinct
    convert h using 1
  exact ⟨⟨ord,pull axis old_copy⟩,
    neg,triple_obstruction distinct bad⟩
end Rainbow.Joint.Three
