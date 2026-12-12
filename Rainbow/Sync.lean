import Rainbow.Staircase
import Rainbow.Slot

/-! Interleaving row vertices and column vertices. The order within the
second clique is the same as the order of its cross-edge cut positions. -/
namespace Rainbow.Joint
open Finset Cuts Book

/-- Edges between two true vertices spend q at the earlier vertex.
Every other edge spends p at the earlier vertex. -/
def Sync {V C : Type*} (c : V → V → C) (s : V → Bool) (r : V → ℕ)
    (p q : V → C) : Prop :=
  ∀ x y, r x ≤ r y → c x y = if s x && s y then q x else p x

variable {k n b : ℕ}

private lemma major {a b m i j : ℕ} (hj : j < m)
    (h : a*m+i ≤ b*m+j) : a ≤ b := by
  by_contra! bad
  have z := Nat.mul_le_mul_right m (show b+1 ≤ a from bad)
  rw [Nat.succ_mul] at z
  omega

private theorem interleave (p : Fin b → Fin k) (d q : Fin (4*k) → Fin k)
    (u : Fin (4*k) → ℕ) (mon : Monotone u) :
    ∃ s r P Q, Sync (paint p (fun y => y) q
      (fun x y => if x.val < u y then p x else d y)) s r P Q := by
  let m := 4*k+1
  let A := fun x : Fin b => x.val*m+4*k
  let B := fun y : Fin (4*k) => u y*m+y.val
  refine ⟨Sum.elim (fun _ => false) (fun _ => true),Sum.elim A B,
    Sum.elim p d,Sum.elim p q,?_⟩
  rintro (x|x) (y|y) le
  · have xy : x ≤ y := major (show 4*k < m by omega) (show A x ≤ A y from le)
    simp [paint,min_eq_left xy]
  · change x.val*m+4*k ≤ u y*m+y.val at le
    have lt : x.val < u y := by
      by_contra! bad
      have := Nat.mul_le_mul_right m bad
      omega
    simp [paint,lt]
  · have xy : u x ≤ y.val := major (show 4*k < m by omega) (show B x ≤ A y from le)
    simp [paint,not_lt_of_ge xy]
  have xy : x ≤ y := by
    by_contra! bad
    have := Nat.mul_le_mul_right m (mon bad.le)
    change u x*m+x.val ≤ u y*m+y.val at le
    omega
  simp [paint,min_eq_left xy]

/-- All orders above the cutoff and every ordered histogram, including zeros. -/
theorem synchronize (hk : 1 ≤ k) (hn : 8*k ≤ n)
    (w : Money k) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Tiers.Exact w c ∧ ∃ s r p q, Sync c s r p q := by
  let b := n-4*k
  have eq : b + 4*k = n := by omega
  obtain ⟨p,q,m,hp,sm,paid⟩ := reserve hk (show 4*k ≤ b by omega) w (by rw [eq]; exact hw)
  obtain ⟨u,d,mon,cost⟩ := staircase hk (by omega) p hp m sm
  let g := fun (x : Fin b) y => if x.val < u y then p x else d y
  let c := paint p (fun y => y) q g
  obtain ⟨s,r,P,Q,rule⟩ := interleave p d q u mon
  let e : Fin n ≃ Fin b ⊕ Fin (4*k) := Fintype.equivOfCardEq (by simp [eq])
  refine ⟨fun x y => c (e x) (e y),⟨fun x y => paint_sym _ _ _ _ _ _,fun j => ?_⟩,
    s ∘ e,r ∘ e,P ∘ e,Q ∘ e,fun x y => rule (e x) (e y)⟩
  have pm : mass c univ {j} =
      2*bill univ (price (fun x : Fin b => x)) p j +
      2*bill univ (price (fun y : Fin (4*k) => y)) q j +
      2*(∑ x, ∑ y, if g x y = j then 1 else 0) := by
    convert paint_mass p (fun y => y) q g j using 1
    unfold mass pairs
    congr 1
    ext a
    simp [c]
  rw [Unequal.transport e c,pm,paid]
  unfold g
  rw [cost]
  ring

theorem pull_slot {V C W : Type*} {c : V → V → C} {s : V → Bool} {r : V → ℕ}
    {p q : V → C} {X : Finset W} {G : W → W → Prop}
    (h : Sync c s r p q) (cp : Tiers.Copy c X G) :
    ∃ t l, Slot X G t l := by
  obtain ⟨f,_,rain⟩ := cp
  refine ⟨s ∘ f,r ∘ f,?_⟩
  intro x hx y hy z hz xy xz a b same
  have e : c (f x) (f y) = c (f x) (f z) := by
    simp only [Function.comp_apply] at same
    rw [h _ _ a,h _ _ b,same]
  rcases rain x hx y hy xy x hx z hz xz e with t|t
  · exact t.2
  exact t.2.trans t.1
end Rainbow.Joint
