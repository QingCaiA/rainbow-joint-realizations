import Rainbow.Three
import Rainbow.Model
import Rainbow.Clearing
import Rainbow.Deficit

/-! No changing marks are needed at the new cutoff. -/
namespace Rainbow.Joint
open Finset Graph Defect
variable {W : Type*} {X : Finset W} {G : W → W → Prop}
    {r : W → ℕ} {s : W → Bool}

theorem static_iff :
    Slot X G s r ↔ Cone.Pattern X G r (fun _ z => s z = false) := by
  constructor
  · intro h
    refine ⟨fun _ _ _ _ => id,?_⟩
    intro x hx y hy z hz l t e f d
    have diff : (s x && s y) ≠ (s x && s z) := fun eq => d (h x hx y hy z hz e f l t eq)
    cases a : s x <;> cases b : s y <;> cases c : s z <;> simp [a,b,c] at diff ⊢
  intro p x hx y hy z hz xy xz l t eq
  by_contra d
  obtain ⟨no,h⟩ := p.split x hx y hy z hz l t xy xz d
  have tr : s x = true := Bool.eq_true_of_not_eq_false (no x)
  simp only [tr,Bool.true_and] at eq
  rcases h with h|h
  · exact h.2 (eq ▸ h.1)
  exact h.2 (eq.symm ▸ h.1)

/-- Monochromatic slots give two forests in the same order. In particular
all edges touching the false side, including the cut, form a forest. -/
theorem two_forests (h : Slot X G s r) (i : Bool) :
    Leaves (fun x y => G x y ∧ (s x && s y) = i) X := by
  intro T sub ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T r ne
  exact ⟨x,hx,fun y hy z hz a b =>
    h x (sub hx) y (sub hy) z (sub hz) a.1 b.1 (lo y hy) (lo z hz) (a.2.trans b.2.symm)⟩

variable [DecidableEq W]

theorem same_set [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (h : JointTest X G) :
    ∃ A ⊆ X, ∀ S ⊆ X, 2 ≤ S.card → ¬ Leaves G S →
      Account G S A ∧ twiceEdges G S + 2*(charged G S A).card + 4 ≤ 4*S.card := by
  obtain ⟨_,_,_,h⟩ := h
  exact uniform_account (static_iff.mp h) sym loop

theorem density_tests [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (h : JointTest X G) :
    NestedCuts G X ∧
    (∀ S ⊆ X, 2 ≤ S.card → twiceEdges G S + 6 ≤ 4*S.card ∧
       (4*S.card ≤ twiceEdges G S + 6 → ∃ u, Cone.Centre S G u)) ∧
    ∀ S ⊆ X, TriangleFree G S → 4 ≤ S.card → 4*S.card ≤ twiceEdges G S + 8 →
      ∃ a ∈ S, ∃ b ∈ S, G a b ∧ ThinRest G S a b ∧
        ∀ v ∈ S, v ≠ a → v ≠ b → G v a ∨ G v b := by
  obtain ⟨_,s,r,h⟩ := h
  have pat := static_iff.mp h
  refine ⟨nested_cuts sym loop pat,Cone.saturation pat sym loop,?_⟩
  intro S sub tf card dens
  have smaller : Slot S G s r := fun x hx y hy z hz => h x (sub hx) y (sub hy) z (sub hz)
  exact clearing_dominates sym loop tf card dens (static_iff.mp smaller)

theorem recovers [Fintype W] (sym : ∀ x y, G x y → G y x)
    (h : JointTest X G) : Barrier.Compatible X G := by
  obtain ⟨ord,passes⟩ := h
  obtain ⟨k,_,all⟩ := (model_iff sym).mp passes
  obtain ⟨_,c,_,ex,⟨s,r,p,q,rule⟩,cp⟩ := all _ le_rfl
  refine ⟨ord,Barrier.pull (s:=s) (p:=p) (q:=q) (r:=r) ?_ cp⟩
  refine ⟨ex.1,?_,?_⟩
  · intro x y ne
    rcases le_total (r x) (r y) with le | le
    · left
      rw [rule x y le]
      cases a : s x <;> cases b : s y <;> simp [a,b] at ne ⊢
    right
    rw [ex.1,rule y x le]
    cases a : s x <;> cases b : s y <;> simp [a,b] at ne ⊢
  intro x y same le
  rw [rule x y le,← same,Bool.and_self]

end Rainbow.Joint

namespace Rainbow.Joint.Three
open Finset

/-- The old markings are allowed to grow from row to row. -/
theorem moving : ∃ r M, Cone.Pattern univ G r M := by
  let start : V → ℕ := Sum.elim (fun _ => 4) (fun i => min (a i).val (b i).val)
  let M := fun (x z : V) => ∃ u : Fin 3, z = .inl u ∧ u.val ≤ start x
  refine ⟨start,M,fun x y z le ⟨u,h,t⟩ => ⟨u,h,t.trans le⟩,?_⟩
  rintro (x|i) _ (y|j) _ (z|l) _ le ly e f d <;>
    simp only [G,Routes.Adj,start,Sum.elim_inl,Sum.elim_inr] at le ly e f <;>
    try contradiction
  · omega
  refine ⟨fun w => by simp [M],?_⟩
  simp only [ne_eq,Sum.inl.injEq] at d
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;>
    simp [M,start] at d ⊢ <;> omega

theorem strict : Barrier.Compatible univ G ∧ (∃ r M, Cone.Pattern univ G r M) ∧
    ¬ JointTest univ G := by
  refine ⟨separation.1,moving,?_⟩
  rintro ⟨_,_,_,h⟩
  exact separation.2.1 (local_of_slot (by rintro (x|i) (y|j) <;> simp [G,Routes.Adj]) h)
end Rainbow.Joint.Three
