import Rainbow.JointRoot

/-! Free choice of quotas. Extra host vertices do not change
representability by a synchronized order. -/
namespace Rainbow.Joint
open Finset

theorem tally {n k : ℕ} (c : Fin n → Fin n → Fin k) (sym : ∀ x y, c x y = c y x) :
    ∃ w, (∑ i,w i) = n.choose 2 ∧ Tiers.Exact w c := by
  let w := fun i => ∑ x, ∑ y, if x < y then (if c x y = i then 1 else 0) else 0
  have counts (i) : mass c univ {i} = 2*w i := by
    rw [Book.mass_eq]
    apply Eq.trans _ (Book.twice_forward (fun x y => if c x y = i then 1 else 0)
      (by intro x y; dsimp only; rw [sym x y]))
    simp only [Book.hits,ite_and]
  have total := mass_sum c univ univ
  have off : pairs c univ univ = (univ : Finset (Fin n)).offDiag := by
    ext ⟨x,y⟩
    simp
  simp only [counts,← mul_sum] at total
  rw [mass,off,offDiag_card,card_univ,Fintype.card_fin] at total
  refine ⟨w,?_,sym,counts⟩
  rw [Nat.choose_two_right,Nat.mul_sub,mul_one,total,Nat.mul_div_cancel_left _ (by decide)]

variable {W : Type*} [Fintype W] {X : Finset W} {G : W → W → Prop}

def InModel (X : Finset W) (G : W → W → Prop) (k n : ℕ) :=
  ∃ (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k),
    (∑ i,w i) = n.choose 2 ∧ Tiers.Exact w c ∧ (∃ s r p q, Sync c s r p q) ∧ Tiers.Copy c X G

private lemma numbered (r : W → ℕ) {n : ℕ} (hn : Fintype.card W ≤ n) :
    ∃ (f : W ↪ Fin n) (ρ : Fin n → ℕ), Function.Injective ρ ∧
    ∀ x y, ρ (f x) ≤ ρ (f y) → r x ≤ r y := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=W) (β:=Fin n) (by simpa)
  let a := Function.extend f r (fun _ => 0)
  let ρ := fun i : Fin n => a i * n + i.val
  have cmp (i j) (h : ρ i ≤ ρ j) : a i ≤ a j := by
    by_contra! bad
    have e := Nat.mul_le_mul_right n bad
    rw [Nat.succ_mul] at e
    unfold ρ at h
    omega
  refine ⟨f,ρ,?_,?_⟩
  · intro i j eq
    have e := le_antisymm (cmp i j eq.le) (cmp j i eq.ge)
    unfold ρ at eq
    rw [e] at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  intro x y le
  simpa only [a,f.injective.extend_apply] using cmp _ _ le

/-- A fixed finite palette works at every larger host order. -/
theorem realize_slot (sym : ∀ x y, G x y → G y x) {s : W → Bool} {r : W → ℕ}
    (slots : Slot X G s r) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n ≥ Fintype.card W, InModel X G k n := by
  classical
  let g := Fintype.equivFin (Option W × Bool)
  refine ⟨_,show 1 ≤ Fintype.card (Option W × Bool) by simp; omega,?_⟩
  intro n hn
  obtain ⟨f,ρ,inj,mono⟩ := numbered r hn
  let t := Function.extend f s (fun _ => false)
  let tag := Function.extend f (fun x => some x) (fun _ => none)
  let ink := fun (x y : Fin n) => g (tag x,t x && t y)
  let c := fun (x y : Fin n) => if ρ x ≤ ρ y then ink x y else ink y x
  have sc (x y) : c x y = c y x := by
    unfold c
    split_ifs with h l
    · rw [inj (le_antisymm h l)]
    · rfl
    · rfl
    · omega
  have colour (x y) (le : ρ (f x) ≤ ρ (f y)) :
      c (f x) (f y) = g (some x,s x && s y) := by
    simp only [c,if_pos le,ink,tag,t,f.injective.extend_apply]
  obtain ⟨w,tot,counts⟩ := tally c sc
  refine ⟨w,c,tot,counts,⟨t,ρ,fun i => g (tag i,false),fun i => g (tag i,true),?_⟩,
    f,f.injective.injOn,?_⟩
  · intro x y le
    simp only [c,if_pos le,ink]
    cases (t x && t y) <;> rfl
  have rigid (x) (hx : x ∈ X) (y) (hy : y ∈ X) (xy : G x y)
      (u) (hu : u ∈ X) (v) (hv : v ∈ X) (uv : G u v)
      (a : ρ (f x) ≤ ρ (f y)) (b : ρ (f u) ≤ ρ (f v))
      (same : c (f x) (f y) = c (f u) (f v)) : x = u ∧ y = v := by
    rw [colour _ _ a,colour _ _ b] at same
    obtain ⟨eq,flag⟩ := Prod.mk.inj (g.injective same)
    obtain rfl := Option.some.inj eq
    exact ⟨rfl,slots _ hx y hy v hv xy uv (mono _ _ a) (mono _ _ b) flag⟩
  intro x hx y hy xy u hu v hv uv same
  rcases le_total (ρ (f x)) (ρ (f y)) with a|a <;>
    rcases le_total (ρ (f u)) (ρ (f v)) with b|b
  · exact .inl (rigid x hx y hy xy u hu v hv uv a b same)
  · exact .inr (rigid x hx y hy xy v hv u hu (sym _ _ uv) a b (same.trans (sc ..)))
  · exact .inr (rigid y hy x hx (sym _ _ xy) u hu v hv uv a b ((sc ..).trans same)).symm
  · exact .inl (rigid y hy x hx (sym _ _ xy) v hv u hu (sym _ _ uv) a b
      (((sc ..).trans same).trans (sc ..))).symm

theorem model_iff (sym : ∀ x y, G x y → G y x) :
    (∃ s r, Slot X G s r) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∀ n ≥ Fintype.card W, InModel X G k n := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact realize_slot sym ok
  rintro ⟨_,_,all⟩
  obtain ⟨_,_,_,_,⟨_,_,_,_,h⟩,cp⟩ := all _ le_rfl
  exact pull_slot h cp
end Rainbow.Joint
