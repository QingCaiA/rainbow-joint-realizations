import Rainbow.Counts
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

open Finset
namespace Rainbow.Tiers
variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C]

def Template (p : ℕ) (c : V → V → C) : Prop :=
  ∃ (Y : Finset V) (f : V → ℕ), (Y.image f).card ≤ p ∧
    (∀ x, x ∉ Y → ∀ y ∈ Y, ∀ z ∈ Y, f y = f z → c x y = c x z) ∧
    (∀ l, 3 ≤ l → ¬ RingIn c Y ∅ l) ∧ (∀ l, 3 ≤ l → ¬ RingIn c (univ \ Y) ∅ l)

def Exact {k n : ℕ} (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ i, mass c univ {i} = 2*w i

def Universal (p k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Exact w c ∧ Template p c

end Rainbow.Tiers
