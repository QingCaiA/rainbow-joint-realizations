import Rainbow.Transfer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
namespace Rainbow.Graph
open Finset
variable {W V C : Type*}
abbrev Copy := @Tiers.Copy W V C
abbrev HasCycle := @Tiers.HasCycle W
def Universal (X : Finset W) (G : W → W → Prop) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ¬ Copy c X G

def DegeneracyTwo {W : Type*} (G : W → W → Prop) [DecidableRel G] (X : Finset W) :=
  (∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, (T.filter (G x)).card ≤ 2) ∧
  ∃ T ⊆ X, T.Nonempty ∧ ∀ x ∈ T, 2 ≤ (T.filter (G x)).card

end Rainbow.Graph
