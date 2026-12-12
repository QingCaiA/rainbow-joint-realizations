import Rainbow.Graph

namespace Rainbow.Joint
open Finset

/-- An edge spends one slot at its earlier endpoint. The second slot
is available only when both endpoints belong to the true side. -/
def Slot {W : Type*} (X : Finset W) (G : W → W → Prop) (s : W → Bool)
    (r : W → ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, G x y → G x z → r x ≤ r y → r x ≤ r z →
    (s x && s y) = (s x && s z) → y = z

end Rainbow.Joint
