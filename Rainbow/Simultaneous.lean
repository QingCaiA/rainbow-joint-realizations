import Rainbow.Graph
import Rainbow.AnyBudget

/-! A single realizable vector forces a rainbow copy of each allowed pattern.
The vector is chosen before the target graph and before the colouring.
Different target graphs may use different embeddings. -/

namespace Rainbow
open Filter Finset

def Matches {k n : ℕ} (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ i, mass c univ {i} = 2*w i

end Rainbow
