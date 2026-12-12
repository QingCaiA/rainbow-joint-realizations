import Rainbow.Basic

/-! Forests after deleting two vertices. -/
namespace Rainbow.Defect
open Finset
variable {W : Type*}

def TriangleFree (G : W → W → Prop) (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G x y → G x z → G y z → False

/-- Every nonempty subset of the remaining vertices contains a vertex
with at most one neighbour in that subset. -/
def ThinRest [DecidableEq W] (G : W → W → Prop) (S : Finset W) (a b : W) : Prop :=
  ∀ T ⊆ (S.erase a).erase b, T.Nonempty → ∃ x ∈ T,
    ∀ y ∈ T, ∀ z ∈ T, G x y → G x z → y = z

end Rainbow.Defect
