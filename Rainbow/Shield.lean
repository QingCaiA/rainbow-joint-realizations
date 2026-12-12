import Mathlib.Data.Fintype.Sum
import Rainbow.Spines
namespace Rainbow.Book
variable {C X Y I : Type*} [LinearOrder X] [LinearOrder I]
def Format (u : X → I) (v' : Y → I) (p : X → C) (d : Y → C) (f : X → Y → C) :=
  ∀ x y, f x y = p x ∨ (u x = v' y ∧ f x y = d y)

noncomputable def paint (p : X → C) (v' : Y → I) (q' : I → C) (f : X → Y → C)
    (x y : X ⊕ Y) : C :=
  Sum.elim (fun a => Sum.elim (fun b => p (min a b)) (f a) y)
    (fun a => Sum.elim (fun b => f b a) (fun b => q' (min (v' a) (v' b))) y) x

theorem paint_sym (p : X → C) (v' : Y → I) (q' : I → C) (f : X → Y → C)
    (x y : X ⊕ Y) : paint p v' q' f x y = paint p v' q' f y x := by
  cases x <;> cases y <;> simp [paint,min_comm]

end Rainbow.Book
