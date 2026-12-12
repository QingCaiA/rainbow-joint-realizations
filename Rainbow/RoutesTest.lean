import Rainbow.Lift

/-! Local implications for mixed multiplicities and for arbitrary targets.
A direct edge consumes one of the same positions as a two-edge path. -/
namespace Rainbow.Joint
open Finset Routes Barrier
open scoped Classical
variable {W V E : Type*} {a b : E → W} {X : Finset V} {G : V → V → Prop}

/-- A constraint on an unordered pair. Only arities two and three are
needed. If endpoints coincide the caller must omit this constraint. -/
def Check (m : ℕ) (i j : Bool) : Prop :=
  i = j → m ≤ if i then 2 else 1

/-- The direct edge (if present) and all length-two paths count.
We number routes by the first vertex reached from x. -/
def Short (X : Finset V) (G : V → V → Prop) (m : ℕ) (x y : V) : Prop :=
  x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ∃ Z : Finset V, Z ⊆ X ∧ m ≤ Z.card ∧
    ∀ z ∈ Z, G z x ∧ (z = y ∨ G z y)

def Feasible (X : Finset V) (G : V → V → Prop) :=
  ∃ s : V → Bool, ∀ m x y, Short X G m x y → Check m (s x) (s y)

private lemma oriented {s : V → Bool} {r : V → ℕ}
    (sym : ∀ x y, G x y → G y x) (h : Slot X G s r)
    {x y : V} {m : ℕ} (pack : Short X G m x y) (le : r x ≤ r y) :
    Check m (s x) (s y) := by
  rintro eq
  obtain ⟨hx,hy,ne,Z,sub,big,inc⟩ := pack
  have up (z) (hz : z ∈ Z) : r x ≤ r z := by
    obtain ⟨zx,zy⟩ := inc z hz
    rcases zy with rfl|zy
    · exact le
    by_contra! bad
    exact ne (h z (sub hz) x hx y hy zx zy bad.le (bad.le.trans le) (by rw [eq]))
  let T : Finset Bool := if s x then univ else {false}
  have size : T.card = if s x then 2 else 1 := by cases e : s x <;> simp [T,e]
  rw [← size]
  refine big.trans (card_le_card_of_injOn (fun z => s x && s z) ?_ ?_)
  · intro z _
    cases e : s x <;> simp [T,e]
  intro z hz w hw e
  exact h x hx z (sub hz) w (sub hw) (sym _ _ (inc z hz).1) (sym _ _ (inc w hw).1)
    (up z hz) (up w hw) e

theorem turn {x y : V} {m : ℕ} (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (pack : Short X G m x y) : Short X G m y x := by
  obtain ⟨hx,hy,ne,Z,sub,big,inc⟩ := pack
  let f := Equiv.swap x y
  refine ⟨hy,hx,ne.symm,Z.image f,?_,by rw [card_image_of_injective _ f.injective]; exact big,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have ux : u ≠ x := by rintro rfl; exact loop _ (inc _ hu).1
    by_cases uy : u = y
    · simpa [f,uy] using hx
    rw [show f u = u from Equiv.swap_apply_of_ne_of_ne ux uy]
    exact sub hu
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨ux,uy⟩ := inc u hu
  by_cases e : u = y
  · subst u
    simp [f,sym _ _ ux]
  have d : u ≠ x := by rintro rfl; exact loop _ ux
  rw [show f u = u from Equiv.swap_apply_of_ne_of_ne d e]
  exact ⟨uy.resolve_left e,.inr ux⟩

theorem check_slot {s : V → Bool} {r : V → ℕ}
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x) (h : Slot X G s r)
    {x y : V} {m : ℕ} (pack : Short X G m x y) : Check m (s x) (s y) := by
  rcases le_total (r x) (r y) with le|le
  · exact oriented sym h pack le
  intro eq
  rw [eq]
  exact oriented sym h (turn sym loop pack) le eq.symm

theorem check_failure [DecidableEq V] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (bad : ¬ Feasible X G) : Linear8 X G := by
  apply linear sym loop
  rintro ⟨_,s,r,h⟩
  exact bad ⟨s,fun _ _ _ => check_slot sym loop h⟩

theorem forced_roles {i j k : Bool} (a : Check 3 i j) (b : Check 3 i k)
    (c : Check 2 j k) : i = false ∧ j = true ∧ k = true := by
  cases i <;> cases j <;> cases k <;> simp_all [Check]

/-- A centre in one two-spoke configuration is a tip in a second.
The route sets need not be disjoint between the six tests. -/
theorem glued [DecidableEq V] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    {x y z u v : V} (xy : Short X G 3 x y) (xz : Short X G 3 x z)
    (yz : Short X G 2 y z) (ux : Short X G 3 u x) (uv : Short X G 3 u v)
    (xv : Short X G 2 x v) : Linear8 X G := by
  apply check_failure sym loop
  rintro ⟨s,h⟩
  have f := forced_roles (h _ _ _ xy) (h _ _ _ xz) (h _ _ _ yz)
  have g := forced_roles (h _ _ _ ux) (h _ _ _ uv) (h _ _ _ xv)
  exact Bool.false_ne_true (f.1.symm.trans g.2.1)

def Legal (a b : E → W) (s : W → Bool) : Prop :=
  ∀ m x y, x ≠ y → Multiplicity a b m x y → Check m (s x) (s y)

def Forced (a b : E → W) (x y : W) : Prop := ∀ s, Legal a b s → s x ≠ s y

theorem direct {x y : W} (ne : x ≠ y) (m : Multiplicity a b 3 x y) : Forced a b x y := by
  intro s ok eq
  have h := ok 3 x y ne m eq
  split at h <;> omega

theorem chain {x y z w : W} (h : Forced a b x y) (l : Forced a b y z)
    (r : Forced a b z w) : Forced a b x w := by
  intro s ok
  have u := h s ok
  have v := l s ok
  have t := r s ok
  have e : ∀ i j k l : Bool, i ≠ j → j ≠ k → k ≠ l → i ≠ l := by decide
  exact e _ _ _ _ u v t

private lemma rectangle_rule (i j u v : Bool)
    (fst : Check 2 i j) (snd : Check 2 u v) (l : i ≠ u) (r : j ≠ v) : i ≠ j := by
  revert i j u v
  unfold Check
  decide

/-- Two opposite double pairs. The other two sides need only be forced,
so the same operation can be applied repeatedly. -/
theorem rectangle_rule_forced {x y u v : W} (xy : x ≠ y) (uv : u ≠ v)
    (lo : Multiplicity a b 2 x y) (hi : Multiplicity a b 2 u v)
    (l : Forced a b x u) (r : Forced a b y v) : Forced a b x y :=
  fun s ok => rectangle_rule _ _ _ _ (ok 2 x y xy lo) (ok 2 u v uv hi) (l s ok) (r s ok)

def Covered (a b : E → W) :=
  ∀ i, Triple a b i ∨ (Multiplicity a b 2 (a i) (b i) ∧
    ∃ u v, u ≠ v ∧ Multiplicity a b 2 u v ∧
      Multiplicity a b 3 (a i) u ∧ Multiplicity a b 3 (b i) v)

private lemma no_loop (ne : ∀ i, a i ≠ b i) {x y : W}
    (m : Multiplicity a b 3 x y) : x ≠ y := by
  obtain ⟨I,sz,h⟩ := m
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  intro eq
  rcases h i hi with e|e <;> apply ne i <;> simp [e,eq]

theorem covered_forces (ne : ∀ i, a i ≠ b i) (cover : Covered a b) :
    ∀ i, Forced a b (a i) (b i) := by
  intro i
  rcases cover i with triple|⟨lo,u,v,uv,hi,l,r⟩
  · exact direct (ne i) triple
  exact rectangle_rule_forced (ne i) uv lo hi (direct (no_loop ne l) l) (direct (no_loop ne r) r)

variable [Fintype W] [Fintype E]

theorem legal_of_slots (pass : ∃ s r, Slot univ (Adj a b) s r) : ∃ s, Legal a b s := by
  obtain ⟨s,r,h⟩ := pass
  have sym : ∀ x y, Adj a b x y → Adj a b y x := by rintro (x|x) (y|y) <;> simp [Adj]
  have loop : ∀ x, ¬ Adj a b x x := by rintro (x|x) <;> simp [Adj]
  refine ⟨fun x => s (.inl x),?_⟩
  rintro m x y ne ⟨I,sz,edges⟩
  refine check_slot sym loop h (x:=.inl x) (y:=.inl y)
    ⟨mem_univ _,mem_univ _,fun e => ne (Sum.inl.inj e),I.image Sum.inr,subset_univ _,
      by rwa [card_image_of_injective _ Sum.inr_injective],?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  rcases edges i hi with e|e <;> simp [Adj,e]

theorem mixed (complete : (∃ s, Legal a b s) → Bip a b) :
    (Linear8 univ (Adj a b) ↔ ¬ Bip a b) ∧
    (AboveLinear (Adj a b) ↔ Bip a b) ∧
    (CubeLower (Adj a b) ↔ Bip a b) ∧
    (Dense a b → (Middle (Adj a b) ↔ Bip a b)) := by
  have down (bad : ¬ Bip a b) : Linear8 univ (Adj a b) :=
    layered_obstruction (fun h => bad (complete (legal_of_slots (lift_layered h))))
  have up (h : Bip a b) : AboveLinear (Adj a b) := beyond_linear (bipartite_lower h)
  have back (h : AboveLinear (Adj a b)) : Bip a b :=
    Classical.byContradiction (fun bad => exclusive (down bad) h)
  exact ⟨⟨fun l bi => exclusive l (up bi),down⟩,⟨back,up⟩,
    ⟨fun h => back (beyond_linear h),bipartite_lower⟩,
    fun dense => ⟨fun h => back (beyond_linear (middle_lower h)),
      fun bi => bipartite_branch bi dense⟩⟩

theorem covered_dichotomy (ne : ∀ i, a i ≠ b i) (cover : Covered a b) :
    (Linear8 univ (Adj a b) ↔ ¬ Bip a b) ∧
    (AboveLinear (Adj a b) ↔ Bip a b) ∧
    (CubeLower (Adj a b) ↔ Bip a b) ∧
    (Dense a b → (Middle (Adj a b) ↔ Bip a b)) :=
  mixed (fun ⟨s,h⟩ => ⟨s,fun i => covered_forces ne cover i s h⟩)
end Rainbow.Joint
