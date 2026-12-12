import Rainbow.Double

/-! Exact projection of the ordered endpoint condition to a subdivision.
The equivalence is between finite tests, without a forcing converse. -/
namespace Rainbow.Joint
open Finset Routes
open scoped Classical
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}

private lemma refine_order (r : W → ℕ) :
    ∃ ρ : W → ℕ, Function.Injective ρ ∧ ∀ x y, ρ x ≤ ρ y → r x ≤ r y := by
  let e := Fintype.equivFin W
  let ρ (x) := r x * Fintype.card W + (e x).val
  have mono (x y) (h : ρ x ≤ ρ y) : r x ≤ r y := by
    by_contra! bad
    have le := Nat.mul_le_mul_right (Fintype.card W) bad
    rw [Nat.succ_mul] at le
    unfold ρ at h
    omega
  refine ⟨ρ,?_,mono⟩
  intro x y h
  have eq := le_antisymm (mono x y h.le) (mono y x h.ge)
  unfold ρ at h
  rw [eq] at h
  exact e.injective (Fin.ext (Nat.add_left_cancel h))

omit [Fintype E] in
private lemma two_bits (T : Finset E) (side : Bool)
    (small : T.card ≤ if side then 2 else 1) :
    ∃ f : E → Bool, ∀ i ∈ T, ∀ j ∈ T, (side && f i) = (side && f j) → i = j := by
  cases side
  · exact ⟨fun _ => false,fun i hi j hj _ => card_le_one.mp small i hi j hj⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=↥T) (β:=Bool)
    (by simpa using small)
  let f := fun i => if h : i ∈ T then g ⟨i,h⟩ else false
  refine ⟨f,?_⟩
  intro i hi j hj eq
  simp only [Bool.true_and,f,dif_pos hi,dif_pos hj] at eq
  exact congrArg Subtype.val (g.injective eq)

/-- Cross edges get an early true midpoint, and edges inside a side
get a midpoint between their endpoints. The earlier endpoint spends
one of its available slots on each such midpoint. -/
theorem lift_layered (h : Layered a b) : ∃ s r, Slot univ (Adj a b) s r := by
  obtain ⟨s,r,lim⟩ := h
  obtain ⟨ρ,inj,mono⟩ := refine_order r
  let u (i) := if ρ (a i) ≤ ρ (b i) then a i else b i
  let v (i) := if ρ (a i) ≤ ρ (b i) then b i else a i
  have order (i) : ρ (u i) ≤ ρ (v i) ∧ Parallel a b i (u i) (v i) := by
    by_cases le : ρ (a i) ≤ ρ (b i)
    · simp [u,v,le,Parallel]
    simp [u,v,le,Parallel,(not_le.mp le).le]
  have ends (i x) (e : x = a i ∨ x = b i) : x = u i ∨ x = v i := by
    rcases (order i).2 with p|p <;> rcases e with e|e <;> simp [e,p]
  let same (i) := u i ≠ v i ∧ s (u i) = s (v i)
  let T (x) := univ.filter fun i => u i = x ∧ same i
  have small (x) : (T x).card ≤ if s x then 2 else 1 := by
    apply lim x
    intro i hi
    obtain ⟨_,eq,ne,side⟩ := mem_filter.mp hi
    rw [← eq]
    exact ⟨v i,ne,side,mono _ _ (order i).1,(order i).2⟩
  choose bit distinct using fun x => two_bits (T x) (s x) (small x)
  let hue (i) := if same i then bit (u i) i else true
  let time (i) := if same i then 2 * ρ (u i) + 2 else 0
  let start (x) := 2 * ρ x + 1
  have later (i x) (e : x = a i ∨ x = b i) (le : start x ≤ time i) :
      i ∈ T x ∧ hue i = bit x i := by
    have hs : same i := by
      by_contra no
      simp [time,start,no] at le
    have xu : x = u i := by
      rcases ends i x e with p|p
      · exact p
      have lt := lt_of_le_of_ne (order i).1 (fun eq => hs.1 (inj eq))
      simp only [start,time,p,if_pos hs] at le
      omega
    simp [T,hue,hs,xu]
  have earlier (i x) (e : x = a i ∨ x = b i) (le : time i ≤ start x) (hs : same i) :
      x = v i := by
    rcases ends i x e with p|p
    · simp only [start,time,p,if_pos hs] at le
      omega
    exact p
  refine ⟨Sum.elim s hue,Sum.elim start time,?_⟩
  rintro (x|i) _ (y|j) _ (z|k) _ e f le lf eq <;>
    simp only [Adj,Sum.elim_inl,Sum.elim_inr] at e f le lf eq <;> try contradiction
  · obtain ⟨hj,bj⟩ := later j x e le
    obtain ⟨hk,bk⟩ := later k x f lf
    rw [bj,bk] at eq
    exact congrArg Sum.inr (distinct x j hj k hk eq)
  by_cases hs : same i
  · exact congrArg Sum.inl ((earlier i y e le hs).trans (earlier i z f lf hs).symm)
  simp only [hue,if_neg hs,Bool.true_and] at eq
  apply congrArg Sum.inl
  rcases ends i y e with p|p <;> rcases ends i z f with q|q
  · exact p.trans q.symm
  · rw [p,q] at eq ⊢
    exact Classical.byContradiction fun ne => hs ⟨ne,eq⟩
  · rw [p,q] at eq ⊢
    exact Classical.byContradiction fun ne => hs ⟨Ne.symm ne,eq.symm⟩
  exact p.trans q.symm

theorem slots_iff_layered : (∃ s r, Slot univ (Adj a b) s r) ↔ Layered a b := by
  refine ⟨?_,lift_layered⟩
  rintro ⟨_,_,h⟩
  have sym : ∀ x y, Adj a b x y → Adj a b y x := by
    rintro (x|x) (y|y) <;> simp [Adj]
  exact local_iff_layered.mp (local_of_slot sym h)

private lemma no_edges_cycle {V : Type*} {G : V → V → Prop} {X : Finset V}
    (indep : ∀ x ∈ X, ∀ y ∈ X, ¬ G x y) : ¬ Tiers.HasCycle G X := by
  rintro ⟨_,_,sz,_,_,step⟩
  exact indep _ (step 0 (by omega)).1 _ (step 1 (by omega)).1 (step 0 (by omega)).2

/-- The two independent sets already give the ordered partition for every base. -/
theorem ordered_subdivision : Graph.OrderedSplit univ (Adj a b) := by
  let L := univ.image (Sum.inr : E → W ⊕ E)
  have left (x) (hx : x ∈ L) : ∃ i, x = Sum.inr i := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  have independent : ∀ x ∈ L, ∀ y ∈ L, ¬ Adj a b x y := by
    intro x hx y hy
    obtain ⟨_,rfl⟩ := left _ hx
    obtain ⟨_,rfl⟩ := left _ hy
    exact id
  have right (x) (hx : x ∈ univ \ L) : ∃ u, x = Sum.inl u := by
    rcases x with x|i
    · exact ⟨x,rfl⟩
    exact ((mem_sdiff.mp hx).2 (mem_image_of_mem _ (mem_univ i))).elim
  refine ⟨L,subset_univ _,no_edges_cycle independent,no_edges_cycle ?_,?_⟩
  · intro x hx y hy
    obtain ⟨_,rfl⟩ := right _ hx
    obtain ⟨_,rfl⟩ := right _ hy
    exact id
  rintro T sub ⟨x,hx⟩
  refine ⟨x,hx,fun y hy _ _ e _ => (independent x (sub hx) y (sub hy) e).elim,?_⟩
  obtain ⟨i,rfl⟩ := left _ (sub hx)
  rintro (u|u) _ (v|v) _ (w|w) _ e f g <;>
    simp only [Adj,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq] at *
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;> rcases g with rfl|rfl <;> simp

theorem joint_iff_layered : JointTest univ (Adj a b) ↔ Layered a b := by
  exact ⟨fun h => slots_iff_layered.mp h.2,fun h => ⟨ordered_subdivision,lift_layered h⟩⟩

theorem layered_upper {k : ℕ} (bad : ¬ Layered a b) (hk : 1 ≤ k) :
    Graph.Universal univ (Adj a b) k (8*k) := by
  have sym : ∀ x y, Adj a b x y → Adj a b y x := by
    rintro (x|x) (y|y) <;> simp [Adj]
  exact upper sym (fun h => bad (joint_iff_layered.mp h)) hk

end Rainbow.Joint
