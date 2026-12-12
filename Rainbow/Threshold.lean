import Rainbow.RoutesTest
import Rainbow.Upper

/-! Turn statements about all qualifying starts into results about the
least one. The elementary degree proof adapts Barrier.subdivision_degree. -/
open Finset
namespace Rainbow.Joint
open Barrier Filter
open scoped Classical
open Routes
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}

theorem degree_two (ne : ∀ i, a i ≠ b i) {i : E}
    (ht : Multiplicity a b 2 (a i) (b i)) [DecidableRel (Adj a b)] :
    Graph.DegeneracyTwo (Adj a b) univ := by
  classical
  constructor
  · intro T _ nt
    by_cases yes : ∃ j : E, Sum.inr j ∈ T
    · obtain ⟨j,hj⟩ := yes
      have sm : T.filter (Adj a b (.inr j)) ⊆ {.inl (a j),.inl (b j)} := by
        rintro (x|x) hx <;> simp [Adj] at hx ⊢
        exact hx.2
      exact ⟨_,hj,(card_le_card sm).trans ((card_insert_le _ _).trans (by simp))⟩
    obtain ⟨x,hx⟩ := nt
    refine ⟨x,hx,?_⟩
    have empty : T.filter (Adj a b x) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨yt,h⟩ := mem_filter.mp hy
      rcases x with x|x
      · rcases y with y|y
        · exact h
        exact yes ⟨y,yt⟩
      exact yes ⟨x,hx⟩
    simp [empty]
  obtain ⟨I,sz,edges⟩ := ht
  let T : Finset (W ⊕ E) := insert (.inl (a i)) (insert (.inl (b i)) (I.image Sum.inr))
  have ends (j) (hj : j ∈ I) :
      Adj a b (.inl (a i)) (.inr j) ∧ Adj a b (.inl (b i)) (.inr j) ∧
      Adj a b (.inr j) (.inl (a i)) ∧ Adj a b (.inr j) (.inl (b i)) := by
    rcases edges j hj with e|e <;> simp [Adj,e]
  obtain ⟨j,hj,l,hl,d⟩ := one_lt_card.mp (show 1 < I.card by omega)
  have mid (j) (hj : j ∈ I) : Sum.inr j ∈ T := by simp [T,hj]
  refine ⟨T,subset_univ _,⟨_,mem_insert_self ..⟩,?_⟩
  intro x hx
  apply one_lt_card.mpr
  simp only [T,mem_insert] at hx
  rcases hx with rfl|rfl|h
  · exact ⟨_,mem_filter.mpr ⟨mid j hj,(ends j hj).1⟩,_,mem_filter.mpr
      ⟨mid l hl,(ends l hl).1⟩,fun e => d (Sum.inr.inj e)⟩
  · exact ⟨_,mem_filter.mpr ⟨mid j hj,(ends j hj).2.1⟩,_,mem_filter.mpr
      ⟨mid l hl,(ends l hl).2.1⟩,fun e => d (Sum.inr.inj e)⟩
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact ⟨_,mem_filter.mpr ⟨by simp [T],(ends w hw).2.2.1⟩,_,
    mem_filter.mpr ⟨by simp [T],(ends w hw).2.2.2⟩,fun e => ne i (Sum.inl.inj e)⟩



theorem four_cycle (ne : ∀ i, a i ≠ b i) {i : E}
    (two : Multiplicity a b 2 (a i) (b i)) : Tiers.HasCycle (Adj a b) univ := by
  obtain ⟨I,sz,edges⟩ := two
  obtain ⟨u,hu,v,hv,d⟩ := one_lt_card.mp (show 1 < I.card by omega)
  let f : ℕ → W ⊕ E := fun n =>
    if n = 1 then .inr u else if n = 2 then .inl (b i) else
      if n = 3 then .inr v else .inl (a i)
  refine ⟨4,f,by decide,rfl,?_,?_⟩
  · intro j hj k hk eq
    have := mem_range.mp hj
    have := mem_range.mp hk
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [f,d,d.symm,ne i,(ne i).symm] at eq ⊢
  intro j hj
  refine ⟨mem_univ _,?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · rcases edges u hu with e|e <;> simp [Adj,f,e]
  · rcases edges u hu with e|e <;> simp [Adj,f,e]
  · rcases edges v hv with e|e <;> simp [Adj,f,e]
  rcases edges v hv with e|e <;> simp [Adj,f,e]

def ThetaLinear {V : Type*} [Fintype V] (G : V → V → Prop) :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {m | Graph.Universal univ G k m} N ∧ k ≤ C*N ∧ N ≤ C*k

def Superlinear {V : Type*} [Fintype V] (G : V → V → Prop) :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {m | Graph.Universal univ G k m} N ∧ C*k < N

theorem cyclic_upper {V : Type*} [Fintype V] {G : V → V → Prop}
    (cyc : Tiers.HasCycle G univ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {m | Graph.Universal univ G k m} N ∧ (N:ℝ) ≤ M*Tiers.scale 0 k := by
  obtain ⟨M,pos,ev⟩ := Tiers.upper 0
  refine ⟨M,pos,?_⟩
  filter_upwards [ev] with k h
  obtain ⟨L,bound,ok⟩ := h
  have up : Graph.Universal univ G k L := by
    intro n hn w hw
    obtain ⟨c,ex,template⟩ := ok n hn w hw
    refine ⟨c,ex.1,ex.2,?_⟩
    intro cp
    obtain ⟨R,_,_,no,f,size,_⟩ := Tiers.copy_split template cp
    have emp : R = ∅ := by simpa using (card_eq_zero.mp (Nat.eq_zero_of_le_zero size))
    rw [emp,sdiff_empty] at no
    exact no cyc
  have ex : ∃ m, Graph.Universal univ G k m := ⟨_,up⟩
  exact ⟨_,Nat.isLeast_find ex,(Nat.cast_le.mpr (Nat.find_min' ex up)).trans bound⟩

theorem least_orders [Nonempty E] (ne : ∀ i, a i ≠ b i) (cover : Covered a b) :
    (ThetaLinear (Adj a b) ↔ ¬ Bip a b) ∧
    (Superlinear (Adj a b) ↔ Bip a b) ∧
    (Dense a b → (Middle (Adj a b) ↔ Bip a b)) := by
  obtain ⟨lo,hi,_,dense⟩ := covered_dichotomy ne cover
  have lin (h : ¬ Bip a b) : ThetaLinear (Adj a b) := by
    obtain ⟨D,_,ev⟩ := lo.mpr h
    refine ⟨D+8,by omega,?_⟩
    filter_upwards [ev] with k ok
    obtain ⟨N,least,low,high⟩ := ok
    exact ⟨N,least,low.trans (Nat.mul_le_mul_right _ (by omega)),
      high.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have sup (h : Bip a b) : Superlinear (Adj a b) := by
    obtain ⟨i⟩ := ‹Nonempty E›
    have two : Multiplicity a b 2 (a i) (b i) := by
      rcases cover i with ⟨I,sz,hI⟩|⟨m,_⟩
      · exact ⟨I,by omega,hI⟩
      exact m
    obtain ⟨_,_,ev⟩ := cyclic_upper (four_cycle ne two)
    intro C
    filter_upwards [ev,hi.mpr h C] with k upper lower
    obtain ⟨N,least,_⟩ := upper
    exact ⟨N,least,lower N least.1⟩
  have excl (l : ThetaLinear (Adj a b)) (u : Superlinear (Adj a b)) : False := by
    obtain ⟨D,_,ev⟩ := l
    obtain ⟨_,⟨N,least,_,upper⟩,M,other,lower⟩ := (ev.and (u D)).exists
    rw [least.unique other] at upper
    exact not_lt_of_ge upper lower
  exact ⟨⟨fun l h => excl l (sup h),lin⟩,
    ⟨fun u => Classical.byContradiction fun h => excl (lin h) u,sup⟩,dense⟩

theorem triple_orders [Nonempty E] (ne : ∀ i, a i ≠ b i) (thick : ∀ i, Triple a b i) :
    (ThetaLinear (Adj a b) ↔ ¬ Bip a b) ∧
    (Superlinear (Adj a b) ↔ Bip a b) ∧
    (Dense a b → (Middle (Adj a b) ↔ Bip a b)) :=
  least_orders ne (fun i => .inl (thick i))

end Rainbow.Joint
