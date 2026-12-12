import Rainbow.Dichotomy
import Rainbow.JointRoot

/-! Three parallel routes and linear growth. Edge labels may occur in
either orientation. No density assumption is used for the linear test. -/
namespace Rainbow.Joint
open Finset Filter Routes Barrier
open scoped Classical
variable {W E : Type*} {a b : E → W}

/-- Every edge index is counted once, including parallel and reversed indices. -/
def Parallel (a b : E → W) (i : E) (x y : W) : Prop :=
  (a i = x ∧ b i = y) ∨ (a i = y ∧ b i = x)

def Multiplicity (a b : E → W) (m : ℕ) (x y : W) : Prop :=
  ∃ I : Finset E, m ≤ I.card ∧ ∀ i ∈ I, Parallel a b i x y

def Triple (a b : E → W) (i : E) := Multiplicity a b 3 (a i) (b i)

def TripleBip (a b : E → W) : Prop :=
  ∃ s : W → Bool, ∀ i, Triple a b i → s (a i) ≠ s (b i)

def CubeLower {V : Type*} [Fintype V] (G : V → V → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
    Graph.Universal univ G k N → cubeScale k / D < N

def AboveLinear {V : Type*} [Fintype V] (G : V → V → Prop) : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Graph.Universal univ G k N → C*k < N

theorem reverse_parallel {x y : W} {i : E} (h : Parallel a b i x y) :
    Parallel a b i y x := Or.symm h

theorem reverse_multiple {m : ℕ} {x y : W} (h : Multiplicity a b m x y) :
    Multiplicity a b m y x := by
  obtain ⟨I,n,good⟩ := h
  exact ⟨I,n,fun i hi => reverse_parallel (good i hi)⟩

variable [Fintype W] [Fintype E]

/-- The bipartite lower bound also works for a sparse or disconnected base.
We use the two copies of the base vertex set from Barrier.bipartite_branch
and take the forcing half of the rectangle theorem directly. -/
theorem bipartite_lower (bi : Bip a b) : CubeLower (Adj a b) := by
  obtain ⟨s,good⟩ := bi
  let f : W → W ⊕ W := fun x => if s x then .inl x else .inr x
  let l := fun i => if s (a i) then a i else b i
  let r := fun i => if s (a i) then b i else a i
  have split (i) : (f (a i) = .inl (l i) ∧ f (b i) = .inr (r i)) ∨
      (f (a i) = .inr (r i) ∧ f (b i) = .inl (l i)) := by
    have d := good i
    cases x : s (a i) <;> cases y : s (b i) <;> simp [f,l,r,x,y] at d ⊢
  let g := Sum.map f (id : E → E)
  have fi : Function.Injective f := by
    intro x y h
    have e (w) : Sum.elim id id (f w) = w := by unfold f; split <;> rfl
    exact (e x).symm.trans ((congrArg (Sum.elim id id) h).trans (e y))
  have gi : Function.Injective g := by
    rintro (x|x) (y|y) h <;> simp [g,fi.eq_iff] at h ⊢ <;> exact h
  have adj (x y) (h : Adj a b x y) : Sub l r (g x) (g y) := by
    have step (i) (w) (hw : w = a i ∨ w = b i) :
        f w = .inl (l i) ∨ f w = .inr (r i) := by
      rcases hw with rfl|rfl <;> rcases split i with h|h <;> simp [h]
    rcases x with x|x <;> rcases y with y|y
    · exact False.elim h
    · exact step y x h
    · exact step x y h
    exact False.elim h
  let d := cost W W E
  have dp := divisor_pos d
  refine ⟨divisor d,dp,?_⟩
  filter_upwards [subdivision_budget (A:=W) (B:=W) (E:=E)
    (Fintype.card W) (Fintype.card W) d] with k low
  intro N universal
  have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply (Nat.floor_lt (by positivity)).mp
  by_contra! le
  obtain ⟨_,w,_,ws,_,hit⟩ := low
  obtain ⟨c,sc,m,no⟩ := universal _ le w ws
  obtain ⟨h,inj,rain⟩ := routed_copy sc (hit c ⟨sc,m⟩
    (fun _ _ => False) (fun _ _ => False) (fun _ _ => Iff.rfl)
    (by simp [volume,Book.count,Book.sel]) (by simp [volume,Book.count,Book.sel])
    l r le_rfl le_rfl le_rfl)
  apply no
  refine ⟨h ∘ g,fun _ _ _ _ e => gi (inj (mem_univ _) (mem_univ _) e),?_⟩
  intro x _ y _ xy u _ v _ uv eq
  simpa only [gi.eq_iff] using rain _ (mem_univ _) _ (mem_univ _) (adj x y xy)
    _ (mem_univ _) _ (mem_univ _) (adj u v uv) eq

theorem beyond_linear {G : W → W → Prop} (h : CubeLower G) : AboveLinear G := by
  obtain ⟨D,pos,ev⟩ := h
  intro C
  have grow : ∀ᶠ k : ℕ in atTop, (C:ℝ)*D < (k:ℝ)^((1:ℝ)/3) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (((C:ℝ)*D)^3))] with k lt
    by_contra! no
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) no 3
    rw [← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact (not_le_of_gt lt) h
  filter_upwards [ev,grow,eventually_ge_atTop 1] with k good big kp
  intro N univN
  have low := good N univN
  have step : cubeScale k = (k:ℝ) * (k:ℝ)^((1:ℝ)/3) := by
    unfold cubeScale
    rw [show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add (by positivity : (0:ℝ) < k),Real.rpow_one]
  rw [step,div_lt_iff₀ (by positivity : 0 < (D:ℝ))] at low
  have smaller : (C:ℝ)*k < N := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg D : (0:ℝ) ≤ D)
    linarith only [low,mul_lt_mul_of_pos_left big (by positivity : (0:ℝ) < k)]
  exact_mod_cast smaller

theorem exclusive {G : W → W → Prop} (lo : Linear8 univ G) (hi : AboveLinear G) : False := by
  obtain ⟨_,_,ev⟩ := lo
  obtain ⟨_,⟨N,least,_,up⟩,gap⟩ := (ev.and (hi 8)).exists
  exact not_lt_of_ge up (gap N least.1)

theorem middle_lower {G : W → W → Prop} (high : Middle G) : CubeLower G := by
  obtain ⟨L,pos,ev⟩ := high
  refine ⟨L,pos,?_⟩
  filter_upwards [ev] with k good
  obtain ⟨_,least,low,_⟩ := good
  exact fun _ h => low.trans_le (Nat.cast_le.mpr (least.2 h))

theorem local_triple (ne : ∀ i, a i ≠ b i) (h : Local univ (Adj a b)) :
    TripleBip a b := by
  obtain ⟨s,r,ok⟩ := h
  refine ⟨fun x => s (.inl x),?_⟩
  intro i many eq
  have impossible (x y : W) (xy : x ≠ y) (side : s (.inl x) = s (.inl y))
      (le : r (.inl x) ≤ r (.inl y)) (mult : Multiplicity a b 3 x y) : False := by
    obtain ⟨I,sz,edges⟩ := mult
    let Z := I.image (Sum.inr : E → W ⊕ E)
    have cz : Z.card = I.card := card_image_of_injective _ Sum.inr_injective
    have bound := ok (.inl x) (mem_univ _) Z (subset_univ _) (by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have ab : Adj a b (.inr j) (.inl x) ∧ Adj a b (.inr j) (.inl y) := by
        rcases edges j hj with e|e <;> simp [Adj,e]
      exact ⟨ab.1,.inl y,mem_univ _,fun e => xy (Sum.inl.inj e.symm),side,le,ab.2⟩)
    split at bound <;> omega
  rcases le_total (r (.inl (a i))) (r (.inl (b i))) with le|le
  · exact impossible _ _ (ne i) eq le many
  exact impossible _ _ (ne i).symm eq.symm le (reverse_multiple many)

theorem linear_base (bad : ¬ Local univ (Adj a b)) : Linear8 univ (Adj a b) := by
  have sym : ∀ x y, Adj a b x y → Adj a b y x := by
    rintro (x|x) (y|y) <;> simp [Adj]
  exact linear_of_nonlocal sym (by rintro (x|x) <;> simp [Adj]) bad

/-- Only the pairs of multiplicity at least three are tested. -/
theorem triple_obstruction (ne : ∀ i, a i ≠ b i) (bad : ¬ TripleBip a b) :
    Linear8 univ (Adj a b) :=
  linear_base (fun h => bad (local_triple ne h))

theorem triple_dichotomy (ne : ∀ i, a i ≠ b i) (thick : ∀ i, Triple a b i) :
    (Linear8 univ (Adj a b) ↔ ¬ Bip a b) ∧
    (AboveLinear (Adj a b) ↔ Bip a b) ∧
    (CubeLower (Adj a b) ↔ Bip a b) ∧
    (Dense a b → (Middle (Adj a b) ↔ Bip a b)) := by
  have down (bad : ¬ Bip a b) : Linear8 univ (Adj a b) :=
    triple_obstruction ne (fun ⟨s,ok⟩ => bad ⟨s,fun i => ok i (thick i)⟩)
  have up (h : Bip a b) : AboveLinear (Adj a b) := beyond_linear (bipartite_lower h)
  have back (h : AboveLinear (Adj a b)) : Bip a b :=
    Classical.byContradiction (fun bad => exclusive (down bad) h)
  exact ⟨⟨fun l bi => exclusive l (up bi),down⟩,⟨back,up⟩,
    ⟨fun h => back (beyond_linear h),bipartite_lower⟩,
    fun dense => ⟨fun h => back (beyond_linear (middle_lower h)),
      fun bi => bipartite_branch bi dense⟩⟩

end Rainbow.Joint
