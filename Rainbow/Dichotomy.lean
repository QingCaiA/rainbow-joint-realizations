import Rainbow.Orders
import Rainbow.Extraction

/-! Multiplicities refer to the base multigraph. The subdivided graph
is always simple. The bipartite input is Routes.middle. -/
open Finset Filter
namespace Rainbow.Barrier
open Routes
variable {W E : Type*} [Fintype W] [Fintype E] {a b : E → W}

def Bip (a b : E → W) := ∃ s : W → Bool, ∀ i, s (a i) ≠ s (b i)
def Heavy (a b : E → W) (i : E) :=
  ∃ I : Finset E, 4 ≤ I.card ∧ ∀ j ∈ I,
    (a j = a i ∧ b j = b i) ∨ (a j = b i ∧ b j = a i)
def HeavyBip (a b : E → W) := ∃ s : W → Bool, ∀ i, Heavy a b i → s (a i) ≠ s (b i)
def Dense (a b : E → W) :=
  ∃ (U : Finset W) (I : Finset E), U.Nonempty ∧ (∀ i ∈ I, a i ∈ U ∧ b i ∈ U) ∧
    2*U.card ≤ I.card

omit [Fintype W] [Fintype E] in
lemma heavy_dense {i : E} (h : Heavy a b i) : Dense a b := by
  classical
  obtain ⟨I,sz,edges⟩ := h
  refine ⟨{a i,b i},I,⟨_,mem_insert_self ..⟩,?_,?_⟩
  · intro j hj
    rcases edges j hj with h|h <;> simp [h]
  have := card_insert_le (a i) ({b i} : Finset W)
  rw [card_singleton] at this
  omega

theorem heavy_obstruction (ne : ∀ i, a i ≠ b i) (bad : ¬ HeavyBip a b) :
    Linear univ (Adj a b) := by
  classical
  have sym : ∀ x y, Adj a b x y → Adj a b y x := by
    rintro (x|x) (y|y) <;> simp [Adj]
  apply exact_linear sym (by rintro (x|x) <;> simp [Adj])
  rintro ⟨_,s,ok⟩
  apply bad
  refine ⟨fun x => s (.inl x),?_⟩
  rintro i ⟨I,sz,links⟩ eq
  let T : Finset (W ⊕ E) := {.inl (a i),.inl (b i)}
  let Z := I.image (Sum.inr : E → W ⊕ E)
  have ct : T.card = 2 := by simp [T,ne i]
  have cz : Z.card = I.card := card_image_of_injective _ Sum.inr_injective
  have h := ok (s (.inl (b i))) T Z (subset_univ _) ⟨_,mem_insert_self ..⟩
    (by intro v hv; simp only [T,mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl <;> simp [eq])
    (by intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; simp [T])
    (by intro z hz; obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        refine ⟨.inl (a i),by simp [T],.inl (b i),by simp [T],
          fun h => ne i (Sum.inl.inj h),?_⟩
        rcases links j hj with l|l <;> simp [Adj,l])
  split at h <;> omega

/-- A double cover with one isolated duplicate per vertex suffices.
Only the used representatives count in the dense witness. -/
theorem bipartite_branch (bi : Bip a b) (mass : Dense a b) : Middle (Adj a b) := by
  classical
  obtain ⟨s,good⟩ := bi
  obtain ⟨U,I,pos,inside,busy⟩ := mass
  have ne (i) : a i ≠ b i := fun eq => good i (congrArg s eq)
  let f : W → W ⊕ W := fun x => if s x then .inl x else .inr x
  let l := fun i => if s (a i) then a i else b i
  let r := fun i => if s (a i) then b i else a i
  have split (i) : (f (a i) = .inl (l i) ∧ f (b i) = .inr (r i)) ∨
      (f (a i) = .inr (r i) ∧ f (b i) = .inl (l i)) := by
    have d := good i
    cases x : s (a i) <;> cases y : s (b i) <;> simp [f,l,r,x,y] at d ⊢
  have inc (i) (hi : i ∈ I) : Sum.inl (l i) ∈ U.image f ∧ Sum.inr (r i) ∈ U.image f := by
    have x := mem_image_of_mem f (inside i hi).1
    have y := mem_image_of_mem f (inside i hi).2
    rcases split i with h|h <;> rw [h.1] at x <;> rw [h.2] at y
    · exact ⟨x,y⟩
    exact ⟨y,x⟩
  let g := Sum.map f (id : E → E)
  have fi : Function.Injective f := by
    intro x y h
    have e (w) : Sum.elim id id (f w) = w := by unfold f;split <;> rfl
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
  have mono (k N : ℕ) (h : Graph.Universal univ (Adj a b) k N) :
      Graph.Universal univ (Sub l r) k N := by
    intro n hn w hw
    obtain ⟨c,sc,ex,no⟩ := h n hn w hw
    refine ⟨c,sc,ex,?_⟩
    rintro ⟨d,inj,rain⟩
    apply no
    refine ⟨d ∘ g,fun _ _ _ _ e => gi (inj (mem_univ _) (mem_univ _) e),?_⟩
    intro x _ y _ xy u _ v _ uv eq
    simpa only [gi.eq_iff] using rain _ (mem_univ _) _ (mem_univ _) (adj x y xy)
      _ (mem_univ _) _ (mem_univ _) (adj u v uv) eq
  obtain ⟨D,dp,ev⟩ := middle l r (pos.image f) I inc
    ((Nat.mul_le_mul_left _ card_image_le).trans busy)
  refine ⟨D,dp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨M,least,lo,_⟩ := z
  let F : W → W ⊕ E := Sum.inl
  have up := overload (subdivided_paths ne) (pos.image F) I
    (fun i hi => ⟨mem_image_of_mem F (inside i hi).1,mem_image_of_mem F (inside i hi).2⟩)
    ((Nat.mul_le_mul_left _ card_image_le).trans busy) hk
  have ex : ∃ n, Graph.Universal univ (Adj a b) k n := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,lo.trans_le (Nat.cast_le.mpr
    (least.2 (mono k _ (Nat.find_spec ex)))),?_⟩
  have big : 1 ≤ cubeScale k := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  linarith only [hn,h',big]

theorem disjoint_orders {A : Type*} [Fintype A] {G : A → A → Prop}
    (lo : Linear univ G) (hi : Middle G) : False := by
  obtain ⟨_,_,ev⟩ := lo
  obtain ⟨D,pos,ev'⟩ := hi
  have grow : ∀ᶠ k : ℕ in atTop, 4*(D:ℝ) < (k:ℝ)^((1:ℝ)/3) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((4*(D:ℝ))^3))] with k lt
    by_contra! no
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) no 3
    rw [← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact (not_le_of_gt lt) h
  obtain ⟨k,⟨⟨⟨N,l,_,up⟩,M,m,low,_⟩,big⟩,kp⟩ :=
    (((ev.and ev').and grow).and
      (eventually_ge_atTop 1)).exists
  have eq := l.unique m
  subst M
  have bound : (N:ℝ) ≤ 4*k := by exact_mod_cast up
  have step : cubeScale k = (k:ℝ) * (k:ℝ)^((1:ℝ)/3) := by
    unfold cubeScale
    rw [show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add (by positivity : (0:ℝ) < k),Real.rpow_one]
  rw [step,div_lt_iff₀ (by positivity : 0 < (D:ℝ))] at low
  linarith only [low,mul_lt_mul_of_pos_left big (by positivity : (0:ℝ) < k),
    mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) D)]

theorem dichotomy [Nonempty E] (ne : ∀ i, a i ≠ b i) (thick : ∀ i, Heavy a b i) :
    (Linear univ (Adj a b) ↔ ¬ Bip a b) ∧ (Middle (Adj a b) ↔ Bip a b) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty E›
  have up := fun h => bipartite_branch (a:=a) (b:=b) h (heavy_dense (thick i))
  have down (h : ¬ Bip a b) : Linear univ (Adj a b) :=
    heavy_obstruction ne (fun ⟨s,ok⟩ => h ⟨s,fun j => ok j (thick j)⟩)
  exact ⟨⟨fun l h => disjoint_orders l (up h),down⟩,
    ⟨fun m => Classical.byContradiction fun h => disjoint_orders (down h) m,up⟩⟩
end Rainbow.Barrier
