import Rainbow.PaintRows
import Rainbow.Graph

/-! The ordered construction of rainbow-quota-separations. We use the
cycle predicate from the column problem and take the complement at the end. -/
namespace Rainbow.Graph
open Finset Filter Book
def Split {W : Type*} [DecidableEq W] (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : Finset W, L ⊆ X ∧ ¬ HasCycle G L ∧ ¬ HasCycle G (X \ L) ∧
    ∀ x ∈ L, ∀ a ∈ X \ L, ∀ b ∈ X \ L, ∀ d ∈ X \ L,
      G x a → G x b → G x d → a = b ∨ a = d ∨ b = d

variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {X T L : Finset W}

def OrderedSplit (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : Finset W, L ⊆ X ∧ ¬ HasCycle G L ∧ ¬ HasCycle G (X \ L) ∧
    ∀ T ⊆ L, T.Nonempty → ∃ x ∈ T,
      (∀ a ∈ T, ∀ b ∈ T, G x a → G x b → a = b) ∧
      ∀ a ∈ T ∪ (X \ L), ∀ b ∈ T ∪ (X \ L), ∀ d ∈ T ∪ (X \ L),
        G x a → G x b → G x d → a = b ∨ a = d ∨ b = d

theorem OrderedSplit.split (p : OrderedSplit X G) : Split X G := by
  obtain ⟨U,sub,l,r,step⟩ := p
  refine ⟨U,sub,l,r,?_⟩
  intro x hx a ha b hb d hd
  obtain ⟨z,hz,_,lim⟩ := step {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  rw [mem_singleton.mp hz] at lim
  exact lim a (mem_union_right _ ha) b (mem_union_right _ hb) d (mem_union_right _ hd)

private def Thin (G : W → W → Prop) (L : Finset W) : Prop :=
  ∀ T ⊆ L, T.Nonempty → ∃ x ∈ T, ∀ a ∈ T, ∀ b ∈ T, G x a → G x b → a = b

private lemma acyclic (sym : ∀ x y, G x y → G y x) (h : Thin G L) : ¬ HasCycle G L := by

  rintro ⟨l,f,size,cl,inj,ed⟩
  let S := (range l).image f
  have sub : S ⊆ L := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (ed i (mem_range.mp hi)).1
  have inside (i) (hi : i < l) : f i ∈ S := mem_image_of_mem _ (mem_range.mpr hi)
  obtain ⟨x,hx,one⟩ := h S sub ⟨_,inside 0 (by omega)⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have il := mem_range.mp hi
  have diff (u v : ℕ) (hu : u < l) (hv : v < l) (d : u ≠ v) : f u ≠ f v :=
    fun e => d (inj (mem_range.mpr hu) (mem_range.mpr hv) e)
  by_cases z : i = 0
  · subst i
    have last := (ed (l-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l),cl] at last
    exact diff (l-1) 1 (by omega) (by omega) (by omega)
      (one _ (inside _ (by omega)) _ (inside _ (by omega)) (sym _ _ last) (ed 0 (by omega)).2)
  have prev := (ed (i-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prev
  have nxt := (ed i il).2
  by_cases last : i+1 = l
  · rw [last,cl] at nxt
    exact diff (i-1) 0 (by omega) (by omega) (by omega)
      (one _ (inside _ (by omega)) _ (inside _ (by omega)) (sym _ _ prev) nxt)
  exact diff (i-1) (i+1) (by omega) (by omega) (by omega)
    (one _ (inside _ (by omega)) _ (inside _ (by omega)) (sym _ _ prev) nxt)

variable {k b n : ℕ}

theorem ordered_of_copy {p s : Fin k → Fin k} {q : Fin b → Fin k}
    {f : Fin k → Fin b → Fin k} (cols : ∀ x y, f x y = p x ∨ f x y = s x)
    (sym : ∀ x y, G x y → G y x)
    (cp : Copy (paint p (fun y : Fin b => y) q f) X G) : OrderedSplit X G := by
  classical
  obtain ⟨g,_,rain⟩ := cp
  let d x y := paint p (fun y : Fin b => y) q f (g x) (g y)
  have clash {x a z : W} (hx : x ∈ X) (ha : a ∈ X) (hz : z ∈ X)
      (xa : G x a) (xz : G x z) (eq : d x a = d x z) : a = z := by
    rcases rain x hx a ha xa x hx z hz xz eq with h|h
    · exact h.2
    exact h.2.trans h.1
  let U := X.filter (fun x => ∃ i, g x = Sum.inl i)
  have sub : U ⊆ X := filter_subset _ _
  let rank := fun x => Sum.elim (fun i : Fin k => i.val) (fun j : Fin b => j.val) (g x)
  have left (x : W) (hx : x ∈ U) : ∃ i, g x = Sum.inl i := (mem_filter.mp hx).2
  have right (x : W) (hx : x ∈ X \ U) : ∃ j, g x = Sum.inr j := by
    obtain ⟨h,nl⟩ := mem_sdiff.mp hx
    cases e : g x with
    | inl i => exact (nl (mem_filter.mpr ⟨h,i,e⟩)).elim
    | inr j => exact ⟨j,rfl⟩
  have first (T : Finset W) (st : T ⊆ U) (ne : T.Nonempty) :
      ∃ x ∈ T, ∃ i, (∀ y ∈ T, d x y = p i) ∧
        ∀ y ∈ T ∪ (X \ U), d x y = p i ∨ d x y = s i := by
    obtain ⟨x,hx,small⟩ := exists_min_image T rank ne
    obtain ⟨i,ei⟩ := left x (st hx)
    have same (y : W) (hy : y ∈ T) : d x y = p i := by
      obtain ⟨j,ej⟩ := left y (st hy)
      have le : i ≤ j := by
        have h := small y hy
        simp [rank,ei,ej] at h
        exact h
      simp [d,paint,ei,ej,min_eq_left le]
    refine ⟨x,hx,i,same,fun y hy => ?_⟩
    rcases mem_union.mp hy with h|h
    · exact Or.inl (same y h)
    obtain ⟨j,ej⟩ := right y h
    simpa [d,paint,ei,ej] using cols i j
  have one (T : Finset W) (st : T ⊆ U) (x : W) (hx : x ∈ T) (i : Fin k)
      (same : ∀ y ∈ T, d x y = p i) :
      ∀ a ∈ T, ∀ z ∈ T, G x a → G x z → a = z :=
    fun a ha z hz xa xz => clash (sub (st hx)) (sub (st ha)) (sub (st hz)) xa xz
      ((same a ha).trans (same z hz).symm)
  refine ⟨U,sub,acyclic sym ?_,acyclic sym ?_,?_⟩
  · intro T st ne
    obtain ⟨x,hx,i,same,_⟩ := first T st ne
    exact ⟨x,hx,one T st x hx i same⟩
  · intro T st ne
    obtain ⟨x,hx,small⟩ := exists_min_image T rank ne
    obtain ⟨i,ei⟩ := right x (st hx)
    have same (y : W) (hy : y ∈ T) : d x y = q i := by
      obtain ⟨j,ej⟩ := right y (st hy)
      have le : i ≤ j := by
        have h := small y hy
        simp [rank,ei,ej] at h
        exact h
      simp [d,paint,ei,ej,min_eq_left le]
    have m : T ⊆ X := st.trans sdiff_subset
    exact ⟨x,hx,fun a ha z hz xa xz => clash (m hx) (m ha) (m hz) xa xz
      ((same a ha).trans (same z hz).symm)⟩
  · intro T st ne
    obtain ⟨x,hx,i,same,two⟩ := first T st ne
    refine ⟨x,hx,one T st x hx i same,?_⟩
    intro a ha y hy z hz xa xy xz
    have m : T ∪ (X \ U) ⊆ X := union_subset (st.trans sub) sdiff_subset
    have eq : d x a = d x y ∨ d x a = d x z ∨ d x y = d x z := by
      rcases two a ha with h|h <;> rcases two y hy with j|j <;>
        rcases two z hz with u|u <;> simp [h,j,u]
    exact eq.imp (clash (sub (st hx)) (m ha) (m hy) xa xy)
      (Or.imp (clash (sub (st hx)) (m ha) (m hz) xa xz)
        (clash (sub (st hx)) (m hy) (m hz) xy xz))

/-- One colouring simultaneously restricts all rainbow subgraphs. -/
theorem simultaneous_ordered (hk : 1 ≤ k) (hn : 2*k ≤ n+1) (hn' : 2 ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Tiers.Exact w c ∧
      ∀ (U : Type*) [DecidableEq U] (Y : Finset U) (H : U → U → Prop),
      (∀ x y, H x y → H y x) → Copy c Y H → OrderedSplit Y H := by
  let b := n-k
  have eb : k+b = n := by unfold b; omega
  obtain ⟨p,s,q,f,two,eq⟩ := Unequal.construct (b := b) hk (by omega) (by omega) w
    (by rw [eb]; exact sum)
  let e : Fin n ≃ Fin k ⊕ Fin b := Fintype.equivOfCardEq (by simp [eb])
  let c := paint p (fun y : Fin b => y) q f
  refine ⟨fun x y => c (e x) (e y),⟨fun x y => paint_sym _ _ _ _ _ _,
    fun i => (Unequal.transport e c i).trans (eq i)⟩,?_⟩
  rintro Z _ Y H sym ⟨g,inj,rain⟩
  exact ordered_of_copy (q := q) two sym ⟨e ∘ g,fun _ hx _ hy h =>
    inj hx hy (e.injective h),rain⟩

end Rainbow.Graph
