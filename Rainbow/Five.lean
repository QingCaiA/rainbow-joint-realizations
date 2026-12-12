import Rainbow.Extraction

/-! Local bounds on common-neighbour witnesses and their transport to
an independently chosen system of rows. The greedy colouring argument
uses Barrier.paint_conflict from rainbow-quota-obstructions. -/
namespace Rainbow.Joint
open Finset Barrier

/-- At each vertex count all witnesses to a conflict with some other
vertex of its own side at least as late in the order. The bound is on
the union of witness sets over these other vertices. -/
def Local {W : Type*} [DecidableEq W] (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ (s : W → Bool) (r : W → ℕ), ∀ x ∈ X, ∀ Z : Finset W, Z ⊆ X →
    (∀ z ∈ Z, G z x ∧ ∃ y ∈ X, y ≠ x ∧ s x = s y ∧ r x ≤ r y ∧ G z y) →
      Z.card ≤ (if s x then 2 else 1)

variable {W : Type*} [DecidableEq W] {X L R : Finset W} {G : W → W → Prop}

/-- One partition works simultaneously for all binary systems, even
when the row and column sets intersect. -/
theorem peel (cap : Local X G) :
    ∃ s : W → Bool, ∀ L ⊆ X, ∀ R ⊆ X, BinaryRows G L R →
      ∀ i : Bool, ∀ T ⊆ R.filter (fun x => s x = i), T.Nonempty →
        ∃ x ∈ T, degree G L T x < (if i then 3 else 2) := by
  classical
  obtain ⟨s,r,lim⟩ := cap
  refine ⟨s,?_⟩
  intro L lx R rx two i T sub ne
  have tr : T ⊆ R := sub.trans (filter_subset _ _)
  have side (x) (hx : x ∈ T) : s x = i := (mem_filter.mp (sub hx)).2
  obtain ⟨x,hx,low⟩ := exists_min_image T r ne
  refine ⟨x,hx,?_⟩
  let N := T.filter (Conflict G L x)
  have ex (y) (hy : y ∈ N) : ∃ z ∈ L, G z x ∧ G z y :=
    (mem_filter.mp hy).2.2
  choose! f loc left right using ex
  have inj : Set.InjOn f ↑N := by
    intro y hy w hw eq
    obtain ⟨yt,xy,_⟩ := mem_filter.mp hy
    obtain ⟨wt,xw,_⟩ := mem_filter.mp hw
    have h := two _ (loc y hy) x (tr hx) y (tr yt) w (tr wt)
      (left y hy) (right y hy) (by rw [eq]; exact right w hw)
    exact (h.resolve_left xy).resolve_left xw
  have bd := lim x (rx (tr hx)) (N.image f)
    (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact lx (loc y hy))
    (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨yt,xy,_⟩ := mem_filter.mp hy
      exact ⟨left y hy,y,rx (tr yt),xy.symm,(side x hx).trans (side y yt).symm,
        low y yt,right y hy⟩)
  rw [card_image_of_injOn inj,side x hx] at bd
  change N.card < _
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] at bd ⊢ <;> omega

/-- The two side palettes use two and three colours respectively. -/
theorem five_rows (cap : Local X G) (lx : L ⊆ X) (rx : R ⊆ X) (two : BinaryRows G L R) :
    ∃ f : W → ℕ, (R.image f).card ≤ 5 ∧
      ∀ x ∈ R, ∀ y ∈ R, Conflict G L x y → f x ≠ f y := by
  obtain ⟨s,h⟩ := peel cap
  obtain ⟨f,fb,fc⟩ := paint_conflict (h L lx R rx two false)
  obtain ⟨g,gb,gc⟩ := paint_conflict (h L lx R rx two true)
  let col := fun x => if s x then g x + 2 else f x
  have a (x) (hx : x ∈ R) (e : s x = false) : f x < 2 :=
    fb _ (mem_filter.mpr ⟨hx,e⟩)
  have b (x) (hx : x ∈ R) (e : s x = true) : g x < 3 :=
    gb _ (mem_filter.mpr ⟨hx,e⟩)
  refine ⟨col,?_,?_⟩
  · apply le_trans _ (card_range 5).le
    apply card_le_card
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    cases e : s x
    · simp [col,e]; have := a x hx e; omega
    · simp [col,e]; have := b x hx e; omega
  intro x hx y hy xy
  cases m : s x <;> cases l : s y
  · simpa [col,m,l] using fc _ (mem_filter.mpr ⟨hx,m⟩) _ (mem_filter.mpr ⟨hy,l⟩) xy
  · have := a x hx m
    simp only [col,m,l,if_true,Bool.false_eq_true,if_false]; omega
  · have := a y hy l
    simp only [col,m,l,if_true,Bool.false_eq_true,if_false]; omega
  · simpa [col,m,l] using gc _ (mem_filter.mpr ⟨hx,m⟩) _ (mem_filter.mpr ⟨hy,l⟩) xy

/-- The two forest hypotheses and the row bound suffice. -/
theorem five_split (h : Graph.Split X G) (cap : Local X G) : Tiers.Split 5 X G := by
  obtain ⟨L,sub,l,r,two⟩ := h
  have eq : X \ (X \ L) = L := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun a => Classical.byContradiction fun e => a.2 ⟨a.1,e⟩,
      fun a => ⟨sub a,fun z => z.2 a⟩⟩
  obtain ⟨f,lim,prop⟩ := five_rows cap sub (R := X \ L) sdiff_subset two
  refine ⟨X \ L,sdiff_subset,r,by rwa [eq],f,lim,?_⟩
  rw [eq]
  intro z hz x hx y hy zx zy e
  exact Classical.byContradiction fun ne => prop x hx y hy ⟨ne,z,hz,zx,zy⟩ e

theorem five (h : Graph.OrderedSplit X G) (cap : Local X G) : Tiers.Split 5 X G :=
  five_split h.split cap

end Rainbow.Joint
