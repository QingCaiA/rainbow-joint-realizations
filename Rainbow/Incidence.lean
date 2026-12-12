import Rainbow.Graph

/-! Packing and colouring without reference to a host. -/
namespace Rainbow.Barrier
open Finset
variable {W : Type*} [DecidableEq W] {X R L T : Finset W} {G : W → W → Prop}

/-- The vertices outside T with at least two neighbours in T. -/
def Fork (G : W → W → Prop) (T : Finset W) (z : W) :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ G z x ∧ G z y

/-- A single partition is tested on all nonempty subsets of either part. -/
def Budget (X : Finset W) (G : W → W → Prop) (s : W → Bool) : Prop :=
  ∀ (i : Bool) (T Z : Finset W), T ⊆ X → T.Nonempty → (∀ x ∈ T, s x = i) →
    Z ⊆ X \ T → (∀ z ∈ Z, Fork G T z) →
    if i then Z.card < 2*T.card else Z.card ≤ T.card

def Conflict (G : W → W → Prop) (L : Finset W) (x y : W) :=
  x ≠ y ∧ ∃ z ∈ L, G z x ∧ G z y

def BinaryRows (G : W → W → Prop) (L R : Finset W) : Prop :=
  ∀ z ∈ L, ∀ x ∈ R, ∀ y ∈ R, ∀ w ∈ R, G z x → G z y → G z w → x = y ∨ x = w ∨ y = w

open scoped Classical
noncomputable def degree (G : W → W → Prop) (L T : Finset W) (x : W) :=
  (T.filter (Conflict G L x)).card

/-- Bound the sum of degrees by counting incidences at active rows.
Only the first witness needs the binary condition. -/
theorem count (two : BinaryRows G L R) (tr : T ⊆ R) :
    ∑ x ∈ T, degree G L T x ≤ 2*(L.filter (Fork G T)).card := by
  let Z := L.filter (Fork G T)
  let N := fun x => Z.filter fun z => G z x
  have per (x) (hx : x ∈ T) : degree G L T x ≤ (N x).card := by
    let A := T.filter (Conflict G L x)
    have ex (y) (hy : y ∈ A) : ∃ z ∈ N x, G z y := by
      obtain ⟨yt,xy,z,zl,zx,zy⟩ := mem_filter.mp hy
      exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zl,x,hx,y,yt,xy,zx,zy⟩,zx⟩,zy⟩
    choose! f hf good using ex
    refine card_le_card_of_injOn f (fun y hy => hf y hy) ?_
    intro y hy w hw eq
    obtain ⟨yz,zx⟩ := mem_filter.mp (hf y hy)
    have h := two _ (mem_filter.mp yz).1 x (tr hx) y (tr (mem_filter.mp hy).1)
      w (tr (mem_filter.mp hw).1) zx (good y hy) (by rw [eq]; exact good w hw)
    exact (h.resolve_left (mem_filter.mp hy).2.1).resolve_left (mem_filter.mp hw).2.1
  have col (z) (hz : z ∈ Z) : (T.filter (G z)).card ≤ 2 := by
    obtain ⟨zl,x,xt,y,yt,xy,zx,zy⟩ := mem_filter.mp hz
    have sub : T.filter (G z) ⊆ {x,y} := by
      intro w hw
      obtain ⟨wt,zw⟩ := mem_filter.mp hw
      rcases (two z zl x (tr xt) y (tr yt) w (tr wt) zx zy zw).resolve_left xy with h|h
      · simp [h]
      · simp [h]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  calc
    _ ≤ ∑ x ∈ T, (N x).card := sum_le_sum per
    _ = ∑ z ∈ Z, (T.filter (G z)).card := by
      simp only [N,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ Z, 2 := sum_le_sum col
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem paint_conflict {d : ℕ} (small : ∀ S ⊆ T, S.Nonempty →
    ∃ x ∈ S, degree G L S x < d) :
    ∃ f : W → ℕ, (∀ x ∈ T, f x < d) ∧
      ∀ x ∈ T, ∀ y ∈ T, Conflict G L x y → f x ≠ f y := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · exact ⟨fun _ => 0,by simp [e]⟩
    obtain ⟨x,hx,deg⟩ := small T Subset.rfl ne
    obtain ⟨g,b,proper⟩ := ih (T.erase x) (erase_ssubset hx)
      (fun U sub => small U (sub.trans (erase_subset ..)))
    have lim := (card_image_le (f:=g) (s:=T.filter (Conflict G L x))).trans_lt deg
    obtain ⟨i,hi,out⟩ := not_subset.mp
      (show ¬ range d ⊆ (T.filter (Conflict G L x)).image g from fun h =>
        by have := (card_le_card h).trans_lt lim; rw [card_range] at this; omega)
    refine ⟨fun y => if y = x then i else g y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact mem_range.mp hi
      · exact b _ (mem_erase.mpr ⟨by assumption,hy⟩)
    intro a ha v hv av
    by_cases ax : a = x
    · subst a
      simp only [if_pos rfl,if_neg av.1.symm]
      exact fun e => out (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,av⟩,e.symm⟩)
    by_cases vx : v = x
    · subst v
      simp only [if_pos rfl,if_neg ax]
      obtain ⟨ne,z,hz,za,zx⟩ := av
      exact fun e => out (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,ne.symm,z,hz,zx,za⟩,e⟩)
    simp only [if_neg vx,if_neg ax]
    exact proper _ (mem_erase.mpr ⟨ax,ha⟩) _ (mem_erase.mpr ⟨vx,hv⟩) av

/-- Every binary system of rows in a budgeted graph can be coloured.
No link between the side assignment and the choice of rows is assumed. -/
theorem seven {s : W → Bool} (h : Budget X G s) (rx : R ⊆ X) (lx : L ⊆ X \ R)
    (two : BinaryRows G L R) :
    ∃ f : W → ℕ, (R.image f).card ≤ 7 ∧
      ∀ x ∈ R, ∀ y ∈ R, Conflict G L x y → f x ≠ f y := by
  let side := fun i => R.filter fun x => s x = i
  have small (i : Bool) (T) (sub : T ⊆ side i) (ne : T.Nonempty) :
      ∃ x ∈ T, degree G L T x < (if i then 4 else 3) := by
    have tr : T ⊆ R := sub.trans (filter_subset _ _)
    have cap := h i T (L.filter (Fork G T)) (tr.trans rx) ne
      (fun _ hy => (mem_filter.mp (sub hy)).2)
      ((filter_subset _ _).trans (lx.trans (sdiff_subset_sdiff Subset.rfl tr)))
      (fun _ hz => (mem_filter.mp hz).2)
    have bd := count two tr
    by_contra! no
    have tot := (sum_le_sum no).trans bd
    rw [sum_const,smul_eq_mul] at tot
    have := card_pos.mpr ne
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true] at tot cap <;> omega
  obtain ⟨f,fb,fc⟩ := paint_conflict (small false)
  obtain ⟨g,gb,gc⟩ := paint_conflict (small true)
  let col := fun x => if s x then g x + 3 else f x
  have a (x) (hx : x ∈ R) (e : s x = false) : f x < 3 :=
    fb _ (mem_filter.mpr ⟨hx,e⟩)
  have b (x) (hx : x ∈ R) (e : s x = true) : g x < 4 :=
    gb _ (mem_filter.mpr ⟨hx,e⟩)
  refine ⟨col,?_,?_⟩
  · apply le_trans _ (card_range 7).le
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
end Rainbow.Barrier
