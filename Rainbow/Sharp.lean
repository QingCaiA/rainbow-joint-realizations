import Rainbow.JointRoot
import Rainbow.Subdivide

/-! Sharpness on a prescribed row system and on an optimized partition
for the joint test. Distinct colours are available for distinct slots. -/
noncomputable section
namespace Rainbow.Joint.Sharp
open Finset Barrier Routes

abbrev Edge := {ij : Fin 5 × Fin 5 // ij.1 < ij.2}
abbrev V := Fin 5 ⊕ Edge
noncomputable def a (e : Edge) := e.val.1
noncomputable def b (e : Edge) := e.val.2
abbrev G := Adj a b

noncomputable def branch (x : Fin 5) : Bool := decide (x.val % 2 = 0)
noncomputable def cross (e : Edge) : Bool := decide (branch (a e) ≠ branch (b e))
noncomputable def shade (e : Edge) : Bool := cross e || (branch (a e) && decide ((b e).val = (a e).val + 2))
noncomputable def start (x : Fin 5) := 64 * x.val + 128
noncomputable def insertAt (e : Edge) := if cross e then 5 * (a e).val + (b e).val
    else start (a e) + (b e).val
noncomputable def side : V → Bool := Sum.elim branch shade
noncomputable def rank : V → ℕ := Sum.elim start insertAt

private lemma late {i : Fin 5} {e : Edge} (h : i = a e ∨ i = b e)
    (le : start i ≤ insertAt e) : i = a e ∧ branch (a e) = branch (b e) := by
  have t : a e < b e := e.property
  unfold insertAt at le
  split at le
  · unfold start at le
    omega
  rename_i eq
  refine ⟨?_,by simpa [cross] using eq⟩
  unfold start at le
  omega

private lemma unique {i : Fin 5} {e f : Edge} (hi : i = a e) (hj : i = a f)
    (he : branch (a e) = branch (b e)) (hf : branch (a f) = branch (b f))
    (eq : (branch i && shade e) = (branch i && shade f)) : e = f := by
  have te : a e < b e := e.property
  have tf : a f < b f := f.property
  have de : cross e = false := by simp [cross,he]
  have df : cross f = false := by simp [cross,hf]
  simp only [shade,de,df,Bool.false_or,← hi,← hj,Bool.and_self_left] at eq
  apply Subtype.ext
  refine Prod.ext (hi.symm.trans hj) (show b e = b f from ?_)
  rw [← hi] at he
  rw [← hj] at hf
  by_cases t : branch i = true
  · rw [t] at he hf eq
    simp [branch] at he hf eq t
    omega
  rw [Bool.eq_false_iff.mpr t] at he hf
  simp [branch] at he hf t
  omega

/-- Cross pairs use a new true vertex before both endpoints.
Same-side pairs have their new vertex between the two endpoints. -/
theorem slots : Slot univ G side rank := by
  rintro (x|e) _ (y|f) _ (z|g) _ hy hz ly lz eq <;>
    simp only [G,Adj,side,rank,Sum.elim_inl,Sum.elim_inr] at * <;> try contradiction
  · obtain ⟨hi,he⟩ := late hy ly
    obtain ⟨hj,hf⟩ := late hz lz
    exact congrArg Sum.inr (unique hi hj he hf eq)
  by_cases h : branch (a e) = branch (b e)
  · have t : a e < b e := e.property
    simp [insertAt,cross,h,start] at ly lz
    exact congrArg Sum.inl (by omega)
  simp [shade,cross,h] at eq
  rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> first | rfl | contradiction | exact (h eq.symm).elim

noncomputable def rows := univ.image (Sum.inr : Edge → V)
noncomputable def roots := univ.image (Sum.inl : Fin 5 → V)

theorem binary : BinaryRows G rows roots := by
  intro z hz x hx y hy w hw
  obtain ⟨e,_,rfl⟩ := mem_image.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hw
  simp only [G,Adj,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq]
  aesop

private lemma pair {i j : Fin 5} (ne : i ≠ j) :
    ∃ e : Edge, (i = a e ∨ i = b e) ∧ (j = a e ∨ j = b e) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨(i,j),h⟩,.inl rfl,.inr rfl⟩
  exact ⟨⟨(j,i),h⟩,.inr rfl,.inl rfl⟩

theorem needs_five (f : V → ℕ)
    (h : ∀ x ∈ roots, ∀ y ∈ roots, Conflict G rows x y → f x ≠ f y) :
    5 ≤ (roots.image f).card := by
  have inj : Function.Injective (f ∘ Sum.inl) := by
    intro i j eq
    by_contra ne
    obtain ⟨e,x,y⟩ := pair ne
    exact h _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
      ⟨fun e => ne (Sum.inl.inj e),.inr e,mem_image_of_mem _ (mem_univ _),x,y⟩ eq
  rw [roots,image_image,card_image_of_injective _ inj]
  simp

/-! A path through the five branch vertices. Its four extra vertices
are placed before all vertices of the original subdivision. -/

abbrev Root := Fin 5 ⊕ Fin 4
abbrev U := V ⊕ Fin 4
noncomputable def stem : Root → U := Sum.map Sum.inl id
def link (v : V) (i : Fin 4) : Prop :=
  Sum.elim (fun x : Fin 5 => x.val = i.val ∨ x.val = i.val + 1) (fun _ => False) v
def core (u v : U) :=
  Sum.elim (fun x => Sum.elim (G x) (link x) v)
    (fun i => Sum.elim (fun y => link y i) (fun _ => False) v) u
noncomputable def hue : U → Bool := Sum.elim side (fun _ => true)
noncomputable def time : U → ℕ := Sum.elim (fun x => rank x + 1) (fun _ => 0)

theorem core_slots : Slot univ core hue time := by
  rintro (x|i) _ (y|j) _ (z|k) _ hy hz ly lz eq <;>
    simp [core,hue,time] at * <;> try contradiction
  · exact slots x (mem_univ _) y (mem_univ _) z (mem_univ _) hy hz ly lz eq
  rcases y with y|e <;> rcases z with z|f <;> simp [link,side,branch] at *
  omega

/-! Five triangles with private feet at each path vertex. -/

abbrev Foot := Root × Fin 5 × Bool
abbrev P := U ⊕ Foot
noncomputable def point (x : Root) : P := .inl (stem x)
noncomputable def foot (x : Root) (i : Fin 5) (t : Bool) : P := .inr (x,i,t)
def H (u v : P) :=
  Sum.elim (fun x => Sum.elim (core x) (fun t : Foot => x = stem t.1) v)
    (fun t : Foot => Sum.elim (fun x => x = stem t.1)
      (fun w : Foot => t.1 = w.1 ∧ t.2.1 = w.2.1 ∧ t.2.2 ≠ w.2.2) v) u
noncomputable def colours : P → Bool :=
  Sum.elim hue (fun t => if t.2.2 then true else !(hue (stem t.1)))
noncomputable def times : P → ℕ := Sum.elim (fun u => time u + 2) (fun t => if t.2.2 then 0 else 1)

theorem pin_slots : Slot univ H colours times := by
  rintro (x|⟨x,i,t⟩) _ (y|⟨y,j,u⟩) _ (z|⟨z,k,v⟩) _ hy hz ly lz eq <;>
    simp only [H,colours,times,Sum.elim_inl,Sum.elim_inr] at *
  · exact congrArg Sum.inl (core_slots x (mem_univ _) y (mem_univ _) z (mem_univ _)
      hy hz (by omega) (by omega) eq)
  · split at lz <;> omega
  · split at ly <;> omega
  · split at ly <;> omega
  · exact congrArg Sum.inl (hy.trans hz.symm)
  · obtain ⟨rfl,rfl,ne⟩ := hz
    subst y
    cases t <;> cases v <;> simp_all
  · obtain ⟨rfl,rfl,ne⟩ := hy
    subst z
    cases t <;> cases u <;> simp_all
  · obtain ⟨rfl,rfl,ne⟩ := hy
    obtain ⟨rfl,rfl,nv⟩ := hz
    cases t <;> cases u <;> cases v <;> simp_all

theorem simple : (∀ x y, H x y → H y x) ∧ (∀ x, ¬ H x x) := by
  constructor
  · rintro ((x|i)|u) ((y|j)|v) <;> simp [H,core]
    · cases x <;> cases y <;> simp [G,Adj]
    intro a b c
    exact ⟨a.symm,b.symm,Ne.symm c⟩
  rintro ((x|i)|u) <;> simp [H,core]
  cases x <;> simp [G,Adj]

private lemma pin {R : Finset P} (f : P → ℕ) (lim : (R.image f).card ≤ 4)
    (acy : ¬ Tiers.HasCycle H (univ \ R))
    (proper : ∀ z ∈ univ \ R, ∀ x ∈ R, ∀ y ∈ R, H z x → H z y → f x = f y → x = y)
    (x : Root) : point x ∈ R := by
  by_contra bad
  have outer : point x ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _,bad⟩
  have ex (i : Fin 5) : ∃ t, foot x i t ∈ R := by
    by_contra! no
    apply acy
    let c := fun j : ℕ => if j = 1 then foot x i false else
      if j = 2 then foot x i true else point x
    refine ⟨3,c,le_rfl,rfl,?_,?_⟩
    · intro j hj k hk eq
      rw [mem_coe,mem_range] at hj hk
      have a : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      have b : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
        simp [c,foot,point] at eq ⊢
    intro j hj
    have a : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases a with rfl|rfl|rfl
    · exact ⟨outer,rfl⟩
    · exact ⟨mem_sdiff.mpr ⟨mem_univ _,no false⟩,rfl,rfl,Bool.false_ne_true⟩
    exact ⟨mem_sdiff.mpr ⟨mem_univ _,no true⟩,rfl⟩
  choose t ht using ex
  have bd : (univ : Finset (Fin 5)).card ≤ (R.image f).card := by
    apply card_le_card_of_injOn (fun i => f (foot x i (t i)))
      (fun i _ => mem_image_of_mem _ (ht i))
    intro i _ j _ eq
    have := proper _ outer _ (ht i) _ (ht j) rfl rfl eq
    simpa [foot] using congrArg (fun z => Sum.elim (fun _ => i) (fun w : Foot => w.2.1) z) this
  simp at bd
  omega

noncomputable def atIndex (i : ℕ) : Root :=
  if i % 2 = 0 then .inl ⟨(i/2)%5,Nat.mod_lt _ (by decide)⟩
  else .inr ⟨(i/2)%4,Nat.mod_lt _ (by decide)⟩

noncomputable def height : Root → ℕ := Sum.elim (fun x => 2*x.val) (fun x => 2*x.val+1)

private lemma height_eq {i : ℕ} (le : i ≤ 8) : height (atIndex i) = i := by
  unfold atIndex
  split <;> simp [height] <;> omega

private lemma even (x : Fin 5) : atIndex (2*x.val) = .inl x := by
  unfold atIndex
  split
  · exact congrArg Sum.inl (Fin.ext (by simp))
  omega

private lemma step {i : ℕ} (lt : i < 8) : H (point (atIndex i)) (point (atIndex (i+1))) := by
  unfold atIndex
  split <;> split <;> simp [H,point,stem,core,link,G,Adj] <;> omega

private lemma point_inj : Function.Injective point := by
  rintro (x|i) (y|j) eq <;> simp [point,stem] at eq ⊢ <;> assumption

noncomputable def middle (e : Edge) : P := .inl (.inl (.inr e))

private lemma outside {R : Finset P} (pinAll : ∀ x, point x ∈ R)
    (acy : ¬ Tiers.HasCycle H R) (e : Edge) : middle e ∉ R := by
  intro mem
  apply acy
  let i := 2 * (a e).val
  let j := 2 * (b e).val
  let l := j - i + 2
  have lt : a e < b e := e.property
  have ij : i < j := by unfold i j; omega
  have top : j ≤ 8 := by unfold j; omega
  have large : 3 ≤ l := by unfold l; omega
  let c := fun n : ℕ => if n = 0 ∨ n = l then middle e else point (atIndex (i+n-1))
  have diff (x : Root) : middle e ≠ point x := by
    cases x <;> simp [middle,point,stem]
  refine ⟨l,c,large,by simp [c],?_,?_⟩
  · intro u hu v hv eq
    rw [mem_coe,mem_range] at hu hv
    unfold c at eq
    split at eq <;> split at eq
    · omega
    · exact (diff _ eq).elim
    · exact (diff _ eq.symm).elim
    have t := congrArg height (point_inj eq)
    rw [height_eq (by unfold l at *; omega),height_eq (by unfold l at *; omega)] at t
    omega
  intro n hn
  by_cases z : n = 0
  · subst n
    simp only [c,or_true,true_or,if_true,Nat.zero_add,Nat.add_sub_cancel]
    rw [if_neg (by omega),show i = 2*(a e).val from rfl,even]
    exact ⟨mem,.inl rfl⟩
  simp only [c,if_neg (show ¬(n = 0 ∨ n = l) by omega)]
  refine ⟨pinAll _,?_⟩
  by_cases last : n+1 = l
  · rw [if_pos (.inr last),show i+n-1 = 2*(b e).val by change i+n-1 = j; unfold l at *; omega,even]
    exact .inr rfl
  rw [if_neg (by omega),show i+(n+1)-1 = (i+n-1)+1 by omega]
  exact step (by unfold l at *; omega)

/-- The five-label obstruction persists when the split itself may vary. -/
theorem no_four : ¬ Tiers.Split 4 univ H := by
  rintro ⟨R,_,acy,acy',f,lim,proper⟩
  have all := pin f lim acy' proper
  have inj : Function.Injective (fun i : Fin 5 => f (point (.inl i))) := by
    intro i j eq
    by_contra ne
    obtain ⟨e,x,y⟩ := pair ne
    have h := proper _ (mem_sdiff.mpr ⟨mem_univ _,outside all acy e⟩)
      _ (all (.inl i)) _ (all (.inl j)) x y eq
    exact ne (Sum.inl.inj (point_inj h))
  have bd : (univ : Finset (Fin 5)).card ≤ (R.image f).card :=
    card_le_card_of_injOn _ (fun i _ => mem_image_of_mem _ (all (.inl i))) inj.injOn
  simp at bd
  omega

/-! The path is a valid second part. Its complement consists of the
original subdivision vertices and the edges between paired feet. -/

private noncomputable def path := univ.image point

private lemma on_path (x : Root) : point x ∈ path := mem_image_of_mem _ (mem_univ _)

private lemma row {z : P} (hz : z ∉ path) :
    ∃ u ∈ path, ∃ v, ∀ w, H z w → w = u ∨ w = v := by
  rcases z with ((x|i)|⟨x,i,t⟩)
  · rcases x with x|e
    · exact (hz (on_path (.inl x))).elim
    refine ⟨_,on_path (.inl (a e)),point (.inl (b e)),?_⟩
    rintro (((x|j)|k)|⟨x,i,t⟩)
    · simp [H,core,G,Adj,point,stem]
    · simp [H,core,G,Adj]
    · simp [H,core,link]
    cases x <;> simp [H,stem]
  · exact (hz (on_path (.inr i))).elim
  refine ⟨_,on_path x,foot x i (!t),?_⟩
  rintro (w|⟨y,j,v⟩)
  · exact fun h => .inl (congrArg Sum.inl h)
  rintro ⟨rfl,rfl,ne⟩
  cases t <;> cases v <;> simp_all [foot]

private lemma sparse {z : P} (hz : z ∉ path) {u v : P} (hu : u ∉ path) (hv : v ∉ path)
    (zu : H z u) (zv : H z v) : u = v := by
  obtain ⟨a,ha,_,h⟩ := row hz
  exact ((h u zu).resolve_left (by rintro rfl; contradiction)).trans
    ((h v zv).resolve_left (by rintro rfl; contradiction)).symm

-- Leaf elimination, adapted from Rainbow.Frame.
private lemma peel_forest {A : Finset P} (h : ∀ S ⊆ A, S.Nonempty → ∃ x ∈ S,
    ∀ u ∈ S, ∀ v ∈ S, H x u → H x v → u = v) : ¬ Tiers.HasCycle H A := by
  rintro ⟨l,f,size,cl,inj,ed⟩
  let S := (range l).image f
  have sub : S ⊆ A := by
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
      (one _ (inside _ (by omega)) _ (inside _ (by omega)) (simple.1 _ _ last) (ed 0 (by omega)).2)
  have prev := (ed (i-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prev
  have nxt := (ed i il).2
  by_cases last : i+1 = l
  · rw [last,cl] at nxt
    exact diff (i-1) 0 (by omega) (by omega) (by omega)
      (one _ (inside _ (by omega)) _ (inside _ (by omega)) (simple.1 _ _ prev) nxt)
  exact diff (i-1) (i+1) (by omega) (by omega) (by omega)
    (one _ (inside _ (by omega)) _ (inside _ (by omega)) (simple.1 _ _ prev) nxt)

private lemma distance (x y : Root) (h : H (point x) (point y)) :
    height x + 1 = height y ∨ height y + 1 = height x := by
  cases x <;> cases y <;> simp [H,core,point,stem,G,Adj,link,height] at * <;> omega

private lemma clear : ¬ Tiers.HasCycle H path := by
  classical
  apply peel_forest
  intro S sub ne
  let T := univ.filter (fun x => point x ∈ S)
  have nonempty : T.Nonempty := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp (sub hz)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨x,hx,hi⟩ := exists_max_image T height nonempty
  refine ⟨point x,(mem_filter.mp hx).2,?_⟩
  intro u hu v hv
  obtain ⟨y,_,rfl⟩ := mem_image.mp (sub hu)
  obtain ⟨z,_,rfl⟩ := mem_image.mp (sub hv)
  intro xy xz
  have yh := hi y (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have zh := hi z (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have d := distance x y xy
  have e := distance x z xz
  have eq : height y = height z := by omega
  apply congrArg point
  cases y <;> cases z <;> simp [height] at eq ⊢ <;> omega

theorem ordered : Graph.OrderedSplit univ H := by
  have eq : univ \ (univ \ path) = path := by ext; simp
  refine ⟨univ \ path,subset_univ _,?_,by rw [eq]; exact clear,?_⟩
  · apply peel_forest
    intro S sub ne
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun _ hu _ hv => sparse (mem_sdiff.mp (sub hx)).2
      (mem_sdiff.mp (sub hu)).2 (mem_sdiff.mp (sub hv)).2⟩
  intro S sub ne
  obtain ⟨x,hx⟩ := ne
  have out := (mem_sdiff.mp (sub hx)).2
  refine ⟨x,hx,fun _ hu _ hv => sparse out (mem_sdiff.mp (sub hu)).2
    (mem_sdiff.mp (sub hv)).2,?_⟩
  obtain ⟨a,_,b,h⟩ := row out
  intro u _ v _ w _ xu xv xw
  rcases h u xu with rfl|rfl <;> rcases h v xv with rfl|rfl <;>
    rcases h w xw with rfl|rfl <;> simp

/-- The joint test attains five even after optimizing over both forests.
This does not assert that the graph has superlinear threshold. -/
theorem sharp : JointTest univ H ∧ Tiers.Split 5 univ H ∧ ¬ Tiers.Split 4 univ H := by
  have pass : JointTest univ H := ⟨ordered,colours,times,pin_slots⟩
  exact ⟨pass,five_necessary simple.1 pass,no_four⟩

theorem sizes : Fintype.card V = 15 ∧ Fintype.card P = 109 := by
  have m : Fintype.card Edge = 10 := by decide
  simp [P,U,Foot,Root,V,m]

theorem degeneracy [DecidableRel H] : Graph.DegeneracyTwo H univ := by
  constructor
  · intro T _ ne
    obtain ⟨x,hx,lo⟩ := exists_min_image T times ne
    refine ⟨x,hx,?_⟩
    have bd : (T.filter (H x)).card ≤ (univ : Finset Bool).card := by
      refine card_le_card_of_injOn (fun y => colours x && colours y) (fun _ _ => mem_univ _) ?_
      intro y hy z hz eq
      obtain ⟨yt,xy⟩ := mem_filter.mp hy
      obtain ⟨zt,xz⟩ := mem_filter.mp hz
      exact pin_slots _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) xy xz (lo y yt) (lo z zt) eq
    simpa using bd
  let u : Root := .inl 0
  let x := point u
  let y := foot u 0 false
  let z := foot u 0 true
  let T : Finset P := {x,y,z}
  have xy : H x y := rfl
  have xz : H x z := rfl
  have yz : H y z := ⟨rfl,rfl,Bool.false_ne_true⟩
  have low (i j k : P) (hj : j ∈ T) (hk : k ∈ T) (ne : j ≠ k) (ij : H i j) (ik : H i k) :
      2 ≤ (T.filter (H i)).card :=
    one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,ij⟩,k,mem_filter.mpr ⟨hk,ik⟩,ne⟩
  have a : x ∈ T := by simp [T]
  have b : y ∈ T := by simp [T]
  have c : z ∈ T := by simp [T]
  refine ⟨T,subset_univ _,⟨x,a⟩,?_⟩
  intro v hv
  simp only [T,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact low _ _ _ b c (by simp [y,z,foot]) xy xz
  · exact low _ _ _ a c (by simp [x,z,point,foot]) (simple.1 _ _ xy) yz
  exact low _ _ _ a b (by simp [x,y,point,foot]) (simple.1 _ _ xz) (simple.1 _ _ yz)

end Rainbow.Joint.Sharp
