import Rainbow.Rows
import Rainbow.Realize

/-!
Realize a list of row payments together with two independent cut plans.
The assignment, rectangle counts and restriction of a cycle adapt
Rainbow/ModuleColor.lean in rainbow-cactus-chains at
c63e5d4c37aa4b33aa83ae88769b9818a56e77d0.
-/

open Finset
namespace Rainbow.Tiers
open Cuts
variable {V : Type*} [DecidableEq V] {k : ℕ}
  {X Y : Finset V} {c d : V → V → Fin k}

private theorem assign (d : Fin k) (w : Fin k → ℕ) (I : Finset (Fin k))
    (S : Finset V) (hs : (∑ i ∈ I, w i) = S.card) :
    ∃ f : V → Fin k, ∀ i, (S.filter fun x => f x = i).card = if i ∈ I then w i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := card_eq_zero.mp (by simpa using hs.symm)
    exact ⟨fun _ => d, by simp [this]⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hs
    obtain ⟨T,sub,ht⟩ := exists_subset_card_eq (show w i ≤ S.card by omega)
    obtain ⟨f,hf⟩ := ih (S \ T) (by rw [card_sdiff sub]; omega)
    refine ⟨fun x => if x ∈ T then i else f x, ?_⟩
    intro j
    rw [← sdiff_union_of_subset sub,filter_union,
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sdiff_disjoint)]
    have hr : (S \ T).filter (fun x => (if x ∈ T then i else f x) = j) =
        (S \ T).filter (fun x => f x = j) := by
      apply filter_congr
      intro x hx
      rw [if_neg (mem_sdiff.mp hx).2]
    have hl : T.filter (fun x => (if x ∈ T then i else f x) = j) =
        T.filter (fun _ => i = j) := by
      apply filter_congr
      intro x hx
      rw [if_pos hx]
    rw [hr,hl,hf]
    by_cases h : i = j
    · subst j
      simp [hi,ht]
    · simp [h,Ne.symm h]

private noncomputable def weight (c : V → V → Fin k) (X Y : Finset V) (i : Fin k) :=
  ∑ u ∈ X, ∑ v ∈ Y, if u ≠ v ∧ c u v = i then 1 else 0

private lemma weight_eq (eq : ∀ u ∈ X, ∀ v ∈ Y, c u v = d u v) (i : Fin k) :
    weight c X Y i = weight d X Y i := by
  unfold weight
  refine sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => ?_))
  rw [eq u hu v hv]

private lemma strip (dis : Disjoint X Y) (r : V → Fin k)
    (col : ∀ u ∈ X, ∀ v ∈ Y, c u v = r u) (i : Fin k) :
    weight c X Y i = (X.filter fun u => r u = i).card * Y.card := by
  rw [← smul_eq_mul,← sum_const,sum_filter]
  unfold weight
  apply sum_congr rfl
  intro u hu
  have row : (∑ v ∈ Y, if u ≠ v ∧ c u v = i then 1 else 0) =
      ∑ _v ∈ Y, if r u = i then 1 else 0 := by
    refine sum_congr rfl (fun v hv => ?_)
    have ne : u ≠ v := fun e => disjoint_left.mp dis hu (e.symm ▸ hv)
    simp [ne,col u hu v hv]
  rw [row]
  by_cases h : r u = i <;> simp [h]

/-- Append a group of columns with a fresh label. Empty groups also work. -/
private lemma rectangle {x U p : ℕ} {e : Money k}
    (hk : 1 ≤ k) (hx : X.card = x) (rows : Rows x p U e)
    (hy : Y.card = U) (dis : Disjoint X Y) :
    ∃ (r : V → V → Fin k) (f : V → ℕ), (∀ v ∈ Y, f v < p) ∧
      (∀ u ∈ X, ∀ v ∈ Y, ∀ z ∈ Y, f v = f z → r u v = r u z) ∧
      ∀ i, weight r X Y i = e i := by
  induction rows generalizing Y with
  | nil =>
    have emp := card_eq_zero.mp hy
    exact ⟨fun _ _ => ⟨0,hk⟩,fun _ => 0,by simp [emp],by simp [emp],by simp [emp,weight]⟩
  | @step p U t e g _ pay ih =>
    obtain ⟨T,sub,ht⟩ := exists_subset_card_eq (show t ≤ Y.card by omega)
    let S := Y \ T
    have hs : S.card = U := by unfold S; rw [card_sdiff sub]; omega
    obtain ⟨r,f,limit,row,paid⟩ := ih hs (dis.mono_right sdiff_subset)
    obtain ⟨m,ms,mul⟩ := pay
    obtain ⟨s,count⟩ := assign ⟨0,hk⟩ m univ X (ms.trans hx.symm)
    let q := fun u v => if v ∈ T then s u else r u v
    let b := fun v => if v ∈ T then p else f v
    have old (v) (hv : v ∈ Y) (out : v ∉ T) : f v < p :=
      limit _ (mem_sdiff.mpr ⟨hv,out⟩)
    refine ⟨q,b,?_,?_,?_⟩
    · intro v hv
      by_cases z : v ∈ T
      · simp [b,z]
      simpa [b,z] using Nat.lt_succ_of_lt (old v hv z)
    · intro u hu v hv z hz eq
      by_cases vt : v ∈ T <;> by_cases zt : z ∈ T
      · simp [q,vt,zt]
      · simp only [b,if_pos vt,if_neg zt] at eq
        exact ((old z hz zt).ne eq.symm).elim
      · simp only [b,if_neg vt,if_pos zt] at eq
        exact ((old v hv vt).ne eq).elim
      · simp only [b,if_neg vt,if_neg zt] at eq
        simp only [q,if_neg vt,if_neg zt]
        exact row u hu v (mem_sdiff.mpr ⟨hv,vt⟩) z (mem_sdiff.mpr ⟨hz,zt⟩) eq
    intro i
    have split : weight q X Y i = weight q X S i + weight q X T i := by
      have union : S ∪ T = Y := sdiff_union_of_subset sub
      have dj : Disjoint S T := sdiff_disjoint
      conv_lhs => rw [← union]
      simp only [weight,sum_union dj,sum_add_distrib]
    have left : weight q X S i = weight r X S i :=
      weight_eq (fun _ _ _ hv => if_neg (mem_sdiff.mp hv).2) i
    have right : weight q X T i = (X.filter fun u => s u = i).card * T.card :=
      strip (dis.mono_right sub) s (fun _ _ _ hv => if_pos hv) i
    rw [split,left,paid,right,count,if_pos (mem_univ i),ht,← mul]

private lemma inner (eq : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v) (i : Fin k) :
    weight c X X i = mass d X {i} := by
  rw [weight_eq eq]
  simp only [weight,mass,pairs,card_filter,sum_product,mem_singleton]

private lemma parts {r b : V → V → Fin k}
    (sym : ∀ u v, c u v = c v u) (dis : Disjoint X Y)
    (xx : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v)
    (xy : ∀ u ∈ X, ∀ v ∈ Y, c u v = r u v)
    (yy : ∀ u ∈ Y, ∀ v ∈ Y, c u v = b u v) (i : Fin k) :
    mass c (X ∪ Y) {i} = mass d X {i} + 2 * weight r X Y i + mass b Y {i} := by
  have split : mass c (X ∪ Y) {i} =
      weight c X X i + weight c X Y i + (weight c Y X i + weight c Y Y i) := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,weight,sum_union dis,
      sum_add_distrib]
  have swap : weight c Y X i = weight c X Y i := by
    unfold weight
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
    simp only [sym v u,ne_comm (a := v)]
  rw [split,inner xx i,inner yy i,swap,weight_eq xy i]
  omega

omit [DecidableEq V] in
private lemma restrict_cycle (eq : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v) {l : ℕ}
    (cycle : RingIn c X ∅ l) : RingIn d X ∅ l := by
  obtain ⟨a,cl,vi,ei,mem⟩ := cycle
  refine ⟨a,cl,vi,ei.congr ?_,fun i hi => ⟨(mem i hi).1,by simp⟩⟩
  intro i hi
  have il := mem_range.mp hi
  apply eq _ (mem i il).1
  rcases Nat.lt_or_eq_of_le (show i+1 ≤ l by omega) with lt|e
  · exact (mem _ lt).1
  rw [e,cl]
  exact (mem 0 (by omega)).1

/-- Each side is independently realized by its own cut plan. The
rectangle contributes once in each orientation to the ordered mass. -/
theorem paint {k n x U p : ℕ} {a b d w : Money k}
    (hk : 1 ≤ k) (hn : n = x+U) (px : Plan x a) (py : Plan U b)
    (rows : Rows x p U d) (sum : ∀ i, w i = b i + (a i + d i)) :
    ∃ c : Fin n → Fin n → Fin k, Exact w c ∧ Template p c := by
  obtain ⟨Y,sub,hy⟩ := exists_subset_card_eq
    (show U ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  let X := univ \ Y
  have hx : X.card = x := by
    unfold X
    rw [card_sdiff sub,card_univ,Fintype.card_fin]
    omega
  have dis : Disjoint X Y := sdiff_disjoint
  have allXY : X ∪ Y = univ := sdiff_union_of_subset sub
  obtain ⟨s,ss,ws,ns⟩ := Realization.on_set hk px X hx
  obtain ⟨t,st,wt,nt⟩ := Realization.on_set hk py Y hy
  obtain ⟨r,f,limit,row,paid⟩ := rectangle hk hx rows hy dis
  let c : Fin n → Fin n → Fin k := fun u v =>
    if u ∈ Y then (if v ∈ Y then t u v else r v u)
    else (if v ∈ Y then r u v else s u v)
  have sym (u v : Fin n) : c u v = c v u := by
    by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y <;> simp [c,hu,hv,ss u v,st u v]
  have xx : ∀ u ∈ X, ∀ v ∈ X, c u v = s u v := by
    intro u hu v hv
    simp [c,(mem_sdiff.mp hu).2,(mem_sdiff.mp hv).2]
  have xy : ∀ u ∈ X, ∀ v ∈ Y, c u v = r u v := by
    intro u hu v hv
    simp [c,(mem_sdiff.mp hu).2,hv]
  have yy : ∀ u ∈ Y, ∀ v ∈ Y, c u v = t u v := by
    intro u hu v hv
    simp [c,hu,hv]
  refine ⟨c,⟨sym,?_⟩,Y,f,?_,?_,?_,?_⟩
  · intro i
    have e := parts sym dis xx xy yy i
    rw [allXY,ws,wt,paid] at e
    rw [sum,e]
    ring
  · have bound : Y.image f ⊆ range p := by
      intro j hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (limit v hv)
    exact (card_le_card bound).trans_eq (card_range p)
  · intro u hu v hv z hz eq
    have ux : u ∈ X := mem_sdiff.mpr ⟨mem_univ _,hu⟩
    rw [xy u ux v hv,xy u ux z hz]
    exact row u ux v hv z hz eq
  · intro l hl cycle
    exact nt l hl (restrict_cycle yy cycle)
  · intro l hl cycle
    exact ns l hl (restrict_cycle xx cycle)

end Rainbow.Tiers
