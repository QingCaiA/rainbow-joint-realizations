import Rainbow.Saturation

/-! Conservation of missing edges in the nested marking construction. -/
namespace Rainbow.Defect
open Finset Graph
variable {W : Type*} {X S T Z P : Finset W} {G M : W → W → Prop}
  {r : W → ℕ} {a x y z : W}

/-- The induced graph is a forest, in leaf-removal form. -/
def Leaves (G : W → W → Prop) (S : Finset W) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T,
    ∀ u ∈ T, ∀ v ∈ T, G x u → G x v → u = v

/-- Count vertices in Z and outside vertices with no neighbour in Z,
always working inside the tested set T. -/
noncomputable def charged (G : W → W → Prop) (T Z : Finset W) : Finset W := by
  classical
  exact T.filter fun x => x ∈ Z ∨ ∀ y ∈ T, G x y → y ∉ Z

private lemma mem_charge :
    x ∈ charged G T Z ↔ x ∈ T ∧ (x ∈ Z ∨ ∀ y ∈ T, G x y → y ∉ Z) := by
  classical
  exact mem_filter

private def Full (G : W → W → Prop) (r : W → ℕ) (S : Finset W) (x : W) : Prop :=
  x ∈ S ∧ ∃ u ∈ S, ∃ v ∈ S, r x ≤ r u ∧ r x ≤ r v ∧ G x u ∧ G x v ∧ u ≠ v

private lemma enlarge (sub : T ⊆ S) (h : Full G r T x) : Full G r S x := by
  obtain ⟨hx,u,hu,v,hv,t⟩ := h
  exact ⟨sub hx,u,sub hu,v,sub hv,t⟩

private def Choice (G M : W → W → Prop) (r : W → ℕ) (X S Z : Finset W) : Prop :=
  ((¬ ∃ x, Full G r S x) ∧ Z = ∅) ∨
  ∃ a, Full G r S a ∧ (∀ x, Full G r S x → r x ≤ r a) ∧
    ∀ z, z ∈ Z ↔ z ∈ X ∧ M a z

private lemma choose_set (G M : W → W → Prop) (r : W → ℕ) (X S : Finset W) :
    ∃ Z, Choice G M r X S Z := by
  classical
  by_cases yes : ∃ x, Full G r S x
  · obtain ⟨x,hx⟩ := yes
    let A := S.filter (Full G r S)
    obtain ⟨a,ha,mx⟩ := exists_max_image A r ⟨x,mem_filter.mpr ⟨hx.1,hx⟩⟩
    exact ⟨X.filter (M a),.inr ⟨a,(mem_filter.mp ha).2,
      fun v hv => mx v (mem_filter.mpr ⟨hv.1,hv⟩),fun _ => mem_filter⟩⟩
  exact ⟨∅,.inl ⟨yes,rfl⟩⟩

/-- Every row with two later neighbours is outside Z and hits Z even
when the row and the two neighbours are tested in a smaller subset. -/
private lemma paid (p : Cone.Pattern X G r M) (s : S ⊆ X)
    (q : Choice G M r X S Z) (t : T ⊆ S) (full : Full G r T x) :
    x ∉ Z ∧ ∃ u ∈ T, G x u ∧ u ∈ Z := by
  have h := enlarge t full
  rcases q with ⟨no,_⟩ | ⟨a,_,mx,m⟩
  · exact (no ⟨x,h⟩).elim
  obtain ⟨hx,u,hu,v,hv,lu,lv,xu,xv,ne⟩ := full
  obtain ⟨free,marks⟩ := p.split x (s (t hx)) u (s (t hu)) v (s (t hv)) lu lv xu xv ne
  refine ⟨fun e => free a ((m x).mp e).2,?_⟩
  rcases marks with g|g
  · exact ⟨u,hu,xu,(m u).mpr ⟨s (t hu),p.nested _ _ _ (mx _ h) g.1⟩⟩
  exact ⟨v,hv,xv,(m v).mpr ⟨s (t hv),p.nested _ _ _ (mx _ h) g.1⟩⟩

private lemma peels (r : W → ℕ) (no : ∀ x, ¬ Full G r T x) : Leaves G T := by
  intro U su ne
  obtain ⟨x,hx,low⟩ := exists_min_image U r ne
  refine ⟨x,hx,?_⟩
  intro u hu v hv xu xv
  by_contra d
  exact no x (enlarge su ⟨hx,u,hu,v,hv,low u hu,low v hv,xu,xv,d⟩)

variable [DecidableEq W] [DecidableRel G]

/-- Local numerical tests. Vertices outside S do not count. -/
structure Account (G : W → W → Prop) [DecidableRel G] (S Z : Finset W) : Prop where
  rest : Leaves G (S \ Z)
  side : Leaves G (S ∩ Z)
  width : twiceEdges G S + 2*(S ∩ Z).card + 4 ≤ 4*S.card
  local_bound : ∀ T ⊆ S, T.Nonempty →
    twiceEdges G T + 2*(charged G T Z).card + 2 ≤ 4*T.card
  total : 2*S.card ≤ twiceEdges G S →
    twiceEdges G S + 2*(charged G S Z).card + 4 ≤ 4*S.card

/-- Each subset has its own cut. The ambient sets giving the cuts
are linearly ordered by inclusion and depend monotonically on the subset. -/
def NestedCuts (G : W → W → Prop) [DecidableRel G] (X : Finset W) : Prop :=
  ∃ R : Finset W → Finset W, (∀ S, R S ⊆ X) ∧ Monotone R ∧
    (∀ S T, R S ⊆ R T ∨ R T ⊆ R S) ∧
    ∀ S ⊆ X, 2 ≤ S.card → Account G S (R S)

omit [DecidableEq W] in
private lemma cap (p : Cone.Pattern X G r M) (hx : x ∈ X)
    (sub : T ⊆ X) (lo : ∀ v ∈ T, r x ≤ r v) :
    (T.filter (G x)).card ≤ 2 := by
  classical
  let F := T.filter (G x)
  have cut (i) (hi : i ∈ F) (j) (hj : j ∈ F) (e : i ≠ j) :=
    (p.split x hx i (sub (mem_filter.mp hi).1) j (sub (mem_filter.mp hj).1)
      (lo i (mem_filter.mp hi).1) (lo j (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 e).2
  have h : (F.filter (M x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra d
    obtain ⟨fi,mi⟩ := mem_filter.mp hi
    obtain ⟨fj,mj⟩ := mem_filter.mp hj
    exact (cut i fi j fj d).elim (fun g => g.2 mj) (fun g => g.2 mi)
  have n : (F.filter (fun u => ¬ M x u)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra d
    obtain ⟨fi,mi⟩ := mem_filter.mp hi
    obtain ⟨fj,mj⟩ := mem_filter.mp hj
    exact (cut i fi j fj d).elim (fun g => mi g.1) (fun g => mj g.1)
  change F.card ≤ 2
  rw [← filter_card_add_filter_neg_card_eq_card (M x)]
  exact Nat.add_le_add h n

omit [DecidableEq W] in
private lemma weak (hx : x ∈ S) (st : T ⊆ S) (lo : ∀ v ∈ T, r x ≤ r v)
    (h : ¬ Full G r S x) : (T.filter (G x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨tu,xu⟩ := mem_filter.mp hu
  obtain ⟨tv,xv⟩ := mem_filter.mp hv
  by_contra d
  exact h ⟨hx,u,st tu,v,st tv,lo _ tu,lo _ tv,xu,xv,d⟩

private lemma row_cost (t : T = S.erase x) (hx : x ∈ S)
    (hi : (T.filter (G x)).card ≤ 2) (lo : x ∈ P → (T.filter (G x)).card ≤ 1) :
    (S ∩ P).card + (T.filter (G x)).card ≤ (T ∩ P).card + 2 := by
  by_cases h : x ∈ P
  · have bound := lo h
    have e : (S ∩ P).erase x = T ∩ P := by ext; simp [t,and_assoc,and_left_comm,and_comm]
    have n := card_erase_add_one (mem_inter.mpr ⟨hx,h⟩)
    rw [e] at n
    omega
  have e : S ∩ P = T ∩ P := by
    ext v
    simp only [mem_inter,t,mem_erase]
    exact ⟨fun z => ⟨⟨fun a => h (a ▸ z.2),z.1⟩,z.2⟩,fun z => ⟨z.1.2,z.2⟩⟩
  rw [e]
  exact Nat.add_le_add_left hi _

/-- Each counted row has at most one later neighbour. One more unit
is saved at the last vertex. -/
private lemma debit (p : Cone.Pattern X G r M) (sym : ∀ i j, G i j → G j i)
    (loop : ∀ i, ¬ G i i) (S : Finset W) (s : S ⊆ X) (ne : S.Nonempty)
    (ok : ∀ v ∈ P, ¬ Full G r S v) :
    twiceEdges G S + 2*(S ∩ P).card + 2 ≤ 4*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,low⟩ := exists_min_image S r ne
    let T := S.erase x
    have st : T ⊆ S := erase_subset _ _
    have nt : T.card+1 = S.card := card_erase_add_one hx
    have lo (v) (hv : v ∈ T) := low v (st hv)
    have eq : twiceEdges G S = twiceEdges G T + 2*(T.filter (G x)).card := by
      rw [← edge_insert sym loop (show x ∉ T from not_mem_erase _ _)]
      rw [show insert x T = S from insert_erase hx]
    have cost := row_cost (T := T) (P := P) rfl hx (cap p (s hx) (st.trans s) lo)
      (fun e => weak hx st lo (ok _ e))
    rcases T.eq_empty_or_nonempty with empty|tn
    · have zero : twiceEdges G T = 0 := by simp [empty,twiceEdges]
      rw [zero,empty] at eq
      rw [empty] at nt
      simp only [card_empty,filter_empty] at eq nt
      have h := card_le_card (inter_subset_left (s₁ := S) (s₂ := P))
      omega
    have prev := ih T (erase_ssubset hx) (st.trans s) tn
      (fun v hv e => ok v hv (enlarge st e))
    omega

omit [DecidableEq W] [DecidableRel G] in
private lemma not_full (p : Cone.Pattern X G r M) (s : S ⊆ X)
    (q : Choice G M r X S Z) (t : T ⊆ S)
    (xp : x ∈ charged G S Z) : ¬ Full G r T x := by
  intro h
  obtain ⟨no,u,tu,xu,uz⟩ := paid p s q t h
  exact (mem_charge.mp xp).2.elim no (fun e => e u (t tu) xu uz)

/-- Preserve a marked vertex and a late unmarked vertex as long as
possible. When one disappears, recover a second unit at the boundary. -/
private lemma reserve (p : Cone.Pattern X G r M) (sym : ∀ i j, G i j → G j i)
    (loop : ∀ i, ¬ G i i) (s : S ⊆ X) (q : Choice G M r X S Z)
    (marks : ∀ v, v ∈ Z ↔ v ∈ X ∧ M a v)
    (U : Finset W) (su : U ⊆ S) (has : ∃ u ∈ U, u ∈ Z)
    (late : ∃ z ∈ U, r a ≤ r z ∧ z ∉ Z) :
    twiceEdges G U + 2*(U ∩ charged G S Z).card + 4 ≤ 4*U.card := by
  let P := charged G S Z
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨u,hu,zu⟩ := has
    obtain ⟨z,hz,az,nz⟩ := late
    obtain ⟨x,hx,low⟩ := exists_min_image U r ⟨u,hu⟩
    let T := U.erase x
    have st : T ⊆ U := erase_subset _ _
    have ts := st.trans su
    have nt : T.card+1 = U.card := card_erase_add_one hx
    have lo (v) (hv : v ∈ T) := low v (st hv)
    have eq : twiceEdges G U = twiceEdges G T + 2*(T.filter (G x)).card := by
      rw [← edge_insert sym loop (show x ∉ T from not_mem_erase _ _)]
      rw [show insert x T = U from insert_erase hx]
    have cost := row_cost (T := T) (P := P) rfl hx (cap p (s (su hx)) (ts.trans s) lo)
      (fun e => weak hx st lo (not_full p s q su e))
    have tn : T.Nonempty := by
      by_cases e : u = x
      · exact ⟨z,mem_erase.mpr ⟨fun h => nz (h.symm ▸ (e ▸ zu : x ∈ Z)),hz⟩⟩
      exact ⟨u,mem_erase.mpr ⟨e,hu⟩⟩
    have prev := debit (P := P) p sym loop T (ts.trans s) tn
      (fun _ hv => not_full p s q ts hv)
    have extra : (U ∩ P).card ≤ (T ∩ P).card + 1 := by
      have sub : U ∩ P ⊆ insert x (T ∩ P) := by
        intro i hi
        obtain ⟨ui,pi⟩ := mem_inter.mp hi
        by_cases e : i = x
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨e,ui⟩,pi⟩)
      exact (card_le_card sub).trans (card_insert_le _ _)
    change twiceEdges G U + 2*(U ∩ P).card + 4 ≤ 4*U.card
    by_cases marked : ∃ b ∈ T, b ∈ Z
    · by_cases other : ∃ v ∈ T, r a ≤ r v ∧ v ∉ Z
      · have g := ih T (erase_ssubset hx) ts marked other
        change twiceEdges G T + 2*(T ∩ P).card + 4 ≤ 4*T.card at g
        omega
      have zx : z = x := of_not_not fun ne => other ⟨z,mem_erase.mpr ⟨ne,hz⟩,az,nz⟩
      subst z
      have all (i) (hi : i ∈ T) : i ∈ Z :=
        of_not_not fun e => other ⟨i,hi,az.trans (lo i hi),e⟩
      have one : (T.filter (G x)).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨ti,xi⟩ := mem_filter.mp hi
        obtain ⟨tj,xj⟩ := mem_filter.mp hj
        have yes (v) (hv : v ∈ T) := p.nested _ _ _ az ((marks v).mp (all _ hv)).2
        by_contra d
        exact (p.split x (s (su hx)) i (s (ts ti)) j (s (ts tj))
          (lo _ ti) (lo _ tj) xi xj d).2.elim
          (fun h => h.2 (yes _ tj)) (fun h => h.2 (yes _ ti))
      by_cases e : x ∈ P
      · have h := (mem_charge.mp e).2.resolve_left nz
        have zero : (T.filter (G x)).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_not_mem.mpr
          intro i hi
          obtain ⟨ti,xi⟩ := mem_filter.mp hi
          exact h i (ts ti) xi (all _ ti)
        omega
      have sub : U ∩ P ⊆ T ∩ P := by
        intro i hi
        obtain ⟨ui,pi⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => e (h ▸ pi),ui⟩,pi⟩
      have := card_le_card sub
      omega
    have ux : u = x := of_not_not fun ne => marked ⟨u,mem_erase.mpr ⟨ne,hu⟩,zu⟩
    subst u
    by_cases zero : (T.filter (G x)).card = 0
    · omega
    obtain ⟨v,tv⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨tv,xv⟩ := mem_filter.mp tv
    have vp : v ∉ P := by
      intro h
      exact (mem_charge.mp h).2.elim (fun e => marked ⟨v,tv,e⟩)
        (fun e => e x (su hx) (sym _ _ xv) zu)
    have thin := debit (P := T) p sym loop T (ts.trans s) tn (by
      intro i _ f
      obtain ⟨_,j,tj,_,zj⟩ := paid p s q ts f
      exact marked ⟨j,tj,zj⟩)
    rw [inter_self] at thin
    have lt : (T ∩ P).card < T.card := card_lt_card
      ⟨inter_subset_left,fun e => vp (mem_inter.mp (e tv)).2⟩
    omega

private theorem account (p : Cone.Pattern X G r M) (sym : ∀ i j, G i j → G j i)
    (loop : ∀ i, ¬ G i i) (s : S ⊆ X) (q : Choice G M r X S Z) (size : 2 ≤ S.card) :
    Account G S Z := by
  have rest : Leaves G (S \ Z) := by
    apply peels r
    intro i h
    obtain ⟨_,j,hj,_,zj⟩ := paid p s q sdiff_subset h
    exact (mem_sdiff.mp hj).2 zj
  have side : Leaves G (S ∩ Z) := by
    apply peels r
    intro i h
    exact (paid p s q inter_subset_left h).1 (mem_inter.mp h.1).2
  have test (T) (t : T ⊆ S) (ne : T.Nonempty) :
      twiceEdges G T + 2*(charged G T Z).card + 2 ≤ 4*T.card := by
    have inc : charged G T Z ⊆ T := fun _ h => (mem_charge.mp h).1
    have d := debit (P := charged G T Z) p sym loop T (t.trans s) ne (by
      intro i hi f
      obtain ⟨no,u,tu,iu,zu⟩ := paid p s q t f
      exact (mem_charge.mp hi).2.elim no (fun e => e u tu iu zu))
    rwa [inter_eq_right.mpr inc] at d
  rcases q with h | h
  · obtain ⟨no,rfl⟩ := h
    have d := debit (P := S) p sym loop S s (card_pos.mp (by omega))
      (fun v _ f => no ⟨v,f⟩)
    rw [inter_self] at d
    refine ⟨rest,side,?_,test,fun _ => by omega⟩
    rw [inter_empty,card_empty]; omega
  have yes : Choice G M r X S Z := .inr h
  obtain ⟨a,⟨sa,i,si,j,sj,ai,aj,ei,ej,ne⟩,_,marks⟩ := h
  have both : (∃ u ∈ S, u ∈ Z) ∧ (∃ z ∈ S, r a ≤ r z ∧ z ∉ Z) := by
    rcases (p.split a (s sa) i (s si) j (s sj) ai aj ei ej ne).2 with m | m
    · exact ⟨⟨i,si,(marks i).mpr ⟨s si,m.1⟩⟩,j,sj,aj,fun e => m.2 ((marks j).mp e).2⟩
    exact ⟨⟨j,sj,(marks j).mpr ⟨s sj,m.1⟩⟩,i,si,ai,fun e => m.2 ((marks i).mp e).2⟩
  have bound := reserve p sym loop s yes marks S Subset.rfl both.1 both.2
  have inc : charged G S Z ⊆ S := fun _ e => (mem_charge.mp e).1
  rw [inter_eq_right.mpr inc] at bound
  have sub : S ∩ Z ⊆ charged G S Z := fun _ e =>
    mem_charge.mpr ⟨(mem_inter.mp e).1,.inl (mem_inter.mp e).2⟩
  have := card_le_card sub
  exact ⟨rest,side,by omega,test,fun _ => bound⟩

/-- One nested family supplies every induced subgraph test simultaneously. -/
theorem nested_cuts (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Cone.Pattern X G r M) : NestedCuts G X := by
  choose R hr using choose_set G M r X
  refine ⟨R,?_,?_,?_,fun S s n => account p sym loop s (hr S) n⟩
  · intro S
    rcases hr S with ⟨_,h⟩|⟨a,_,_,m⟩
    · rw [h]; exact empty_subset _
    exact fun i hi => ((m i).mp hi).1
  · intro S T st
    rcases hr S with ⟨_,h⟩|⟨a,f,_,ma⟩
    · rw [h]; exact empty_subset _
    rcases hr T with ⟨no,_⟩|⟨b,_,mx,mb⟩
    · exact (no ⟨a,enlarge st f⟩).elim
    intro i hi
    obtain ⟨xi,mi⟩ := (ma i).mp hi
    exact (mb i).mpr ⟨xi,p.nested _ _ _ (mx a (enlarge st f)) mi⟩
  intro S T
  rcases hr S with ⟨_,h⟩|⟨a,_,_,ma⟩
  · left; rw [h]; exact empty_subset _
  rcases hr T with ⟨_,h⟩|⟨b,_,_,mb⟩
  · right; rw [h]; exact empty_subset _
  rcases le_total (r a) (r b) with le | le
  · left
    intro i hi
    obtain ⟨xi,mi⟩ := (ma i).mp hi
    exact (mb i).mpr ⟨xi,p.nested _ _ _ le mi⟩
  right
  intro i hi
  obtain ⟨xi,mi⟩ := (mb i).mp hi
  exact (ma i).mpr ⟨xi,p.nested _ _ _ le mi⟩

/-- If the deficit is at most d, deletion of at most d+1 vertices
leaves a forest. Count the deleted and undominated vertices together. -/
theorem deficit_budget (nest : NestedCuts G X) (sub : S ⊆ X) (size : 2 ≤ S.card)
    {d : ℕ} (density : 4*S.card ≤ twiceEdges G S + 6 + 2*d) :
    ∃ Z ⊆ S, Leaves G Z ∧ Leaves G (S \ Z) ∧ Z.card ≤ d+1 ∧
      (charged G S Z).card ≤ d+2 ∧
      (2*S.card ≤ twiceEdges G S → (charged G S Z).card ≤ d+1) := by
  obtain ⟨R,_,_,_,h⟩ := nest
  obtain ⟨l,r',w,local',total⟩ := h S sub size
  have lo := local' S Subset.rfl (card_pos.mp (by omega))
  have eq : S \ (S ∩ R S) = S \ R S := by ext; simp
  have eq' : charged G S (S ∩ R S) = charged G S (R S) := by
    ext x
    rw [mem_charge,mem_charge]
    by_cases sx : x ∈ S
    · simp only [sx,mem_inter,true_and]
      exact or_congr_right ⟨fun h y sy xy g => h y sy xy ⟨sy,g⟩,
        fun h y sy xy g => h y sy xy g.2⟩
    simp [sx]
  refine ⟨_,inter_subset_left,r',by rw [eq];exact l,by omega,?_,?_⟩
  · rw [eq']; omega
  intro dense
  rw [eq']
  have := total dense
  omega


/-! Additional result for a single, row-independent marking. -/

/-- The very same set pays on every induced subgraph that cannot
be peeled. No density assumption is needed for the two-unit saving. -/
theorem uniform_account {P : W → Prop}
    (p : Cone.Pattern X G r (fun _ z => P z))
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i) :
    ∃ A ⊆ X, ∀ S ⊆ X, 2 ≤ S.card → ¬ Leaves G S →
      Account G S A ∧ twiceEdges G S + 2*(charged G S A).card + 4 ≤ 4*S.card := by
  classical
  let A := X.filter P
  refine ⟨A,filter_subset _ _,?_⟩
  intro S sub size no
  obtain ⟨Z,h⟩ := choose_set G (fun _ z => P z) r X S
  rcases h with ⟨none,_⟩ | ⟨a,full,hi,m⟩
  · exact (no (peels r (fun x hx => none ⟨x,hx⟩))).elim
  have eq : Z = A := by ext z; exact (m z).trans mem_filter.symm
  subst Z
  have q : Choice G (fun _ z => P z) r X S A := .inr ⟨a,full,hi,m⟩
  refine ⟨account p sym loop sub q size,?_⟩
  obtain ⟨ha,i,si,j,sj,ai,aj,ei,ej,ne⟩ := full
  have both : (∃ u ∈ S, u ∈ A) ∧ (∃ z ∈ S, r a ≤ r z ∧ z ∉ A) := by
    rcases (p.split a (sub ha) i (sub si) j (sub sj) ai aj ei ej ne).2 with l | l
    · exact ⟨⟨i,si,(m i).mpr ⟨sub si,l.1⟩⟩,j,sj,aj,fun e => l.2 ((m j).mp e).2⟩
    exact ⟨⟨j,sj,(m j).mpr ⟨sub sj,l.1⟩⟩,i,si,ai,fun e => l.2 ((m i).mp e).2⟩
  have bd := reserve (a:=a) p sym loop sub q m S Subset.rfl both.1 both.2
  have inc : charged G S A ⊆ S := fun _ e => (mem_charge.mp e).1
  rwa [inter_eq_right.mpr inc] at bd

end Rainbow.Defect
