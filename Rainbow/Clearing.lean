import Rainbow.ClearDefs
import Rainbow.Saturation

/-! Defect one for graphs without triangles.
The last four vertices select an edge that already contains every
possible mark from earlier rows. -/
namespace Rainbow.Defect
open Finset Graph
variable {W : Type*} [DecidableEq W] {X S T : Finset W}
  {G M : W → W → Prop} {r : W → ℕ} {a b x y z : W}

variable [DecidableRel G]

/-- The two possible neighbours of a full row, in marked-first order. -/
private lemma shares (p : Cone.Pattern X G r M) (hx : x ∈ X)
    (sub : T ⊆ X) (lo : ∀ v ∈ T, r x ≤ r v) :
    (T.filter (G x)).card ≤ 2 ∧
    (2 ≤ (T.filter (G x)).card → (∀ w, ¬ M w x) ∧
      ∃ y ∈ T, ∃ z ∈ T, G x y ∧ G x z ∧ M x y ∧ ¬ M x z ∧
        ∀ u ∈ T, G x u → u = y ∨ u = z) := by
  by_cases h : (T.filter (G x)).card < 2
  · exact ⟨h.le,fun e => (not_le_of_gt h e).elim⟩
  obtain ⟨u,hu,v,hv,d⟩ := one_lt_card.mp (lt_of_not_ge (show
    ¬ (T.filter (G x)).card ≤ 1 by omega))
  have cut (i) (ti : i ∈ T) (j) (tj : j ∈ T) (xi : G x i) (xj : G x j) :=
    p.split x hx i (sub ti) j (sub tj) (lo i ti) (lo j tj) xi xj
  obtain ⟨tu,xu⟩ := mem_filter.mp hu
  obtain ⟨tv,xv⟩ := mem_filter.mp hv
  obtain ⟨free,sel⟩ := cut u tu v tv xu xv d
  obtain ⟨y,ty,z,tz,xy,xz,my,mz⟩ :
      ∃ y ∈ T, ∃ z ∈ T, G x y ∧ G x z ∧ M x y ∧ ¬ M x z := by
    rcases sel with l | l
    · exact ⟨u,tu,v,tv,xu,xv,l⟩
    exact ⟨v,tv,u,tu,xv,xu,l⟩
  have only (w) (tw : w ∈ T) (xw : G x w) : w = y ∨ w = z := by
    by_cases mw : M x w
    · left
      by_contra ne
      exact (cut w tw y ty xw xy ne).2.elim (fun t => t.2 my) (fun t => t.2 mw)
    right
    by_contra ne
    exact (cut w tw z tz xw xz ne).2.elim (fun t => mw t.1) (fun t => mz t.1)
  have lim : T.filter (G x) ⊆ {y,z} := by
    intro w hw
    simpa only [mem_insert,mem_singleton] using only w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  exact ⟨(card_le_card lim).trans ((card_insert_le _ _).trans (by simp)),
    fun _ => ⟨free,y,ty,z,tz,xy,xz,my,mz,only⟩⟩

private lemma empty_pair (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (yz : ¬ G y z) : twiceEdges G {y,z} = 0 := by
  have zy : ¬ G z y := mt (sym z y) yz
  unfold twiceEdges
  apply sum_eq_zero
  intro u hu
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨hv,e⟩ := mem_filter.mp hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact loop _ e
  · exact yz e
  · exact zy e
  exact loop _ e

private def Witness (G M : W → W → Prop) (r : W → ℕ) (S : Finset W) (a b : W) : Prop :=
  a ∈ S ∧ b ∈ S ∧ G a b ∧ ThinRest G S a b ∧
  (∀ v ∈ S, v ≠ a → v ≠ b → G v a ∨ G v b) ∧
  (∀ w, (∀ v ∈ S, r w ≤ r v) → ∀ u ∈ S, M w u → u = a ∨ u = b)

/-- The final three vertices contain a nonedge yz. There are two edges,
so the third vertex is their common neighbour. -/
private lemma last_three (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (ty : y ∈ T) (tz : z ∈ T) (ne : y ≠ z) (none : ¬ G y z)
    (size : T.card = 3) (full : 4 ≤ twiceEdges G T) :
    ∃ b ∈ T, G y b ∧ G z b ∧ (∀ u ∈ T, u = y ∨ u = b ∨ u = z) := by
  have sub : ({y,z} : Finset W) ⊆ T := insert_subset ty (singleton_subset_iff.mpr tz)
  have lt : ({y,z} : Finset W).card < T.card := by rw [card_pair ne,size]; omega
  obtain ⟨b,tb,nb⟩ := exists_mem_not_mem_of_card_lt_card lt
  have all : insert b {y,z} = T :=
    eq_of_subset_of_card_le (insert_subset tb sub)
      (by rw [card_insert_of_not_mem nb,card_pair ne,size])
  have count := edge_insert sym loop nb
  rw [all,empty_pair sym loop none] at count
  have eq : ({y,z} : Finset W).filter (G b) = {y,z} :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_pair ne]; omega)
  have hit (i) (hi : i ∈ ({y,z} : Finset W)) : G i b :=
    sym _ _ (mem_filter.mp (show i ∈ ({y,z} : Finset W).filter (G b) by rw [eq]; exact hi)).2
  refine ⟨b,tb,hit _ (by simp),hit _ (by simp),?_⟩
  intro u hu
  rw [← all,mem_insert,mem_insert,mem_singleton] at hu
  exact hu.elim (fun e => .inr (.inl e)) (fun e => e.imp_right Or.inr)

omit [DecidableRel G] in
private lemma extendWitness (t : T = S.erase x)
    (thin : ThinRest G T a b) (hit : y = a ∨ y = b)
    (only : ∀ u ∈ T, G x u → u = y ∨ u = z) (loop : ∀ u, ¬ G u u) :
    ThinRest G S a b := by
  intro U su ne
  by_cases has : x ∈ U
  · have unique (u) (hu : u ∈ U) (xu : G x u) : u = z := by
      obtain ⟨ub,h⟩ := mem_erase.mp (su hu)
      obtain ⟨ua,us⟩ := mem_erase.mp h
      have tu : u ∈ T := by
        rw [t]; exact mem_erase.mpr ⟨fun e => loop x (e ▸ xu),us⟩
      exact (only u tu xu).resolve_left fun e =>
        hit.elim (fun h => ua (e.trans h)) (fun h => ub (e.trans h))
    exact ⟨x,has,fun i hi j hj xi xj => (unique i hi xi).trans (unique j hj xj).symm⟩
  apply thin U _ ne
  intro i hi
  obtain ⟨ib,h⟩ := mem_erase.mp (su hi)
  obtain ⟨ia,si⟩ := mem_erase.mp h
  rw [t]
  exact mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,mem_erase.mpr ⟨fun e => has (e ▸ hi),si⟩⟩⟩

private theorem suffix (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (tf : TriangleFree G X) (p : Cone.Pattern X G r M)
    (S : Finset W) (sub : S ⊆ X) (size : 3 ≤ S.card) :
    twiceEdges G S + 8 ≤ 4*S.card ∧
    (4 ≤ S.card → 4*S.card ≤ twiceEdges G S + 8 → ∃ a b, Witness G M r S a b) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,low⟩ := exists_min_image S r (card_pos.mp (by omega))
    let T := S.erase x
    have st : T ⊆ S := erase_subset _ _
    have nt : T.card+1 = S.card := card_erase_add_one hx
    have lo (v) (hv : v ∈ T) := low v (st hv)
    have eq : twiceEdges G S = twiceEdges G T + 2*(T.filter (G x)).card := by
      rw [← edge_insert sym loop (show x ∉ T from not_mem_erase _ _)]
      rw [show insert x T = S from insert_erase hx]
    obtain ⟨bd,select⟩ := shares p (sub hx) (st.trans sub) lo
    have nonadj (i) (hi : i ∈ T) (j) (hj : j ∈ T) (xi : G x i) (xj : G x j) :=
      tf x (sub hx) i (sub (st hi)) j (sub (st hj)) xi xj
    by_cases pair : T.card = 2
    · refine ⟨?_,fun _ => by omega⟩
      by_cases two : 2 ≤ (T.filter (G x)).card
      · obtain ⟨_,y,ty,z,tz,xy,xz,my,mz,_⟩ := select two
        have ne : y ≠ z := fun e => mz (e ▸ my)
        have e : ({y,z} : Finset W) = T := eq_of_subset_of_card_le
          (insert_subset ty (singleton_subset_iff.mpr tz)) (by rw [card_pair ne,pair])
        have no := empty_pair sym loop (nonadj y ty z tz xy xz)
        rw [e] at no
        omega
      have := (Cone.saturation p sym loop T (st.trans sub) pair.ge).1
      omega
    obtain ⟨lim,next⟩ := ih T (erase_ssubset hx) (st.trans sub) (by omega)
    refine ⟨by omega,fun _ dense => ?_⟩
    obtain ⟨free,y,ty,z,tz,xy,xz,my,mz,only⟩ := select (by omega)
    have ne : y ≠ z := fun e => mz (e ▸ my)
    obtain ⟨a,b,ta,tb,ab,thin,dom,keep⟩ : ∃ a b, a ∈ T ∧ b ∈ T ∧ G a b ∧ ThinRest G T a b ∧
        (∀ v ∈ T, v ≠ a → v ≠ b → G v a ∨ G v b) ∧
        (∀ u ∈ T, M x u → u = a ∨ u = b) := by
      by_cases base : T.card = 3
      · obtain ⟨b,tb,yb,zb,all⟩ :=
          last_three sym loop ty tz ne (nonadj y ty z tz xy xz) base (by omega)
        have one (u) (tu : u ∈ T) (uy : u ≠ y) (ub : u ≠ b) : u = z :=
          ((all u tu).resolve_left uy).resolve_left ub
        refine ⟨y,b,ty,tb,yb,?_,fun v tv vy vb => .inr (by rw [one v tv vy vb];exact zb),?_⟩
        · intro U su un
          obtain ⟨u,hu⟩ := un
          have alone (i) (hi : i ∈ U) : i = z := by
            obtain ⟨ib,h⟩ := mem_erase.mp (su hi)
            obtain ⟨iy,ti⟩ := mem_erase.mp h
            exact one i ti iy ib
          exact ⟨u,hu,fun i hi j hj _ _ => (alone i hi).trans (alone j hj).symm⟩
        intro i ti mi
        rcases all i ti with e|e|e
        · exact .inl e
        · exact .inr e
        exact (mz (e ▸ mi)).elim
      obtain ⟨a,b,ta,tb,ab,thin,dom,keep⟩ := next (by omega) (by omega)
      exact ⟨a,b,ta,tb,ab,thin,dom,keep x lo⟩
    have hit := keep y ty my
    refine ⟨a,b,st ta,st tb,ab,extendWitness rfl thin hit only loop,?_,?_⟩
    · intro v hv va vb
      by_cases e : v = x
      · subst v
        rcases hit with h | h
        · exact Or.inl (h ▸ xy)
        exact Or.inr (h ▸ xy)
      exact dom v (mem_erase.mpr ⟨e,hv⟩) va vb
    intro w le u hu mu
    have ux : u ≠ x := fun e => free w (e ▸ mu)
    exact keep u (mem_erase.mpr ⟨ux,hu⟩) (p.nested w x u (le x hx) mu)

/-- Every earlier row pays a neighbour to the same adjacent pair.
Deleting the pair leaves a forest. -/
theorem clearing_dominates (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (tf : TriangleFree G S) (size : 4 ≤ S.card) (dense : 4*S.card ≤ twiceEdges G S + 8)
    (p : Cone.Pattern S G r M) :
    ∃ a ∈ S, ∃ b ∈ S, G a b ∧ ThinRest G S a b ∧
      ∀ v ∈ S, v ≠ a → v ≠ b → G v a ∨ G v b := by
  obtain ⟨a,b,ha,hb,e,t,d,_⟩ := (suffix sym loop tf p S Subset.rfl (by omega)).2 size dense
  exact ⟨a,ha,b,hb,e,t,d⟩

theorem clearing (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (tf : TriangleFree G S) (size : 4 ≤ S.card) (dense : 4*S.card ≤ twiceEdges G S + 8)
    (p : Cone.Pattern S G r M) :
    ∃ a ∈ S, ∃ b ∈ S, G a b ∧ ThinRest G S a b := by
  obtain ⟨a,ha,b,hb,e,t,_⟩ := clearing_dominates sym loop tf size dense p
  exact ⟨a,ha,b,hb,e,t⟩

end Rainbow.Defect
