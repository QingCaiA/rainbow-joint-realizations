import Rainbow.Model

/-! A synchronized copy alone imposes no finite column bound. -/
namespace Rainbow.Joint.Petals
open Finset

abbrev Root := Fin 3
abbrev Foot (t : ℕ) := Root × Fin t × Bool
abbrev V (t : ℕ) := Root ⊕ Foot t
variable {t p : ℕ}

noncomputable def H (u v : V t) :=
  Sum.elim (fun x => Sum.elim (fun y => x ≠ y) (fun f : Foot t => x = f.1) v)
    (fun f : Foot t => Sum.elim (fun x => x = f.1)
      (fun g : Foot t => f.1 = g.1 ∧ f.2.1 = g.2.1 ∧ f.2.2 ≠ g.2.2) v) u

theorem simple : (∀ x y : V t, H x y → H y x) ∧ (∀ x : V t, ¬ H x x) := by
  constructor
  · rintro (x|u) (y|v) <;> simp [H]
    · exact Ne.symm
    intro a b c
    exact ⟨a.symm,b.symm,Ne.symm c⟩
  rintro (x|f) <;> simp [H]

noncomputable def side (x : Root) : Bool := decide (x.val ≠ 2)
noncomputable def colour : V t → Bool :=
  Sum.elim side (fun f => if f.2.2 then true else !(side f.1))
noncomputable def rank : V t → ℕ := Sum.elim (fun x => x.val+2) (fun f => if f.2.2 then 0 else 1)

theorem slots : Slot (univ : Finset (V t)) H colour rank := by
  rintro (x|⟨x,i,a⟩) _ (y|⟨y,j,b⟩) _ (z|⟨z,k,c⟩) _ hy hz ly lz eq <;>
    simp only [H,colour,rank,Sum.elim_inl,Sum.elim_inr] at *
  · have small : ∀ i j k : Root, i ≠ j → i ≠ k → i.val+2 ≤ j.val+2 →
        i.val+2 ≤ k.val+2 → (side i && side j) = (side i && side k) → j = k := by decide
    exact congrArg Sum.inl (small x y z hy hz ly lz eq)
  · split at lz <;> omega
  · split at ly <;> omega
  · split at ly <;> omega
  · exact congrArg Sum.inl (hy.trans hz.symm)
  · obtain ⟨rfl,rfl,ne⟩ := hz
    subst y
    cases a <;> cases c <;> simp_all
  · obtain ⟨rfl,rfl,ne⟩ := hy
    subst z
    cases a <;> cases b <;> simp_all
  · obtain ⟨rfl,rfl,ne⟩ := hy
    obtain ⟨rfl,rfl,nv⟩ := hz
    cases a <;> cases b <;> cases c <;> simp_all

private lemma triangle {R : Finset (V t)} {x y z : V t}
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xy : H x y) (yz : H y z) (zx : H z x) : Tiers.HasCycle H R := by
  have a : x ≠ y := by rintro rfl; exact simple.2 _ xy
  have b : y ≠ z := by rintro rfl; exact simple.2 _ yz
  have c : z ≠ x := by rintro rfl; exact simple.2 _ zx
  let f := fun i : ℕ => if i = 1 then y else if i = 2 then z else x
  refine ⟨3,f,le_rfl,rfl,?_,?_⟩
  · intro i hi k hk eq
    have := mem_range.mp hi
    have := mem_range.mp hk
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;>
      simp [f,a,b,c,a.symm,b.symm,c.symm] at eq ⊢
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact ⟨hx,xy⟩
  · exact ⟨hy,yz⟩
  exact ⟨hz,zx⟩

private lemma hits {L : Finset (V t)} (no : ¬ Tiers.HasCycle H L)
    {x : Root} (hx : Sum.inl x ∈ L) :
    ∃ f : Fin t → V t, Function.Injective f ∧ ∀ j, f j ∈ univ \ L ∧ H (.inl x) (f j) := by
  have ex (j : Fin t) : ∃ a : Bool, Sum.inr (x,j,a) ∉ L := by
    by_contra! bad
    exact no (triangle hx (bad false) (bad true) rfl ⟨rfl,rfl,Bool.false_ne_true⟩ rfl)
  choose a ha using ex
  refine ⟨fun j => .inr (x,j,a j),?_,fun j => ⟨mem_sdiff.mpr ⟨mem_univ _,ha j⟩,rfl⟩⟩
  intro i j h
  exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1

theorem no_split (big : 3 ≤ t) : ¬ Graph.Split (univ : Finset (V t)) H := by
  rintro ⟨L,_,l,r,lim⟩
  have all (x : Root) : Sum.inl x ∈ univ \ L := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun hx => ?_⟩
    obtain ⟨f,inj,ok⟩ := hits l hx
    let i : Fin t := ⟨0,by omega⟩
    let j : Fin t := ⟨1,by omega⟩
    let k : Fin t := ⟨2,by omega⟩
    rcases lim _ hx _ (ok i).1 _ (ok j).1 _ (ok k).1 (ok i).2 (ok j).2 (ok k).2
      with h|h|h <;> have := inj h <;> simp only [i,j,k,Fin.mk.injEq] at this <;> omega
  exact r (triangle (all 0) (all 1) (all 2) (by change (0 : Root) ≠ 1; decide) (by change (1 : Root) ≠ 2; decide)
    (by change (2 : Root) ≠ 0; decide))

theorem no_labels (big : p < t) : ¬ Tiers.Split p (univ : Finset (V t)) H := by
  rintro ⟨R,_,r,l,g,lim,proper⟩
  have all (x : Root) : Sum.inl x ∈ R := by
    by_contra out
    have hx := mem_sdiff.mpr ⟨mem_univ _,out⟩
    obtain ⟨f,inj,ok⟩ := hits l hx
    have mem (i) : f i ∈ R := by simpa using (ok i).1
    have bd : (univ : Finset (Fin t)).card ≤ (R.image g).card := by
      apply card_le_card_of_injOn (fun i => g (f i)) (fun i _ => mem_image_of_mem _ (mem i))
      intro i _ j _ eq
      exact inj (proper _ hx _ (mem i) _ (mem j) (ok i).2 (ok j).2 eq)
    simp at bd
    omega
  exact r (triangle (all 0) (all 1) (all 2) (by change (0 : Root) ≠ 1; decide) (by change (1 : Root) ≠ 2; decide)
    (by change (2 : Root) ≠ 0; decide))

theorem separated (big : 3 ≤ t) (more : p < t) :
    (∃ k : ℕ, 1 ≤ k ∧ ∀ n ≥ Fintype.card (V t), InModel univ (@H t) k n) ∧
    ¬ Tiers.Split p univ (@H t) ∧ ¬ Graph.OrderedSplit univ (@H t) ∧
    Linear8 univ (@H t) :=
  ⟨realize_slot simple.1 slots,no_labels more,fun h => no_split big h.split,
    linear simple.1 simple.2 (fun h => no_split big h.1.split)⟩

end Rainbow.Joint.Petals
