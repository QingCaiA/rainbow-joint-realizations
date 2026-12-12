import Rainbow.Axis
import Rainbow.Incidence
import Rainbow.LinearLower
import Rainbow.Frame

namespace Rainbow.Barrier
open Finset Filter
variable {W V C : Type*} {G : W → W → Prop} {X : Finset W}
  {c : V → V → C} {s : V → Bool} {p q : V → C} {r : V → ℕ}

private lemma hit (h : Axis c s p q r) (x y z : V)
    (same : s x = s y) (le : r x ≤ r y) (diff : c z x ≠ c z y) :
    c z x = p x ∨ c z y = p y ∨ (s x = true ∧ c z x = q x) := by
  by_cases zx : s z = s x
  · have zy := zx.trans same
    have lt : r x < r z := by
      by_contra! bad
      exact diff ((h.2.2 _ _ zx bad).trans (h.2.2 _ _ zy (bad.trans le)).symm)
    rw [h.1 z x,h.2.2 _ _ zx.symm lt.le]
    cases s x <;> simp
  rcases h.2.1 z x zx with a|a
  · rcases h.2.1 z y (by rwa [← same]) with b|b
    · exact (diff (a.trans b.symm)).elim
    exact .inr (.inl b)
  exact .inl a

/-- Count arbitrary outside vertices with two neighbours in T.
Different witnesses cannot spend the same colour. -/
theorem pull [DecidableEq W] [DecidableEq C] (h : Axis c s p q r)
    (cp : Tiers.Copy c X G) : ∃ e, Budget X G e := by
  obtain ⟨f,_,rain⟩ := cp
  refine ⟨s ∘ f,?_⟩
  intro i T Z tx ne side zt forks
  obtain ⟨m,hm,hi⟩ := exists_max_image T (r ∘ f) ne
  let P := T.image (p ∘ f)
  let Q := (T.erase m).image (q ∘ f)
  let F := if i then P ∪ Q else P
  have good (x y z : W) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y)
      (zx : G z x) (zy : G z y) (hz : z ∈ Z) :
      ∃ a ∈ T, G z a ∧ c (f z) (f a) ∈ F := by
    have loc := (mem_sdiff.mp (zt hz)).1
    have order (a b : W) (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b)
        (za : G z a) (zb : G z b) (am : a ≠ m) (le : r (f a) ≤ r (f b)) :
        ∃ u ∈ T, G z u ∧ c (f z) (f u) ∈ F := by
      have diff : c (f z) (f a) ≠ c (f z) (f b) := by
        intro eq
        rcases rain z loc a (tx ha) za z loc b (tx hb) zb eq with t|t
        · exact ab t.2
        exact ab (t.2.trans t.1)
      have sub : P ⊆ F := by unfold F; split <;> simp
      rcases hit h _ _ _ ((side a ha).trans (side b hb).symm) le diff with e|e|⟨t,e⟩
      · exact ⟨a,ha,za,e.symm ▸ sub (mem_image_of_mem (p ∘ f) ha)⟩
      · exact ⟨b,hb,zb,e.symm ▸ sub (mem_image_of_mem (p ∘ f) hb)⟩
      have it : i = true := (side a ha).symm.trans t
      refine ⟨a,ha,za,?_⟩
      rw [e]
      unfold F
      rw [if_pos it]
      exact mem_union_right _ (mem_image_of_mem (q ∘ f) (mem_erase.mpr ⟨am,ha⟩))
    by_cases xm : x = m
    · subst x
      exact order y m hy hx xy.symm zy zx xy.symm (hi y hy)
    by_cases ym : y = m
    · subst y
      exact order x m hx hy xy zx zy xm (hi x hx)
    exact (le_total (r (f x)) (r (f y))).elim (order x y hx hy xy zx zy xm)
      (order y x hy hx xy.symm zy zx ym)
  have each (z) (hz : z ∈ Z) : ∃ a ∈ T, G z a ∧ c (f z) (f a) ∈ F := by
    obtain ⟨x,hx,y,hy,xy,zx,zy⟩ := forks z hz
    exact good _ _ _ hx hy xy zx zy hz
  letI : Nonempty W := ⟨m⟩
  choose! a mem edge inside using each
  have lim : Z.card ≤ F.card := by
    apply card_le_card_of_injOn (fun z => c (f z) (f (a z))) (fun z hz => inside z hz)
    intro u hu v hv eq
    rcases rain u (mem_sdiff.mp (zt hu)).1 _ (tx (mem _ hu)) (edge _ hu)
      v (mem_sdiff.mp (zt hv)).1 _ (tx (mem _ hv)) (edge _ hv) eq with t|t
    · exact t.1
    exact ((mem_sdiff.mp (zt hu)).2 (t.1.symm ▸ mem _ hv)).elim
  have hp : P.card ≤ T.card := card_image_le
  have hq : Q.card ≤ (T.erase m).card := card_image_le
  have bs := card_union_le P Q
  have := card_erase_add_one hm
  unfold F at lim
  cases i <;> simp only [Bool.false_eq_true,if_true,if_false] at lim ⊢ <;> omega

variable [DecidableEq W]

def Compatible (X : Finset W) (G : W → W → Prop) : Prop :=
  Graph.OrderedSplit X G ∧ ∃ s, Budget X G s

theorem collapse (h : Compatible X G) : Tiers.Split 7 X G := by
  obtain ⟨ord,s,b⟩ := h
  obtain ⟨L,sub,l,r,two⟩ := ord.split
  have eq : X \ (X \ L) = L := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun a => Classical.byContradiction fun e => a.2 ⟨a.1,e⟩,
      fun a => ⟨sub a,fun z => z.2 a⟩⟩
  obtain ⟨f,lim,prop⟩ := seven (L:=L) (R:=X \ L) b sdiff_subset (by rw [eq]) two
  refine ⟨X \ L,sdiff_subset,r,by rwa [eq],f,lim,?_⟩
  rw [eq]
  intro z hz x hx y hy zx zy e
  exact Classical.byContradiction fun ne => prop x hx y hy ⟨ne,z,hz,zx,zy⟩ e

/-- The two realizations can be different, even for the same histogram. -/
theorem necessary {k : ℕ} (sym : ∀ x y, G x y → G y x) (hk : 1 ≤ k)
    (fails : ¬ Graph.Universal X G k (4*k)) : Compatible X G := by
  classical
  unfold Graph.Universal at fails
  push_neg at fails
  obtain ⟨n,hn,w,total,hitAll⟩ := fails
  obtain ⟨c,ex,ordered⟩ := Graph.simultaneous_ordered hk (by omega : 2*k ≤ n+1)
    (by omega : 2 ≤ n) w total
  obtain ⟨d,de,s,p,q,r,h⟩ := axis hk hn w total
  exact ⟨ordered W X G sym (hitAll c ex.1 ex.2),pull h (hitAll d de.1 de.2)⟩

theorem universal (sym : ∀ x y, G x y → G y x) (bad : ¬ Compatible X G)
    {k : ℕ} (hk : 1 ≤ k) : Graph.Universal X G k (4*k) :=
  Classical.byContradiction fun no => bad (necessary sym hk no)

def Linear (X : Finset W) (G : W → W → Prop) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {m | Graph.Universal X G k m} N ∧ k ≤ D*N ∧ N ≤ 4*k

theorem exact_linear (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (bad : ¬ Compatible X G) : Linear X G := by
  classical
  obtain ⟨D,pos,lo⟩ := Graph.linear_lower X G loop
  refine ⟨D,pos,?_⟩
  filter_upwards [eventually_ge_atTop 1,lo] with k hk low
  have upper := universal sym bad hk
  have ex : ∃ n, Graph.Universal X G k n := ⟨_,upper⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,low _ (Nat.find_spec ex),Nat.find_min' ex upper⟩

theorem cutoff {p : ℕ} (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (hp : 7 ≤ p) (no : ¬ Tiers.Split p X G) : Linear X G := by
  apply exact_linear sym loop
  intro h
  obtain ⟨R,s,l,r,f,b,c⟩ := collapse h
  exact no ⟨R,s,l,r,f,b.trans hp,c⟩
end Rainbow.Barrier
