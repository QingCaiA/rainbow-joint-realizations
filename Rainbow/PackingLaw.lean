import Rainbow.Allocation

/-! The packing law counts paths, not their internal vertices. -/
namespace Rainbow.Routes
open Finset
open scoped Classical
variable {W E V C : Type*} {a b : E → W} {S U : Finset W}
    {G : W → W → Prop} {c : V → V → C} {k n : ℕ}

/-- The used edges can be written either way round. Different routes
must be edge-disjoint, but may pass through one another's poles. -/
def Packets (S : Finset W) (G : W → W → Prop) (a b : E → W) :=
  ∃ H : E → W → W → Prop,
    (∀ i x y, H i x y → x ∈ S ∧ y ∈ S ∧ G x y) ∧
    (∀ i j x y, H i x y → H j x y ∨ H j y x → i = j) ∧
    ∀ i, a i ≠ b i ∧ (H i (a i) (b i) ∨
      ∃ z, a i ≠ z ∧ b i ≠ z ∧ H i (a i) z ∧ H i (b i) z)

/-- Private slots and one common slot per minimum rank. -/
def Slots (a b : E → W) :=
  ∃ (r : W → ℕ) (s : E → W ⊕ ℕ), Function.Injective s ∧
    ∀ i, s i = .inl (a i) ∨ s i = .inl (b i) ∨ s i = .inr (min (r (a i)) (r (b i)))

theorem routing [Fintype V] (fence : Fence c univ) (copy : Graph.Copy c S G)
    (paths : Packets S G a b) : Slots a b := by
  obtain ⟨p,r,q,law⟩ := fence
  obtain ⟨f,_,rain⟩ := copy
  obtain ⟨H,edges,dis,path⟩ := paths
  let l : W → ℕ := r ∘ f
  let tag : W ⊕ ℕ → C := Sum.elim (p ∘ f) q
  have same (i j : E) (x y z w : W) (h : H i x y) (h' : H j z w)
      (e : c (f x) (f y) = c (f z) (f w)) :
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
    obtain ⟨hx,hy,hxy⟩ := edges i x y h
    obtain ⟨hz,hw,hzw⟩ := edges j z w h'
    exact rain x hx y hy hxy z hz w hw hzw e
  have one (i : E) : ∃ s : W ⊕ ℕ,
      (s = .inl (a i) ∨ s = .inl (b i) ∨ s = .inr (min (l (a i)) (l (b i)))) ∧
      ∃ x y, H i x y ∧ c (f x) (f y) = tag s := by
    let P : Finset C := {p (f (a i)),p (f (b i)),q (min (l (a i)) (l (b i)))}
    have pick (x y : W) (h : H i x y) (u : c (f x) (f y) ∈ P) :
        ∃ s : W ⊕ ℕ, (s = .inl (a i) ∨ s = .inl (b i) ∨
          s = .inr (min (l (a i)) (l (b i)))) ∧
        ∃ x y, H i x y ∧ c (f x) (f y) = tag s := by
      simp only [P,mem_insert,mem_singleton] at u
      rcases u with e|e|e
      · exact ⟨_,.inl rfl,x,y,h,e⟩
      · exact ⟨_,.inr (.inl rfl),x,y,h,e⟩
      exact ⟨_,.inr (.inr rfl),x,y,h,e⟩
    obtain ⟨edge,via⟩ := law (f (a i)) (mem_univ _) (f (b i)) (mem_univ _)
    obtain ⟨ne,h|⟨z,az,_,u,v⟩⟩ := path i
    · exact pick _ _ h edge
    have diff : c (f (a i)) (f z) ≠ c (f (b i)) (f z) := by
      intro eq
      rcases same _ _ _ _ _ _ u v eq with g|g
      · exact ne g.1
      exact az g.1
    rcases via _ (mem_univ _) diff with h|h
    · exact pick _ _ u h
    exact pick _ _ v h
  choose s hs using one
  refine ⟨l,s,?_,fun i => (hs i).1⟩
  intro i j eq
  obtain ⟨x,y,u,e⟩ := (hs i).2
  obtain ⟨z,w,v,g⟩ := (hs j).2
  rw [eq] at e
  rcases same _ _ _ _ _ _ u v (e.trans g.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact dis i j x y u (.inl v)
  exact dis i j x y u (.inr v)

theorem capacity (slots : Slots a b) (ne : ∀ i, a i ≠ b i)
    (pos : U.Nonempty) (I : Finset E) (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) :
    I.card < 2*U.card := by
  obtain ⟨r,s,inj,ok⟩ := slots
  obtain ⟨x,hx,top⟩ := exists_max_image U r pos
  let L := U.image (Sum.inl : W → W ⊕ ℕ)
  let D := (U.erase x).image (fun y => (Sum.inr (r y) : W ⊕ ℕ))
  have sub : I.image s ⊆ L ∪ D := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨u,v⟩ := inside i hi
    rcases ok i with h|h|h
    · rw [h]; exact mem_union_left _ (mem_image_of_mem _ u)
    · rw [h]; exact mem_union_left _ (mem_image_of_mem _ v)
    rw [h]
    apply mem_union_right
    by_cases z : a i = x
    · exact mem_image.mpr ⟨b i,mem_erase.mpr ⟨fun g => ne i (z.trans g.symm),v⟩,
        by rw [z,min_eq_right (top _ v)]⟩
    by_cases z' : b i = x
    · exact mem_image.mpr ⟨a i,mem_erase.mpr ⟨z,u⟩,by rw [z',min_eq_left (top _ u)]⟩
    rcases le_total (r (a i)) (r (b i)) with h|h
    · exact mem_image.mpr ⟨a i,mem_erase.mpr ⟨z,u⟩,by rw [min_eq_left h]⟩
    exact mem_image.mpr ⟨b i,mem_erase.mpr ⟨z',v⟩,by rw [min_eq_right h]⟩
  have bd := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_of_injective _ inj] at bd
  have := card_erase_add_one hx
  omega

theorem obstruction (paths : Packets S G a b) (fail : ¬ Slots a b) (hk : 1 ≤ k) :
    Graph.Universal S G k ⌈12288*cubeScale k⌉₊ := by
  intro n hn w hw
  obtain ⟨c,⟨sc,m⟩,f⟩ := universal_fence (n := n) hk
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) hw
  exact ⟨c,sc,m,fun h => fail (routing f h paths)⟩

theorem overload (paths : Packets S G a b) (pos : U.Nonempty)
    (I : Finset E) (inside : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U)
    (busy : 2*U.card ≤ I.card) (hk : 1 ≤ k) :
    Graph.Universal S G k ⌈12288*cubeScale k⌉₊ := by
  obtain ⟨H,edges,dis,one⟩ := paths
  exact obstruction ⟨H,edges,dis,one⟩
    (fun p => not_lt_of_ge busy (capacity p (fun i => (one i).1) pos I inside)) hk
end Rainbow.Routes
