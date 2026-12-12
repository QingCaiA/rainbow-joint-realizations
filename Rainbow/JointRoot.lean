import Rainbow.Sync
import Rainbow.Five

/-! The same abstract target passes two different tests. There is no
identification of host vertices, colours, orders or partitions. -/
namespace Rainbow.Joint
open Finset Filter
variable {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}
  {s : W → Bool} {r : W → ℕ} {k : ℕ}

/-- If z witnesses a conflict between x and a later vertex of its side,
z must be later than x. Charge the witness to a slot at x. -/
theorem local_of_slot (sym : ∀ x y, G x y → G y x) (h : Slot X G s r) : Local X G := by
  refine ⟨s,r,?_⟩
  intro x hx Z sub good
  have later (z) (hz : z ∈ Z) : r x ≤ r z := by
    obtain ⟨zx,y,hy,ne,e,le,zy⟩ := good z hz
    by_contra! lt
    exact ne (h z (sub hz) y hy x hx zy zx (lt.le.trans le) lt.le (by rw [e]))
  let T : Finset Bool := if s x then univ else {false}
  have size : T.card = if s x then 2 else 1 := by cases e : s x <;> simp [T,e]
  rw [← size]
  refine card_le_card_of_injOn (fun z => s x && s z) ?_ ?_
  · intro z _
    cases e : s x <;> simp [T,e]
  intro z hz w hw e
  exact h x hx z (sub hz) w (sub hw) (sym _ _ (good z hz).1) (sym _ _ (good w hw).1)
    (later z hz) (later w hw) e

/-- A linear order bound with an explicit universal upper constant. -/
def Linear8 (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {m | Graph.Universal X G k m} N ∧ k ≤ D*N ∧ N ≤ 8*k

def JointTest (X : Finset W) (G : W → W → Prop) : Prop :=
  Graph.OrderedSplit X G ∧ ∃ s r, Slot X G s r

/-- The two constructions are applied to one bad histogram. -/
theorem joint (sym : ∀ x y, G x y → G y x) (hk : 1 ≤ k)
    (bad : ¬ Graph.Universal X G k (8*k)) : JointTest X G := by
  unfold Graph.Universal at bad
  push_neg at bad
  obtain ⟨n,hn,w,total,must⟩ := bad
  obtain ⟨c,cost,all⟩ := Graph.simultaneous_ordered hk (by omega : 2*k ≤ n+1)
    (by omega : 2 ≤ n) w total
  obtain ⟨d,ex,s,r,p,q,rule⟩ := synchronize hk hn w total
  exact ⟨all W X G sym (must c cost.1 cost.2),pull_slot rule (must d ex.1 ex.2)⟩

theorem five_necessary (sym : ∀ x y, G x y → G y x)
    (h : JointTest X G) : Tiers.Split 5 X G := by
  obtain ⟨ord,_,_,slots⟩ := h
  exact five ord (local_of_slot sym slots)

theorem upper (sym : ∀ x y, G x y → G y x)
    (bad : ¬ JointTest X G) (hk : 1 ≤ k) : Graph.Universal X G k (8*k) :=
  Classical.byContradiction fun no => bad (joint sym hk no)

theorem linear (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (bad : ¬ JointTest X G) : Linear8 X G := by
  classical
  obtain ⟨D,pos,lo⟩ := Graph.linear_lower X G loop
  refine ⟨D,pos,?_⟩
  filter_upwards [eventually_ge_atTop 1,lo] with k hk low
  have up := upper sym bad hk
  have ex : ∃ n, Graph.Universal X G k n := ⟨_,up⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,low _ (Nat.find_spec ex),Nat.find_min' ex up⟩

theorem linear_of_nonlocal (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (bad : ¬ Local X G) : Linear8 X G := by
  apply linear sym loop
  rintro ⟨_,_,_,h⟩
  exact bad (local_of_slot sym h)

theorem cutoff {p : ℕ} (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (hp : 5 ≤ p) (no : ¬ Tiers.Split p X G) : Linear8 X G := by
  apply linear sym loop
  intro h
  obtain ⟨R,sub,l,r,f,b,e⟩ := five_necessary sym h
  exact no ⟨R,sub,l,r,f,b.trans hp,e⟩
end Rainbow.Joint
