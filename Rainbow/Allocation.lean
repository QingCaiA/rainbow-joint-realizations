import Rainbow.Fence
import Rainbow.Realize
import Rainbow.Simultaneous
import Rainbow.FanBudget
open Finset
namespace Rainbow.Routes
open Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

/-- Pair a physical pair of columns with each row of the classical
two-label allocation. The remaining entries are paid by p. -/
theorem exact_host [LinearOrder (Points t K)] [LinearOrder (Columns t h)]
    (hk : 1 ≤ k) (big : 64*k ≤ K) (hh : h ≤ K) (ht : 1 ≤ t)
    (htk : t*h = K) (ht2 : h = t*t)
    {w : Money k} (hw : (∑ i, w i) = edges (t*K+2*K)) :
    ∃ c : (Points t K ⊕ Columns t h) → (Points t K ⊕ Columns t h) → Fin k,
      (∀ x y, c x y = c y x) ∧ (∀ j, mass c univ {j} = 2*w j) ∧ Fence c univ := by
  let v := fun y : Columns t h => y.1
  have ax : Fintype.card (Points t K) = t*K := by simp [Points]
  have by' : Fintype.card (Columns t h) = 2*K := by
    simp [Columns,← mul_assoc,htk,mul_comm K 2]
  have fib (i : Fin t) : (univ.filter fun y => v y = i).card = 2*h := by
    rw [card_filter]
    simp only [Columns,Fintype.sum_prod_type,Fintype.sum_bool,v]
    rw [sum_comm]
    simp [sum_add_distrib,mul_comm]
  obtain ⟨p,q,u,su,eq⟩ := collect hk big hh ht htk ht2 ax v by' (by
    intro i
    convert fib i using 1
    congr 2) hw
  obtain ⟨d,g,shape,hg⟩ := paired hk big htk p u su
  refine ⟨paint p v q g,paint_sym _ _ _ _,?_,fenced_paint shape q ⟨0,hk⟩⟩
  intro j
  have pm := paint_mass p v q g j
  have pm' : mass (paint p v q g) univ {j} =
      2*bill univ (price (fun x : Points t K => x)) p j + 2*bill univ (price v) q j +
      2*(∑ x, ∑ y, if g x y = j then 1 else 0) := by
    convert pm using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  rw [pm',eq]
  have fix : bill univ (rowDue K h) p j + (∑ x, if p x = j then h else 0) =
      bill univ (price (fun x : Points t K => x)) p j +
        ∑ x, if p x = j then 2*K else 0 := by
    unfold bill
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j
    · simp only [e,if_true,rowDue]; omega
    · simp [e]
  linarith only [fix,hg j]

def Ready {V : Type*} [DecidableEq V] (S : Finset V) (w : Money k) :=
  ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
    (∀ j, mass c S {j} = 2*w j) ∧ Fence c S

variable {V : Type*} [DecidableEq V] {S : Finset V} {w : Money k}

theorem rename [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (card : S.card = Fintype.card X) (ok : Ready (V := X) univ w) : Ready S w := by
  let e : ↥S ≃ X := Fintype.equivOfCardEq (by simpa)
  obtain ⟨c,sc,h,sh⟩ := ok
  let f (x y : V) := if hx : x ∈ S then
    if hy : y ∈ S then c (e ⟨x,hx⟩) (e ⟨y,hy⟩) else ⟨0,hk⟩ else ⟨0,hk⟩
  have read (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      f x y = c (e ⟨x,hx⟩) (e ⟨y,hy⟩) := by simp [f,hx,hy]
  refine ⟨f,?_,?_,?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [f,hx,hy,sc]
  · intro j
    rw [← h j,mass_eq]
    have eq : mass f S {j} = ∑ x ∈ S, ∑ y ∈ S, hits j f x y := by
      simp only [mass,pairs,card_filter,sum_product,mem_singleton,hits]
    rw [eq,← Finset.sum_attach,← Fintype.sum_equiv e
      (fun x => ∑ y, hits j c (e x) y) (fun x => ∑ y, hits j c x y) (fun _ => rfl)]
    apply sum_congr rfl
    intro x _
    rw [← Finset.sum_attach]
    apply Fintype.sum_equiv e
    intro y
    simp only [hits,read _ x.property _ y.property,ne_eq,e.injective.eq_iff,
      Subtype.val_inj]
  · obtain ⟨p,r,q,hp⟩ := sh
    refine ⟨fun x => if h : x ∈ S then p (e ⟨x,h⟩) else ⟨0,hk⟩,
      fun x => if h : x ∈ S then r (e ⟨x,h⟩) else 0,q,?_⟩
    intro x hx y hy
    simp only [dif_pos hx,dif_pos hy,read x hx y hy]
    obtain ⟨pair,via⟩ := hp (e ⟨x,hx⟩) (mem_univ _) (e ⟨y,hy⟩) (mem_univ _)
    refine ⟨pair,fun z hz => ?_⟩
    rw [read x hx z hz,read y hy z hz]
    exact via _ (mem_univ _)

theorem base_host (hk : 1 ≤ k) (ht : 1 ≤ t) (big : 64*k ≤ t^3)
    (size : S.card = t*t^3 + 2*t^3) (sum : (∑ i, w i) = edges S.card) : Ready S w := by
  letI : LinearOrder (Points t (t^3)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (Columns t (t*t)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [size] at sum
  apply rename (X := Points t (t^3) ⊕ Columns t (t*t)) hk
  · rw [size]
    simp only [Points,Columns,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · exact exact_host hk big (by rw [← sq]; exact pow_le_pow_right₀ ht (by decide : 2 ≤ 3))
      ht (by ring : t*(t*t) = t^3) rfl sum
open Realization Filter
variable {V : Type*} [DecidableEq V] {S : Finset V} {w : Money k}

/-- One monochromatic star extends the ordered lists. -/
lemma grow {x : V} (hx : x ∈ S) (sn : (S.erase x).card = n)
    {i : Fin k} (hi : n ≤ w i) (old : Ready (S.erase x) (spend w i n)) : Ready S w := by
  obtain ⟨c,sc,counts,sh⟩ := old
  let T := S.erase x
  let d := fun _ _ : V => i
  let g := glue T c d i
  have xy (z : V) : g x z = i := by simp [g,T,glue,d]
  have yx (z : V) : g z x = i := by simp [g,T,glue,d]
  have inside {y z : V} (hy : y ∈ T) (hz : z ∈ T) : g y z = c y z := by simp [g,glue,hy,hz]
  refine ⟨g,glue_sym sc (fun _ _ => rfl) T i,?_,?_⟩
  · intro j
    have a := glue_mass (A := T) (B := {x}) (by simp [T]) c d i j
    have he : T ∪ {x} = S := by
      have h : T ∪ {x} = insert x T := by ext y; simp [or_comm]
      rw [h]; exact insert_erase hx
    have he' : mass d {x} {j} = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨u,v⟩ h
      obtain ⟨a',b',ne,_⟩ := mem_pairs.mp h
      exact ne ((mem_singleton.mp a').trans (mem_singleton.mp b').symm)
    change mass (glue T c d i) S {j} = _
    rw [he,he',card_singleton,mul_one,show T.card = n from sn,counts] at a
    have := refund hi j
    omega
  obtain ⟨p,r,q,hp⟩ := sh
  refine ⟨fun y => if y = x then i else p y,r,q,?_⟩
  intro u hu v hv
  by_cases ux : u = x
  · subst u
    simp [xy]
  by_cases vx : v = x
  · subst v
    simp [xy,yx]
  have ut : u ∈ T := mem_erase.mpr ⟨ux,hu⟩
  have vt : v ∈ T := mem_erase.mpr ⟨vx,hv⟩
  obtain ⟨pair,via⟩ := hp u ut v vt
  simp only [if_neg ux,if_neg vx,inside ut vt]
  refine ⟨pair,fun z hz => ?_⟩
  by_cases zx : z = x
  · subst z; simp [yx]
  have zt : z ∈ T := mem_erase.mpr ⟨zx,hz⟩
  rw [inside ut zt,inside vt zt]
  exact via z zt

theorem every_order (hk : 1 ≤ k) (ht : 1 ≤ t) (big : 64*k ≤ t^3)
    (size : t*t^3+2*t^3 ≤ n) (sn : S.card = n) (ws : (∑ i, w i) = edges n) :
    Ready S w := by
  induction n, size using Nat.le_induction generalizing S w with
  | base => exact base_host hk ht big sn (by rw [sn,ws])
  | succ n hn ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have m : 2*k < n := by omega
    rw [stepEdges] at ws
    have z : k*n < ∑ i, w i := by nlinarith [twice n]
    obtain ⟨i,hi⟩ := afford z
    have e : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have l' : n ≤ w i := by omega
    exact grow hx e l' (ih e (by have := spent l'; omega))

lemma parameters (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ 64*k ≤ t^3 ∧ ((t*t^3 + 2*t^3:ℕ):ℝ) ≤ 12288*cubeScale k := by
  have ex : ∃ t : ℕ, 64*k ≤ t^3 :=
    ⟨64*k,by simpa using pow_le_pow_right₀ (by omega : 1 ≤ 64*k) (by decide : 1 ≤ 3)⟩
  let t := Nat.find ex
  have lo : 64*k ≤ t^3 := Nat.find_spec ex
  have ht : 2 ≤ t := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 3
    rw [one_pow] at this
    omega
  have hprev : (t-1)^3 < 64*k := lt_of_not_ge (Nat.find_min ex (by change t-1 < t; omega))
  have up : t^3 ≤ 512*k := by
    have := Nat.pow_le_pow_left (show t ≤ 2*(t-1) by omega) 3
    rw [mul_pow] at this
    omega
  refine ⟨t,by omega,lo,?_⟩
  have cc : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,cubeScale_pow]
  have sum : t*t^3+2*t^3 ≤ 3*t^4 := by
    linarith only [Nat.mul_le_mul_right (t^3) ht,Nat.zero_le (t^4)]
  exact_mod_cast show (t*t^3+2*t^3)^3 ≤ 12288^3*k^4 from calc
    _ ≤ (3*t^4)^3 := Nat.pow_le_pow_left sum _
    _ = 3^3*(t^3)^4 := by ring
    _ ≤ 3^3*(512*k)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = _ := by ring

/-- The colouring is chosen before the endpoints and paths. -/
theorem universal_fence {w : Fin k → ℕ} (hk : 1 ≤ k) (hn : 12288*cubeScale k ≤ n)
    (hw : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Fence c univ := by
  obtain ⟨t,ht,big,up⟩ := parameters k hk
  obtain ⟨c,sc,m,g⟩ := every_order hk ht big (Nat.cast_le.mp (up.trans hn))
    (show (univ : Finset (Fin n)).card = n by simp) hw
  exact ⟨c,⟨sc,m⟩,g⟩

end Rainbow.Routes
