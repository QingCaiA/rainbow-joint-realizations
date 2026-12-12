import Rainbow.Holes
import Rainbow.FanBudget
import Rainbow.Simultaneous

/-! One vector is chosen before the damage, the two dimensions and the target. -/
noncomputable section
namespace Rainbow.Routes
open Book Finset Filter
open scoped Classical

def ratio (q : ℕ) := factor (q+1)+2
def divisor (q : ℕ) : ℕ := (16*ratio q)^2

theorem divisor_pos (q : ℕ) : 0 < divisor q := by unfold divisor ratio; positivity

/-- The dimensions enter only through the finite inequalities below. -/
theorem simultaneous_budget (q r : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / divisor q⌋₊
    ∃ (b : ℕ) (w : Fin k → ℕ), 1 ≤ n ∧ 1 ≤ b ∧ r ≤ b ∧ k ≤ 8*ratio q*b ∧ n^3 ≤ b^4 ∧
      (∑ i, w i) = n.choose 2 ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∀ p t : ℕ, 4*p ≤ b →
        price (q+1) p t ≤ b → price (q+1) p t*n ≤ b^2 →
        Robust c univ q p t b (n^2/k+1) := by
  have h := scale_budget r (ratio q) (by unfold ratio; omega)
  filter_upwards [h,eventually_ge_atTop 1] with k hk kp
  obtain ⟨hn,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,big,rel,eq,large⟩ := hk
  subst A
  refine ⟨b,w,hn,bp,big,rel,room,ws,any_budget kp w ws,?_⟩
  intro c hc p t good few fit
  have H : Caps c univ B b _ :=
    ⟨hc.1,bp,ba,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  apply resilient H (by simpa [divisor] using cap) (by simpa [divisor] using size) (by simpa [divisor] using room)
    good few (by simpa [divisor] using fit)
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc.2 i
  rw [hm]
  unfold ratio at large
  linarith only [large,ba,Nat.zero_le (∑ i ∈ B, w i)]

theorem cube_fit {n b z : ℕ} (price_ok : z^3 ≤ b^2) (room : n^3 ≤ b^4) :
    z*n ≤ b^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  exact (Nat.mul_le_mul price_ok room).trans (by ring_nf; exact le_rfl)

theorem robust_budget (q p t : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / divisor q⌋₊
    ∃ (b : ℕ) (w : Fin k → ℕ), 1 ≤ n ∧ 1 ≤ b ∧ k ≤ 8*ratio q*b ∧
      (∑ i, w i) = n.choose 2 ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Robust c univ q p t b (n^2/k+1) := by
  let z := price (q+1) p t
  filter_upwards [simultaneous_budget q (4*p+z+z^3)] with k hk
  obtain ⟨b,w,hn,hb,r,rel,room,ws,ok,force⟩ := hk
  have h : z^3 ≤ b^2 := (show z^3 ≤ b by omega).trans (Nat.le_self_pow (by decide) _)
  exact ⟨b,w,hn,hb,rel,ws,ok,fun c hc => force c hc p t (by omega)
    (show z ≤ b by omega) (cube_fit h room)⟩

end Rainbow.Routes
