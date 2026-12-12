import Rainbow.Gauge

/-! Sizing the first block after p successive reductions of the width. -/

open Filter Real
namespace Rainbow.Tiers

theorem upperSizes (p : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, ∃ r : ℕ,
      64 ≤ r ∧ r*r ≤ k ∧
      128*((k / r^p + 1 : ℕ):ℝ) ≤ r*(r:ℝ)*log r ∧
      ((10*k*r:ℕ):ℝ) ≤ M*scale p k := by
  let B := 2048*(p+3)
  have bp : 0 < B := by unfold B; positivity
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨10*B,by positivity,?_⟩
  filter_upwards [regular p, logs.eventually (eventually_ge_atTop ((B:ℝ)^2))] with k h hl
  let g := gauge p k
  let r := ⌊(B:ℝ)*g⌋₊
  have big : 512 ≤ g := h.big
  have gp : 1 ≤ g := by linarith only [big]
  have eq : g^(p+2)*log k = k := h.eq
  have up : (r:ℝ) ≤ B*g := Nat.floor_le (by positivity)
  have low : 256*((p+3:ℕ):ℝ)*g ≤ r := by
    have strict : (B:ℝ)*g < r + (1:ℝ) := Nat.lt_floor_add_one _
    unfold B at strict
    push_cast at strict ⊢
    linarith only [strict,big,show 0 ≤ (p:ℝ)*g by positivity]
  have gr : g ≤ (r:ℝ) := by
    push_cast at low
    linarith only [low,big,show 0 ≤ (p:ℝ)*g by positivity]
  have hr : 64 ≤ r := by exact_mod_cast (show (64:ℝ) ≤ r by linarith only [big,gr])
  refine ⟨r,hr,?_,?_,?_⟩
  · have rr : (r:ℝ)^2 ≤ k := by
      calc
        _ ≤ ((B:ℝ)*g)^2 := pow_le_pow_left₀ (by positivity) up _
        _ = g^2*(B:ℝ)^2 := by ring
        _ ≤ g^(p+2)*log k := mul_le_mul (pow_le_pow_right₀ gp (by omega)) hl
          (sq_nonneg _) (by positivity)
        _ = k := eq
    rw [sq] at rr
    exact_mod_cast rr
  · let t := k / r^p
    have small : (t:ℝ) ≤ g^2*log k := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < g^p)
      calc
        _ ≤ (r:ℝ)^p*t := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) gr _) (by positivity)
        _ ≤ k := by exact_mod_cast (Nat.mul_div_le k (r^p))
        _ = g^p*(g^2*log k) := by rw [← mul_assoc,← pow_add,eq]
    have lg : log k ≤ ((p+3:ℕ):ℝ)*log r :=
      h.log_bound.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) gr)
        (by positivity))
    have lr := log_nonneg (gp.trans gr)
    have one := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) gp) h.lower
    change 128*((t+1:ℕ):ℝ) ≤ _
    push_cast
    calc
      _ ≤ 256*g^2*log k := by linarith only [small,one]
      _ ≤ 256*g^2*(((p+3:ℕ):ℝ)*log r) :=
        mul_le_mul_of_nonneg_left lg (by positivity)
      _ = (256*((p+3:ℕ):ℝ)*g)*g*log r := by ring
      _ ≤ (r:ℝ)*r*log r := mul_le_mul_of_nonneg_right
        (mul_le_mul low gr (by positivity) (by positivity)) lr
  · unfold scale
    push_cast
    linarith only [mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) k)]

end Rainbow.Tiers
