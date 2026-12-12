import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Variable exponents, adapting the estimates of Rainbow.Scale. -/
open Filter Real
namespace Rainbow.Tiers

noncomputable def gauge (p k : ℕ) : ℝ := ((k:ℝ) / log k) ^ ((1:ℝ) / (p+2:ℕ))
noncomputable def scale (p k : ℕ) : ℝ := (k:ℝ) * gauge p k

structure Regular (p k : ℕ) : Prop where
  pos : 1 ≤ k
  big : 512 ≤ gauge p k
  lower : 1 ≤ log k
  upper : log k ≤ gauge p k
  eq : gauge p k ^ (p+2) * log k = k

lemma regular (p : ℕ) : ∀ᶠ k : ℕ in atTop, Regular p k := by
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rat : Tendsto (fun k : ℕ => (k:ℝ)/(log k)^(p+3)) atTop atTop := by
    refine ((tendsto_exp_div_pow_atTop (p+3)).comp logs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [eventually_ge_atTop 1,logs.eventually (eventually_ge_atTop 512),
    rat.eventually (eventually_ge_atTop 1)] with k hk hl hm
  have pl : 0 < log k := by linarith
  have eq : gauge p k ^ (p+2) * log k = k := by
    unfold gauge
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
      rpow_one,div_mul_cancel₀ _ pl.ne']
  have up : log k ≤ gauge p k := by
    apply le_of_pow_le_pow_left₀ (show p+2 ≠ 0 by omega) (by unfold gauge; positivity)
    apply le_of_mul_le_mul_right _ pl
    rw [eq,← pow_succ]
    simpa using (le_div_iff₀ (by positivity : 0 < (log k)^(p+3))).mp hm
  exact ⟨hk,hl.trans up,by linarith,up,eq⟩

lemma Regular.log_bound {p k : ℕ} (h : Regular p k) :
    log k ≤ ((p+3:ℕ):ℝ)*log (gauge p k) := by
  have hu := h.big
  have eq : (k:ℝ) ≤ gauge p k ^ (p+3) := by
    rw [pow_succ,← h.eq] -- avoid rewriting the argument of gauge
    exact mul_le_mul_of_nonneg_left h.upper (by positivity)
  have hp := h.pos
  have v := log_le_log (by positivity) eq
  rwa [log_pow] at v

end Rainbow.Tiers
