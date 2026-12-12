import Rainbow.Absorb
import Rainbow.Rows

open Finset
namespace Rainbow.Tiers
open Cuts
variable {k N r p U j : ℕ}

/-- Append a layer using the combined earlier volume. -/
theorem append {s t : ℕ} (ok : Absorbs (Rows (k:=k) N p U) s (N*U))
    (ht : 0 < t) (room : k*t ≤ s + N*U) :
    Absorbs (Rows (k:=k) N (p+1) (U+t)) s (N*(U+t)) := by
  intro C P h hp w hw
  rw [mul_add,← add_assoc] at hw
  obtain ⟨_,g,⟨a,b,pa,pb,eq⟩,pg,he⟩ :=
    with_ready (ok h hp) ht (room.trans (Nat.add_le_add_right h _)) w hw
  exact ⟨a,_,pa,Rows.step pb pg,fun i => by rw [he,eq,add_assoc]⟩

private lemma rise (hr : 64 ≤ r) (k j : ℕ) :
    k * (k / r^j + 1) ≤ top k r * (k / r^(j+1) + 1) := by
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  have h : k/r^j < k/r^j/r*r+r := Nat.lt_div_mul_add (show 0 < r by omega)
  unfold top
  linarith only [Nat.mul_le_mul_left k (show k/r^j+1 ≤ k/r^j/r*r+r by omega),
    Nat.zero_le (k*r*(k/r^j/r)),Nat.zero_le (k*r)]

/-- Widths in increasing order. The last inequality telescopes the total. -/
theorem stack (hr : 64 ≤ r) (k p j : ℕ) :
    ∃ U, Absorbs (Rows (k:=k) (top k r) p U)
        (k*(k / r^(j+p)+1)) (top k r*U) ∧
      k*(k / r^j+1) ≤ k*(k / r^(j+p)+1) + top k r*U ∧
      U + 2*(k / r^(j+p)) ≤ 2*(k / r^j) + p := by
  induction p generalizing j with
  | zero =>
    refine ⟨0,?_,by simp,by simp⟩
    intro C P _ hp e he
    exact ⟨e,0,hp _ (by simpa using he),Rows.nil,by simp⟩
  | succ p ih =>
    obtain ⟨U,a,b,d⟩ := ih (j+1)
    rw [show j+1+p = j+(p+1) by omega] at a b d
    let t := k / r^(j+1) + 1
    refine ⟨U+t, append a (Nat.succ_pos _) b,?_,?_⟩
    · rw [mul_add (top k r)]
      exact (rise hr k j).trans (by unfold t;omega)
    · have dbl : 2 * (k / r^(j+1)) ≤ k / r^j := by
        rw [pow_succ,← Nat.div_div_eq_div_mul]
        exact (Nat.mul_le_mul_right _ (show 2 ≤ r by omega)).trans (Nat.mul_div_le _ _)
      unfold t
      omega

theorem universal_plan {u D : ℕ} {Q : Pool k} (hr : 64 ≤ r) (hk : r*r ≤ k)
    (hl : 128*(u:ℝ) ≤ r*(r:ℝ)*Real.log r)
    (hu : Absorbs Q (k*u) D) (hw : k*k ≤ k*u+D) (hn : D ≤ (k*r)*(k*r)) :
    ready (add (top k r) Q) (edges (top k r) + D) := by
  intro e he
  have h := reserve_aux hr hk hl hu hw hn k 0 (by omega)
  rw [show 7*k+k = 8*k by omega,zero_mul,add_zero] at h
  obtain ⟨f,g,pf,⟨a,b,pa,pb,eq⟩,ew⟩ := h e he
  change a = 0 at pa
  subst a
  exact ⟨f,b,pf,pb,fun i => by simpa [eq] using ew i⟩

end Rainbow.Tiers
