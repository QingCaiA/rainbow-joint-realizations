import Rainbow.Stack
import Rainbow.UpperSizes
import Rainbow.Paint
import Rainbow.Transfer

open Finset Filter
namespace Rainbow.Tiers
open Cuts
variable {k N r p U : ℕ}

lemma Rows.extend {d : Money k} (h : Rows N p U d) (i : Fin k) :
    Rows (N+1) p U (fun j => d j + if j = i then U else 0) := by
  induction h with
  | nil => simpa using (Rows.nil (k:=k) (N:=N+1))
  | @step p U t e g _ pay ih =>
    obtain ⟨f,s,v⟩ := pay
    have a : packets (N+1) t (fun j => g j + if j=i then t else 0) := by
      refine ⟨fun j => f j + if j=i then 1 else 0,?_,?_⟩
      · simp [sum_add_distrib,Finset.sum_ite_eq',s]
      intro j
      simp only [add_mul,v]
      split <;> simp
    convert Rows.step ih a using 1
    funext j
    dsimp only
    split <;> omega

theorem extend {x : ℕ} (hn : 2*k < N) (nx : N ≤ x)
    (hp : ready (add N (Rows (k:=k) N p U)) (edges N + N*U)) :
    ready (add x (Rows (k:=k) x p U)) (edges x + x*U) := by
  induction x, nx using Nat.le_induction with
  | base => exact hp
  | succ x hx ih =>
    intro e he
    rw [stepEdges,Nat.succ_mul] at he
    have room : k*(x+U) < ∑ i, e i := by
      linarith only [he,twice x,Nat.mul_le_mul_left x (show 2*k+1 ≤ x by omega),
        Nat.mul_le_mul_right U (show k ≤ x by omega),show 0 < x by omega,Nat.zero_le U]
    obtain ⟨i,hi⟩ := afford room
    have fit : x+U ≤ e i := by omega
    obtain ⟨f,g,hf,hg,eq⟩ := ih (spend e i (x+U)) (by have := spent fit; omega)
    refine ⟨_,_,Plan.join i hf (.single (show 1 ≤ 1 by decide)),hg.extend i,?_⟩
    intro j
    have re := refund fit j
    rw [eq] at re
    by_cases a : j = i <;> simp only [a,if_true,if_false,Pi.zero_apply,add_zero,mul_one] at re ⊢ <;> omega

theorem finite_upper (hr : 64 ≤ r) (hk : r*r ≤ k) (hp : p ≤ k)
    (hl : 128*((k/r^p+1:ℕ):ℝ) ≤ r*(r:ℝ)*Real.log r) :
    Universal p k (10*k*r) := by
  obtain ⟨U,a,b,d⟩ := stack hr k p 0
  simp only [zero_add,pow_zero,Nat.div_one] at a b d
  have ku : U ≤ 3*k := by omega
  have kp : 1 ≤ k := by nlinarith
  have bound : top k r * U ≤ (k*r)*(k*r) := by
    unfold top
    linarith only [Nat.mul_le_mul_left (8*k*r) ku,Nat.mul_le_mul_left (k*k*r) hr,
      Nat.zero_le (k*k*r)]
  have enough := universal_plan hr hk hl a
    ((Nat.mul_le_mul_left k (Nat.le_succ k)).trans b) bound
  have big : 2*k < top k r := by unfold top;nlinarith
  intro n hn w hw
  let x := n-U
  have nx : top k r ≤ x := by
    unfold x top
    have h : 8*k*r+U ≤ 10*k*r := by linarith only [ku,Nat.mul_le_mul_left k hr,kp]
    omega
  have eq : n = x+U := by unfold x top at *;omega
  have xx : k*k ≤ edges x + x*U := by
    have xx : 2*k+1 ≤ x := by omega
    nlinarith only [twice x,Nat.mul_le_mul_left x xx,
      Nat.mul_le_mul_left k (show k ≤ x by omega),Nat.zero_le (x*U)]
  have build := stars (extend big nx enough) (n:=U) (.inl xx)
  have total : (∑ i, w i) = edges U + (edges x + x*U) := by
    change (∑ i, w i) = edges n at hw
    rw [eq,cross] at hw
    omega
  obtain ⟨f,g,pf,⟨u,v,pu,pv,loc⟩,ew⟩ := build w total
  exact paint kp eq pu pf pv (fun i => by rw [ew,loc])

theorem upper (p : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      (N:ℝ) ≤ M*scale p k ∧ Universal p k N := by
  obtain ⟨M,m,h⟩ := upperSizes p
  refine ⟨M,m,?_⟩
  filter_upwards [h,eventually_ge_atTop p] with k a b
  obtain ⟨r,hr,hk,hl,v⟩ := a
  exact ⟨_,v,finite_upper hr hk b hl⟩

theorem simultaneous {n : ℕ} (h : Universal p k N) (hn : N ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Exact w c ∧
      ∀ {W : Type*} [DecidableEq W] (X : Finset W) (G : W → W → Prop),
        Copy c X G → Split p X G := by
  obtain ⟨c,e,a⟩ := h n hn w hw
  exact ⟨c,e,fun _ _ => copy_split a⟩

end Rainbow.Tiers
