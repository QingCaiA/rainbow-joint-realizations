import Rainbow.Allowances
/-! Combine the lists on successively smaller vertex sets. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Routes
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {d : V → ℕ}

lemma residual (sym : ∀ x y, c x y = c y x) (P : Outside c S q R)
    (diag : ∀ x, ¬ R x x) (thin : Control R S q b t d) (budget : ∑ x ∈ S, d x ≤ b^2) (sub : T ⊆ S)
    (size : T.card ≤ 2*width q*a) (big : t ≤ b) (pos : 0 < b) (ab : b ≤ a) :
    4*(T \ Bright c T a).card ≤ width q*a := by
  let U := T \ Bright c T a
  by_cases sm : U.card ≤ 2*a
  · unfold width
    change 4*U.card ≤ _
    linarith only [sm,Nat.zero_le (q*a),Nat.zero_le a]
  have su : U ⊆ T := sdiff_subset
  have heavy' := allowance_count thin budget sub pos ab size
  have ex : ∃ x ∈ U, count T (R x) ≤ a := by
    by_contra! h
    have inc : U ⊆ sel S (fun x => a < count T (R x)) :=
      fun x hx => mem_sel.mpr ⟨sub (su hx),h x hx⟩
    have := (card_le_card inc).trans heavy'
    omega
  obtain ⟨x,hx,thin⟩ := ex
  let Z := U \ sel T (R x)
  have sz : Z ⊆ U := sdiff_subset
  have l := light_at (s := 10*a) sym P ((sz.trans su).trans sub)
    (show x ∈ Z from mem_sdiff.mpr ⟨hx,fun h => diag x (mem_sel.mp h).2⟩)
    (fun y hy r' => (mem_sdiff.mp hy).2 (mem_sel.mpr ⟨su (sz hy),r'⟩)) (by
      intro y hy i
      apply le_trans (card_le_card (filter_subset_filter _ (sz.trans su)))
      exact le_of_not_gt (fun h => (mem_sdiff.mp (sz hy)).2 (mem_sel.mpr ⟨su (sz hy),i,h⟩)))
  have ge : U.card ≤ Z.card + count T (R x) := card_le_card_sdiff_add_card
  have ha : 1 ≤ a := pos.trans_le ab
  change 4*U.card ≤ _
  unfold width
  linarith only [l,ge,thin,ha,Nat.zero_le (q*a)]

lemma above_cap (H : Caps c S B b A) (hv : v ∈ S) (sub : T ⊆ S) {i : C}
    (big : b < (nbr c T {i} v).card) : i ∉ B := fun h =>
  not_le_of_gt big ((card_le_card (filter_subset_filter _ sub)).trans
    (degree_bound H.sym hv (H.small _ h)))

noncomputable def rate (q : ℕ) := 100*(width q)^3

private lemma potential (u v b A d e K : ℕ)
    (hp : 0 < b) (h : 4*v ≤ u) (h' : b ≤ u)
    (old : b*(v+b)*e ≤ v*K*A) (inc : 8*u*d ≤ K*A) :
    b*(u+b)*(d+e) ≤ u*K*A := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v+b by omega)
  have a : (v+b)*(u+b)*d ≤ (u-v)*K*A := by
    calc
      _ ≤ (2*u)*(2*u)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (u-v)*(8*u*d) := by
        have : u ≤ 2*(u-v) := by omega
        linarith only [Nat.mul_le_mul_right (u*d) this]
      _ ≤ _ := by rw [mul_assoc (u-v) K]; exact Nat.mul_le_mul_left _ inc
  have eq : (u-v)+v = u := Nat.sub_add_cancel (by omega)
  linarith only [Nat.mul_le_mul_left b a,Nat.mul_le_mul_left (u+b) old,
    congrArg (fun z : ℕ => z*b*K*A) eq]

private lemma excess_add {x y z u v w l : ℕ} (e : x ≤ y+z) (d : y ≤ l+w)
    (p : v+w ≤ u) : x-u ≤ l+(z-v) := by omega

/-- Accumulated lists on successive sets of decreasing size. The bound
on the list length is deliberately coarser than logarithmic. -/
theorem profile_layers (H : Caps c S B b A) {E : V → V → Prop} (P : Outside c S q E)
    (diag : ∀ x, ¬ E x x) (thin : Control E S q b t d) (budget : ∑ x ∈ S, d x ≤ b^2) (big : t ≤ b) (cap : S.card ≤ A)
    (sub : T ⊆ S) :
    ∃ U ⊆ T, U.card ≤ width q*b ∧ ∃ (D : V → Finset C) (L : ℕ),
      L^2*b ≤ 16*(width q*q)^2*T.card ∧ (∀ x ∈ S, (D x).card ≤ L) ∧
      b*(T.card+b)*((∑ x ∈ S, count (T \ U)
        (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x)) - (t*T.card + credit S q d T.card)) ≤ T.card*rate q*(A*S.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ width q*b
    · exact ⟨T,Subset.rfl,sm,fun _ => ∅,0,by simp,by simp,by simp [count,sel]⟩
    let M := width q
    let a := T.card/M
    have pm : 1 ≤ M := by unfold M width; omega
    have ab : b ≤ a := (Nat.le_div_iff_mul_le pm).mpr (by rw [mul_comm]; exact (not_le.mp sm).le)
    have pa := H.pos.trans ab
    have lo : M*a ≤ T.card := Nat.mul_div_le _ _
    have aT : a ≤ T.card := Nat.div_le_self _ _
    have hi : T.card ≤ 2*M*a := by
      have h : T.card < T.card/M*M + M := Nat.lt_div_mul_add pm
      have h' : M ≤ M*a := Nat.le_mul_of_pos_right _ pa
      rw [mul_comm (T.card/M)] at h
      change T.card < M*a+M at h
      linarith
    let W := Bright c T a
    let R := T \ W
    have sw : W ⊆ T := fun _ h => (mem_sel.mp h).1
    have sr : R ⊆ T := sdiff_subset
    have half : 4*R.card ≤ T.card := (residual H.sym P diag thin budget sub hi big H.pos ab).trans lo
    obtain ⟨U,su,small,D,L,bd,short,old⟩ :=
      ih R (Finset.ssubset_iff_subset_ne.mpr ⟨sr,fun e => by have := congrArg Finset.card e; omega⟩) (sr.trans sub)
    let J := lists P T a
    have jj (x : V) (hx : x ∈ S) : (J x).card ≤ 2*M*q := short_lists P sub hx hi pa
    refine ⟨U,su.trans sr,small,fun x => J x ∪ D x,2*M*q+L,?_,?_,?_⟩
    · have z : (2*M*q+L)^2*b ≤ 2*(2*M*q)^2*b + 2*L^2*b := by
        apply le_trans (Nat.mul_le_mul_right b (show (2*M*q+L)^2 ≤ 2*(2*M*q)^2+2*L^2 by
          have t := sq_nonneg ((2:ℤ)*M*q-L)
          exact_mod_cast (show ((2:ℤ)*M*q+L)^2 ≤ 2*(2*M*q)^2+2*L^2 by linarith))) (by ring_nf; exact le_rfl)
      change L^2*b ≤ 16*(M*q)^2*R.card at bd
      change _ ≤ 16*(M*q)^2*T.card
      linarith only [z,bd,Nat.mul_le_mul_left ((M*q)^2) half,
        Nat.mul_le_mul_left ((M*q)^2) (ab.trans aT)]
    · exact fun x hx => (card_union_le _ _).trans (Nat.add_le_add (jj x hx) (short x hx))
    let f (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x
    let s := A/a+1
    have ha : A ≤ a*s := by
      have e : A < A/a*a+a := Nat.lt_div_mul_add pa
      unfold s
      rw [mul_add,mul_comm a (A/a),mul_one]
      exact e.le
    have hsa : a*s ≤ 2*A := by
      have := aT.trans ((card_le_card sub).trans cap)
      unfold s
      rw [mul_add,mul_one]
      have := Nat.mul_div_le A a
      omega
    let D' := sel S (fun x => d x ≤ a ∧ a < count T (E x))
    have hd : D'.card ≤ t := thin T sub a ab hi
    have one (x : V) (hx : x ∈ S) : count W (f x) ≤ M*(q*s) +
        ((if x ∈ D' then W.card else 0) + (if a < d x then W.card else 0)) := by
      have any : count W (f x) ≤ W.card := card_le_card (show sel W (f x) ⊆ W from
        fun _ u => (mem_sel.mp u).1)
      by_cases high : a < d x
      · rw [if_pos high]; omega
      rw [if_neg high,add_zero]
      by_cases hy : x ∈ D'
      · rw [if_pos hy]; omega
      rw [if_neg hy,add_zero]
      have ok : count T (E x) ≤ a :=
        le_of_not_gt fun u => hy (mem_sel.mpr ⟨hx,le_of_not_gt high,u⟩)
      let Z := sel W (f x)
      have zw : Z ⊆ W := fun _ h => (mem_sel.mp h).1
      have zs : Z ⊆ S := zw.trans (sw.trans sub)
      have ex (v : V) (hv : v ∈ Z) : ∃ i, Star c T a v i := (mem_sel.mp (zw hv)).2
      let r (v : V) := if h : v ∈ Z then (ex v h).choose else c x x
      have big : ∀ v ∈ Z, Star c T a v (r v) := fun v hv => by
        simpa only [r,dif_pos hv] using (ex v hv).choose_spec
      have h := unlisted H P sub zs hx big pa ha ok (by
        intro v hv
        obtain ⟨_,xv,col,no⟩ := mem_sel.mp hv
        have nn := above_cap H (zs hv) sub (i := r v) (by
          have h' := big v hv; unfold Book.Star at h'; omega)
        exact ⟨xv,fun e => nn (e ▸ col),no⟩)
      apply Nat.le_of_mul_le_mul_left _ pa
      linarith only [h,Nat.mul_le_mul_right (q*s) hi,Nat.zero_le (Z.card*a)]
    have h := sum_le_sum one
    have ds : D' ⊆ S := fun _ h => (mem_sel.mp h).1
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_mem,inter_eq_right.mpr ds,
        sum_const,smul_eq_mul] at h
    have direct := h.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right W.card hd) _) _)
    have inc : 8*T.card*(S.card*(M*(q*s))) ≤ rate q*(A*S.card) := by
      calc
        _ ≤ 8*(2*M*a)*(S.card*(M*(q*s))) := by gcongr
        _ = 16*M^2*q*(a*s)*S.card := by ring
        _ ≤ 16*M^2*M*(2*A)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by unfold M width; omega)) hsa)
        _ ≤ _ := by
          change _ ≤ 100*M^3*(A*S.card)
          linarith only [Nat.zero_le (M^3*A*S.card)]
    have hsub (x : V) : sel (T \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x ∪ D x) ⊆
        sel W (f x) ∪ sel (R \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x) := by
      intro y hy
      obtain ⟨u,ne,col,no⟩ := mem_sel.mp hy
      obtain ⟨ty,nu⟩ := mem_sdiff.mp u
      by_cases w : y ∈ W
      · exact mem_union_left _ (mem_sel.mpr ⟨w,ne,col,fun e => no (mem_union_left _ e)⟩)
      exact mem_union_right _ (mem_sel.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ty,w⟩,nu⟩,
        ne,col,fun e => no (mem_union_right _ e)⟩)
    have e := sum_le_sum (s := S) (fun x _ => (card_le_card (hsub x)).trans (card_union_le _ _))
    rw [sum_add_distrib] at e
    have parts : t*R.card + t*W.card = t*T.card := by
      rw [← mul_add]; exact congrArg (t * ·) (card_sdiff_add_card_eq_card sw)
    apply le_trans _ (potential _ _ _ _ _ _ _ H.pos half (ab.trans aT) old inc)
    apply Nat.mul_le_mul_left
    have move := credit_step S q d (show R.card+W.card = T.card from card_sdiff_add_card_eq_card sw) hi
    exact excess_add e direct (by omega)
end Rainbow.Routes
