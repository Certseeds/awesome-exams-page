module

public import awesome_exams.ma212.final.y2021_fall.p1_3.statement
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p1_3

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

public section

private lemma hasSum_exp_series (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

private lemma hasSum_poisson_first (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (r ^ n / (n.factorial : ℝ)))
      (r * Real.exp r) := by
  let g : ℕ → ℝ := fun n => r ^ n / (n.factorial : ℝ)
  let f1 : ℕ → ℝ := fun n => (n : ℝ) * g n
  have hg : HasSum g (Real.exp r) := hasSum_exp_series r
  have hshift : HasSum (fun n : ℕ => f1 (n + 1)) (r * Real.exp r) := by
    have hmul := hg.mul_left r
    convert hmul using 1
    funext n
    simp only [g, f1]
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfacne : (n.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hn1, hfac, pow_succ]
    field_simp [hn1ne, hfacne]
  have h := (hasSum_nat_add_iff (f := f1) 1).mp hshift
  simpa [f1] using h

private lemma hasSum_poisson_second (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * (r ^ n / (n.factorial : ℝ)))
      (r ^ 2 * Real.exp r) := by
  let g : ℕ → ℝ := fun n => r ^ n / (n.factorial : ℝ)
  let f2 : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) * g n
  have hg : HasSum g (Real.exp r) := hasSum_exp_series r
  have hshift : HasSum (fun n : ℕ => f2 (n + 2)) (r ^ 2 * Real.exp r) := by
    have hmul := hg.mul_left (r ^ 2)
    convert hmul using 1
    funext n
    simp only [g, f2]
    have hfac2 : ((n + 2).factorial : ℝ) =
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      push_cast
      ring
    have hn2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have h2ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfacne : (n.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hn2, hfac2, pow_add]
    field_simp [h2ne, h1ne, hfacne]
    ring
  have h := (hasSum_nat_add_iff (f := f2) 2).mp hshift
  have hsum : ∑ i ∈ Finset.range 2, f2 i = 0 := by
    simp [f2, Finset.sum_range_succ]
  rw [hsum, add_zero] at h
  simpa [f2] using h

private lemma hasSum_w_weight (r : ℝ) :
    HasSum (fun n : ℕ => (Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) 1 := by
  have h := (hasSum_exp_series r).mul_left (Real.exp (-r))
  have hfun : (fun n : ℕ => Real.exp (-r) * (r ^ n / (n.factorial : ℝ))) =
      fun n : ℕ => (Real.exp (-r) * r ^ n) / (n.factorial : ℝ) := by
    funext n
    rw [mul_div_assoc]
  have hval : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add]
    have hsum : -r + r = 0 := by ring
    rw [hsum, Real.exp_zero]
  rw [hfun, hval] at h
  exact h

private lemma hasSum_w_linear (r : ℝ) :
    HasSum (fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ)) r := by
  have h := (hasSum_poisson_first r).mul_left (Real.exp (-r))
  have hfun : (fun n : ℕ => Real.exp (-r) * ((n : ℝ) * (r ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ) := by
    funext n
    rw [mul_div_assoc]
    ring
  have hval : Real.exp (-r) * (r * Real.exp r) = r := by
    rw [← mul_assoc, mul_right_comm, ← Real.exp_add]
    have hsum : -r + r = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hfun, hval] at h
  exact h

private lemma hasSum_w_square (r : ℝ) :
    HasSum (fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ) ^ 2)
      (r ^ 2 + r) := by
  have h1 := hasSum_poisson_first r
  have h2 := hasSum_poisson_second r
  have h := h1.add h2
  have hm := h.mul_left (Real.exp (-r))
  have hfun : (fun n : ℕ => Real.exp (-r) *
        ((n : ℝ) * (r ^ n / (n.factorial : ℝ)) +
          (n : ℝ) * ((n : ℝ) - 1) * (r ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ) ^ 2 := by
    funext n
    rw [mul_div_assoc]
    ring
  have hval : Real.exp (-r) * (r * Real.exp r + r ^ 2 * Real.exp r) = r ^ 2 + r := by
    rw [show r * Real.exp r + r ^ 2 * Real.exp r = (r + r ^ 2) * Real.exp r by ring]
    rw [← mul_assoc, mul_right_comm, ← Real.exp_add]
    have hsum : -r + r = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
    ring
  rw [hfun, hval] at hm
  exact hm

private lemma tsum_w_centered (r : ℝ) :
    ∑' n : ℕ, ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * ((n : ℝ) - r) = 0 := by
  have hw := hasSum_w_weight r
  have hl := hasSum_w_linear r
  have h := hl.sub (hw.mul_left r)
  have hfun : (fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ) -
        r * ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ))) =
      fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * ((n : ℝ) - r) := by
    funext n
    ring
  have hval : r - r * 1 = 0 := by ring
  rw [hval, hfun] at h
  exact h.tsum_eq

private lemma tsum_w_centered_sq (r : ℝ) :
    ∑' n : ℕ, ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * ((n : ℝ) - r) ^ 2 = r := by
  have hw := hasSum_w_weight r
  have hl := hasSum_w_linear r
  have hsq := hasSum_w_square r
  have h := (hsq.sub (hl.mul_left (2 * r))).add (hw.mul_left (r ^ 2))
  have hfun : (fun n : ℕ =>
        ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ) ^ 2 -
          2 * r * (((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * (n : ℝ)) +
          r ^ 2 * ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ))) =
      fun n : ℕ => ((Real.exp (-r) * r ^ n) / (n.factorial : ℝ)) * ((n : ℝ) - r) ^ 2 := by
    funext n
    ring
  have hval : (r ^ 2 + r) - 2 * r * r + r ^ 2 * 1 = r := by ring
  rw [hval, hfun] at h
  exact h.tsum_eq

private lemma integral_poissonReal_eq (lam : ℝ) (hlam : 0 < lam) (f : ℝ → ℝ)
    (hf : Measurable f) :
    ∫ x : ℝ, f x ∂(poissonReal lam) =
      ∑' n : ℕ, ((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) * f (n : ℝ) := by
  unfold poissonReal
  rw [integral_map (μ := poissonMeasure (Real.toNNReal lam)) (φ := (Nat.cast : ℕ → ℝ))
    Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable]
  change ∫ n : ℕ, f (n : ℝ) ∂(poissonMeasure (Real.toNNReal lam)) = _
  rw [integral_poissonMeasure (Real.toNNReal lam) (fun n : ℕ => f (n : ℝ))]
  refine tsum_congr fun n => ?_
  simp only [smul_eq_mul]
  rw [Real.coe_toNNReal lam hlam.le]

theorem p1_3 : p1_3_stmt := by
  intro lam hlam Ω _ P hP Ω' _ P' hP' X Y hIndep hLaw hY
  let W : ℕ → Ω → ℝ := fun i ω => (X i ω - lam) / Real.sqrt lam
  have hsqrtlam_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hW0_int : ∫ ω, W 0 ω ∂P = 0 := by
    have hcont : Continuous (fun x : ℝ => (x - lam) / Real.sqrt lam) := by fun_prop
    have hcomp : ∫ ω, (X 0 ω - lam) / Real.sqrt lam ∂P =
        ∫ x : ℝ, (x - lam) / Real.sqrt lam ∂(poissonReal lam) := by
      simpa [Function.comp_def] using
        (hLaw 0).integral_comp (f := fun x : ℝ => (x - lam) / Real.sqrt lam)
          hcont.measurable.aestronglyMeasurable
    dsimp [W]
    rw [hcomp, integral_poissonReal_eq lam hlam
      (fun x : ℝ => (x - lam) / Real.sqrt lam) (by fun_prop : Measurable _)]
    calc
      (∑' n : ℕ, ((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) *
          (((n : ℝ) - lam) / Real.sqrt lam)) =
          ∑' n : ℕ, (((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) *
            ((n : ℝ) - lam)) * (Real.sqrt lam)⁻¹ := by
            refine tsum_congr fun n => ?_
            ring
      _ = (∑' n : ℕ, ((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) *
            ((n : ℝ) - lam)) * (Real.sqrt lam)⁻¹ := by
            rw [tsum_mul_right]
      _ = 0 := by rw [tsum_w_centered]; simp
  have hW0sq_int : ∫ ω, (W 0 ω) ^ 2 ∂P = 1 := by
    have hcont : Continuous (fun x : ℝ => ((x - lam) / Real.sqrt lam) ^ 2) := by fun_prop
    have hcomp : ∫ ω, ((X 0 ω - lam) / Real.sqrt lam) ^ 2 ∂P =
        ∫ x : ℝ, ((x - lam) / Real.sqrt lam) ^ 2 ∂(poissonReal lam) := by
      simpa [Function.comp_def] using
        (hLaw 0).integral_comp (f := fun x : ℝ => ((x - lam) / Real.sqrt lam) ^ 2)
          hcont.measurable.aestronglyMeasurable
    dsimp [W]
    rw [hcomp, integral_poissonReal_eq lam hlam
      (fun x : ℝ => ((x - lam) / Real.sqrt lam) ^ 2) (by fun_prop : Measurable _)]
    calc
      (∑' n : ℕ, ((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) *
          (((n : ℝ) - lam) / Real.sqrt lam) ^ 2) =
          ∑' n : ℕ, (((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) *
            ((n : ℝ) - lam) ^ 2) * (lam)⁻¹ := by
            refine tsum_congr fun n => ?_
            rw [div_pow, Real.sq_sqrt hlam.le]
            ring
      _ = (∑' n : ℕ, ((Real.exp (-lam) * lam ^ n) / (n.factorial : ℝ)) *
            ((n : ℝ) - lam) ^ 2) * (lam)⁻¹ := by
            rw [tsum_mul_right]
      _ = 1 := by
            rw [tsum_w_centered_sq]
            field_simp [hlam.ne']
  have hcontW : Continuous (fun x : ℝ => (x - lam) / Real.sqrt lam) := by fun_prop
  have hW0_aemeas : AEMeasurable (W 0) P := by
    dsimp [W]
    exact hcontW.measurable.comp_aemeasurable (hLaw 0).aemeasurable
  have hW0_aestrong : AEStronglyMeasurable (W 0) P := hW0_aemeas.aestronglyMeasurable
  have hW0sq_integrable : Integrable (fun ω : Ω => (W 0 ω) ^ 2) P := by
    by_contra h
    have hzero := integral_undef h
    linarith
  have hW0_memLp : MemLp (W 0) 2 P := by
    rw [memLp_two_iff_integrable_sq hW0_aestrong]
    exact hW0sq_integrable
  have hW0_var : variance (W 0) P = 1 := by
    have h := variance_of_integral_eq_zero (μ := P) (X := W 0) hW0_aemeas hW0_int
    rw [h, hW0sq_int]
  have hW0_var_nn : (variance (W 0) P).toNNReal = 1 := by
    rw [hW0_var]
    norm_num
  have hY' : HasLaw Y (gaussianReal 0 (variance (W 0) P).toNNReal) P' := by
    rw [hW0_var_nn]
    simpa using hY
  have hindepW : iIndepFun W P := by
    have h := hIndep.comp (fun (_ : ℕ) (x : ℝ) => (x - lam) / Real.sqrt lam)
      (fun _ => by fun_prop)
    simpa [W, Function.comp_def] using h
  have hidentW : ∀ i : ℕ, IdentDistrib (W i) (W 0) P P := by
    intro i
    have h : IdentDistrib (X i) (X 0) P P := (hLaw i).identDistrib (hLaw 0)
    have h2 := h.comp (u := fun x : ℝ => (x - lam) / Real.sqrt lam) (by fun_prop)
    simpa [W, Function.comp_def] using h2
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := W) hY'
    hW0_memLp hindepW hidentW
  have hfun : (fun (n : ℕ) (ω : Ω) =>
      (Real.sqrt ((n : ℝ) * lam))⁻¹ *
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * lam)) =
      (fun (n : ℕ) (ω : Ω) =>
        (Real.sqrt (n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, W k ω - (n : ℝ) * ∫ x : Ω, W 0 x ∂P)) := by
    funext n ω
    rw [hW0_int, mul_zero, sub_zero]
    dsimp [W]
    by_cases hn : n = 0
    · subst n
      simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrtn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
      have hsum : (∑ k ∈ Finset.range n, (X k ω - lam) / Real.sqrt lam) =
          (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * lam) / Real.sqrt lam := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const]
        simp [Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      rw [Real.sqrt_mul (Nat.cast_nonneg n) lam]
      field_simp [hsqrtn_ne, hsqrtlam_ne]
  have hXmem : ∀ k : ℕ, MemLp (X k) 2 P := fun k => by
    have heq : X k = fun ω => Real.sqrt lam * W k ω + lam := by
      ext ω; dsimp [W]; field_simp [hsqrtlam_ne]; ring
    rw [heq]
    exact (((hidentW k).memLp_iff.mpr hW0_memLp).const_mul _).add (memLp_const lam)
  have hXint : ∀ k : ℕ, Integrable (X k) P := fun k => (hXmem k).integrable one_le_two
  have hSmem : ∀ n : ℕ, MemLp (fun ω => ∑ k ∈ Finset.range n, X k ω) 2 P := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have : (fun ω => ∑ k ∈ Finset.range (n + 1), X k ω) =
          (fun ω => ∑ k ∈ Finset.range n, X k ω) + X n := by
        ext ω; exact Finset.sum_range_succ _ n
      rw [this]; exact ih.add (hXmem n)
  have hsum_mean : ∀ n : ℕ, ∫ ω, ∑ k ∈ Finset.range n, X k ω ∂P = (n : ℝ) * lam := by
    intro n
    have hX0 : ∀ k : ℕ, ∫ ω, X k ω ∂P = lam := by
      intro k
      have heq : X k = fun ω => Real.sqrt lam * W k ω + lam := by
        ext ω; dsimp [W]; field_simp [hsqrtlam_ne]; ring
      have hWint : Integrable (W k) P :=
        ((hidentW k).memLp_iff.mpr hW0_memLp).integrable one_le_two
      rw [heq, integral_add (hWint.const_mul _) (integrable_const lam),
        integral_const_mul, (hidentW k).integral_eq, hW0_int, mul_zero, zero_add,
        integral_const]
      simp
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (fun ω => ∑ k ∈ Finset.range (n + 1), X k ω) =
          fun ω => (∑ k ∈ Finset.range n, X k ω) + X n ω := by
        ext ω; exact Finset.sum_range_succ _ n
      rw [hsplit, integral_add ((hSmem n).integrable one_le_two) (hXint n), ih, hX0 n]
      push_cast; ring
  have hsum_var : ∀ n : ℕ, variance (fun ω => ∑ k ∈ Finset.range n, X k ω) P = (n : ℝ) * lam := by
    intro n
    have hfun_eq : (fun ω => ∑ k ∈ Finset.range n, X k ω) = ∑ k ∈ Finset.range n, X k := by
      ext ω; simp
    rw [hfun_eq, IndepFun.variance_sum (fun k _ => hXmem k)
      (fun i _ j _ hij => hIndep.indepFun hij)]
    have hXvar : ∀ k : ℕ, variance (X k) P = lam := by
      intro k
      have heq : X k = fun ω => Real.sqrt lam * W k ω + lam := by
        ext ω; dsimp [W]; field_simp [hsqrtlam_ne]; ring
      rw [heq,
        variance_add_const ((hidentW k).memLp_iff.mpr hW0_memLp
          |>.aemeasurable.const_mul _).aestronglyMeasurable,
        variance_const_mul, (hidentW k).variance_eq, hW0_var, Real.sq_sqrt hlam.le, mul_one]
    simp [hXvar]
  have htend_inv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * lam)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => ((n : ℝ) * lam)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hlam tendsto_natCast_atTop_atTop)
    simpa [one_div] using this
  have hcheb_bound : ∀ n : ℕ, 0 < n →
      P.real {ω : Ω |
          (n : ℝ) * lam ≤ |∑ k ∈ Finset.range n, X k ω - ∫ ω', ∑ k ∈ Finset.range n, X k ω' ∂P|} ≤
        1 / ((n : ℝ) * lam) := by
    intro n hn
    have hnl_pos : 0 < (n : ℝ) * lam := mul_pos (Nat.cast_pos.mpr hn) hlam
    have hcheb := meas_ge_le_variance_div_sq (hSmem n) hnl_pos
    have hne_top : ENNReal.ofReal (variance (fun ω => ∑ k ∈ Finset.range n, X k ω) P /
        ((n : ℝ) * lam) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    calc P.real _ ≤ variance (fun ω => ∑ k ∈ Finset.range n, X k ω) P / ((n : ℝ) * lam) ^ 2 := hreal
      _ = ((n : ℝ) * lam) / ((n : ℝ) * lam) ^ 2 := by rw [hsum_var n]
      _ = 1 / ((n : ℝ) * lam) := by field_simp [hnl_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact hCLT
  · have htend0 : Tendsto (fun n : ℕ => P.real {ω : Ω |
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * lam) / ((n : ℝ) * lam) ≤ -1}) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ htend_inv
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnl_pos : 0 < (n : ℝ) * lam := mul_pos (Nat.cast_pos.mpr hn) hlam
      have hsub : {ω : Ω | (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * lam) / ((n : ℝ) * lam) ≤ -1} ⊆
          {ω : Ω | (n : ℝ) * lam ≤ |∑ k ∈ Finset.range n, X k ω -
            ∫ ω', ∑ k ∈ Finset.range n, X k ω' ∂P|} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [hsum_mean n]
        rw [div_le_iff₀ hnl_pos] at hω
        exact le_trans (by linarith) (neg_le_abs _)
      exact le_trans (measureReal_mono hsub) (hcheb_bound n hn)
    intro htend
    have hcdf_eq : ProbabilityTheory.cdf (gaussianReal 0 1) (-1) = 0 :=
      tendsto_nhds_unique htend htend0
    have hcdf_pos : 0 < ProbabilityTheory.cdf (gaussianReal 0 1) (-1) := by
      rw [cdf_eq_real, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
      have hsub : Set.Ioo (-2 : ℝ) (-1) ⊆ Set.Iic (-1) := fun x hx => hx.2.le
      have hpos : 0 < (volume.withDensity (gaussianPDF 0 1)) (Set.Ioo (-2 : ℝ) (-1)) := by
        rw [withDensity_apply _ measurableSet_Ioo]
        let m := gaussianPDFReal 0 1 2
        have hm : 0 < m := by dsimp [m]; unfold gaussianPDFReal; positivity
        have hle : ∫⁻ _ in Set.Ioo (-2 : ℝ) (-1), ENNReal.ofReal m ∂volume ≤
            ∫⁻ x in Set.Ioo (-2 : ℝ) (-1), gaussianPDF 0 1 x ∂volume := by
          refine setLIntegral_mono_ae (measurable_gaussianPDF 0 1).aemeasurable
            (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal ?_)
          dsimp [m]; unfold gaussianPDFReal
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          simp only [sub_zero, NNReal.coe_one, mul_one]
          nlinarith [hx.1, hx.2]
        rw [setLIntegral_const, Real.volume_Ioo] at hle
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne'
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hle
      have hfin : (volume.withDensity (gaussianPDF 0 1)) (Set.Iic (-1)) ≠ ⊤ := by
        rw [← gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
        exact measure_ne_top _ _
      exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono hsub)).ne' hfin
    linarith
  · have htend0 : Tendsto (fun n : ℕ => P.real {ω : Ω | ∑ k ∈ Finset.range n, X k ω ≤ 0})
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ htend_inv
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hsub : {ω : Ω | ∑ k ∈ Finset.range n, X k ω ≤ 0} ⊆
          {ω : Ω | (n : ℝ) * lam ≤ |∑ k ∈ Finset.range n, X k ω -
            ∫ ω', ∑ k ∈ Finset.range n, X k ω' ∂P|} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [hsum_mean n]
        exact le_trans (by linarith) (neg_le_abs _)
      exact le_trans (measureReal_mono hsub) (hcheb_bound n hn)
    intro htend
    have hcdf_eq : ProbabilityTheory.cdf (gaussianReal 0 1) 0 = 0 :=
      tendsto_nhds_unique htend htend0
    have hcdf_pos : 0 < ProbabilityTheory.cdf (gaussianReal 0 1) 0 := by
      rw [cdf_eq_real, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
      have hsub : Set.Ioo (-1 : ℝ) 0 ⊆ Set.Iic 0 := fun x hx => hx.2.le
      have hpos : 0 < (volume.withDensity (gaussianPDF 0 1)) (Set.Ioo (-1 : ℝ) 0) := by
        rw [withDensity_apply _ measurableSet_Ioo]
        let m := gaussianPDFReal 0 1 1
        have hm : 0 < m := by dsimp [m]; unfold gaussianPDFReal; positivity
        have hle : ∫⁻ _ in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal m ∂volume ≤
            ∫⁻ x in Set.Ioo (-1 : ℝ) 0, gaussianPDF 0 1 x ∂volume := by
          refine setLIntegral_mono_ae (measurable_gaussianPDF 0 1).aemeasurable
            (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal ?_)
          dsimp [m]; unfold gaussianPDFReal
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          simp only [sub_zero, NNReal.coe_one, mul_one]
          nlinarith [hx.1, hx.2]
        rw [setLIntegral_const, Real.volume_Ioo] at hle
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne'
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hle
      have hfin : (volume.withDensity (gaussianPDF 0 1)) (Set.Iic 0) ≠ ⊤ := by
        rw [← gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
        exact measure_ne_top _ _
      exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono hsub)).ne' hfin
    linarith

end

end awesome_exams.ma212.final.y2021_fall.p1_3
