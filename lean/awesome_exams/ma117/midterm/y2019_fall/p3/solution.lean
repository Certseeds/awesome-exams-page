module

public import awesome_exams.ma117.midterm.y2019_fall.p3.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p3

@[expose] public section

open Filter Topology

private lemma deriv_p3Fun : deriv p3Fun = fun x : ℝ => x ^ 2 * (x ^ 2 + 3) / (x ^ 2 + 1) ^ 2 := by
  funext x
  have hnum : HasDerivAt (fun z : ℝ => z ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hden : HasDerivAt (fun z : ℝ => z ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have hd : HasDerivAt (fun z : ℝ => z ^ 3 / (z ^ 2 + 1))
      ((3 * x ^ 2 * (x ^ 2 + 1) - x ^ 3 * (2 * x)) / (x ^ 2 + 1) ^ 2) x :=
    hnum.div hden (by positivity)
  change deriv (fun z : ℝ => z ^ 3 / (z ^ 2 + 1)) x = _
  rw [hd.deriv]
  field_simp
  ring

private lemma second_deriv_p3Fun (x : ℝ) :
    (deriv (deriv p3Fun)) x = 2 * x * (3 - x ^ 2) / (x ^ 2 + 1) ^ 3 := by
  rw [deriv_p3Fun]
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun z : ℝ => z ^ 2 + 3) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 3
  have hnum : HasDerivAt (fun z : ℝ => z ^ 2 * (z ^ 2 + 3))
      (2 * x * (x ^ 2 + 3) + x ^ 2 * (2 * x)) x := h1.mul h2
  have hden1 : HasDerivAt (fun z : ℝ => z ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have hden : HasDerivAt (fun z : ℝ => (z ^ 2 + 1) ^ 2)
      (2 * (x ^ 2 + 1) * (2 * x)) x := by
    have hp := hden1.pow 2
    convert hp using 1
    ring
  have hd : HasDerivAt (fun z : ℝ => z ^ 2 * (z ^ 2 + 3) / (z ^ 2 + 1) ^ 2)
      (((2 * x * (x ^ 2 + 3) + x ^ 2 * (2 * x)) * (x ^ 2 + 1) ^ 2 -
        x ^ 2 * (x ^ 2 + 3) * (2 * (x ^ 2 + 1) * (2 * x))) / ((x ^ 2 + 1) ^ 2) ^ 2) x :=
    hnum.div hden (by positivity)
  rw [hd.deriv]
  field_simp
  ring

private lemma strictMono_p3Fun : StrictMono p3Fun := by
  intro a b hab
  change a ^ 3 / (a ^ 2 + 1) < b ^ 3 / (b ^ 2 + 1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hP : 0 < a ^ 2 * b ^ 2 + a ^ 2 + a * b + b ^ 2 := by
    have heq : a ^ 2 * b ^ 2 + a ^ 2 + a * b + b ^ 2 =
        (a * b) ^ 2 + (a + b / 2) ^ 2 + (3 / 4) * b ^ 2 := by ring
    rw [heq]
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by intro h; subst h; linarith
      have hapos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg (a / 2)]
    · have hbpos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg (a * b), sq_nonneg (a + b / 2)]
  have hfac : b ^ 3 * (a ^ 2 + 1) - a ^ 3 * (b ^ 2 + 1) =
      (b - a) * (a ^ 2 * b ^ 2 + a ^ 2 + a * b + b ^ 2) := by ring
  nlinarith [mul_pos (sub_pos.mpr hab) hP]

lemma p3_1 : p3_1_stmt := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hnotmax : ¬ IsLocalMax p3Fun x := by
      intro hmax
      rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
      obtain ⟨ε, hε, hball⟩ := hmax
      have hdist : dist (x + ε / 2) x < ε := by
        rw [Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hle : p3Fun (x + ε / 2) ≤ p3Fun x := hball (by simpa [Metric.mem_ball] using hdist)
      have hlt : p3Fun x < p3Fun (x + ε / 2) := strictMono_p3Fun (by linarith)
      linarith
    have hnotmin : ¬ IsLocalMin p3Fun x := by
      intro hmin
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
      obtain ⟨ε, hε, hball⟩ := hmin
      have hdist : dist (x - ε / 2) x < ε := by
        rw [Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
          abs_of_pos (by linarith)]
        linarith
      have hle : p3Fun (x - ε / 2) ≥ p3Fun x := hball (by simpa [Metric.mem_ball] using hdist)
      have hlt : p3Fun (x - ε / 2) < p3Fun x := strictMono_p3Fun (by linarith)
      linarith
    exact ⟨hnotmax, hnotmin⟩
  · refine ⟨by rw [second_deriv_p3Fun]; norm_num, 1, by norm_num, Or.inl ⟨?_, ?_⟩⟩
    · intro x hx
      rw [second_deriv_p3Fun]
      apply div_neg_of_neg_of_pos
      · have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
        exact mul_neg_of_neg_of_pos (by linarith [hx.2]) (by nlinarith [hx2])
      · positivity
    · intro x hx
      rw [second_deriv_p3Fun]
      apply div_pos
      · have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
        exact mul_pos (by linarith [hx.1]) (by nlinarith [hx2])
      · positivity
  · refine ⟨by rw [second_deriv_p3Fun, hsq3]; simp, 1 / 2, by norm_num, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      rw [second_deriv_p3Fun]
      apply div_pos
      · have hxpos : 0 < x := by linarith [hx.1]
        have hx2 : x ^ 2 < 3 := by nlinarith [hx.2, hsq3pos]
        exact mul_pos (by linarith [hxpos]) (by linarith [hx2])
      · positivity
    · intro x hx
      rw [second_deriv_p3Fun]
      apply div_neg_of_neg_of_pos
      · have hxpos : 0 < x := by linarith [hx.1, hsq3pos]
        have hx2 : x ^ 2 > 3 := by nlinarith [hx.1, hsq3pos]
        exact mul_neg_of_pos_of_neg (by linarith [hxpos]) (by linarith [hx2])
      · positivity
  · refine ⟨by rw [second_deriv_p3Fun]; simp [hsq3], 1 / 2, by norm_num, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      rw [second_deriv_p3Fun]
      apply div_pos
      · have hxneg : x < 0 := by linarith [hx.2]
        have hx2 : x ^ 2 > 3 := by nlinarith [hx.2, hsq3_gt, hsq3pos]
        exact mul_pos_of_neg_of_neg (by linarith [hxneg]) (by linarith [hx2])
      · positivity
    · intro x hx
      rw [second_deriv_p3Fun]
      apply div_neg_of_neg_of_pos
      · have hxneg : x < 0 := by linarith [hx.2, hsq3_gt]
        have hx2 : x ^ 2 < 3 := by nlinarith [hx.1, hsq3pos]
        exact mul_neg_of_neg_of_pos (by linarith [hxneg] : 2 * x < 0) (by linarith [hx2])
      · positivity
  · change (0 : ℝ) ^ 3 / (0 ^ 2 + 1) = 0
    norm_num
  · change (Real.sqrt 3) ^ 3 / (Real.sqrt 3 ^ 2 + 1) = _
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq3]
    norm_num
  · change (-Real.sqrt 3) ^ 3 / ((-Real.sqrt 3) ^ 2 + 1) = _
    rw [show (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3 ^ 2 * Real.sqrt 3) by ring,
      show (-Real.sqrt 3) ^ 2 = Real.sqrt 3 ^ 2 by ring, hsq3]
    ring

lemma p3_2 : p3_2_stmt := by
  have hcont : Continuous p3Fun := by
    have hnum : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
    have hden : Continuous (fun x : ℝ => x ^ 2 + 1) := by fun_prop
    exact hnum.div hden (fun x => by positivity)
  have hinv_top : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hinv_bot : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 (0 : ℝ)) := tendsto_inv_atBot_zero
  have hdiff : Tendsto (fun x : ℝ => p3Fun x - x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
      simpa only [neg_zero] using hinv_top.neg
    have h2 : Tendsto (fun x : ℝ => 1 + (x⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa only [inv_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
        (hinv_top.pow 2).const_add 1
    have hdiv := h1.div h2 (by norm_num)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    change -x⁻¹ / (1 + (x⁻¹) ^ 2) = x ^ 3 / (x ^ 2 + 1) - x
    field_simp [hx0]
    ring
  have hdiff_bot : Tendsto (fun x : ℝ => p3Fun x - x) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -x⁻¹) atBot (𝓝 0) := by
      simpa only [neg_zero] using hinv_bot.neg
    have h2 : Tendsto (fun x : ℝ => 1 + (x⁻¹) ^ 2) atBot (𝓝 1) := by
      simpa only [inv_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
        (hinv_bot.pow 2).const_add 1
    have hdiv := h1.div h2 (by norm_num)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := ne_of_lt hx
    change -x⁻¹ / (1 + (x⁻¹) ^ 2) = x ^ 3 / (x ^ 2 + 1) - x
    field_simp [hx0]
    ring
  refine ⟨hcont, ?_, ?_, hdiff, hdiff_bot⟩
  · rintro ⟨L, hL⟩
    have hsub := hL.sub hdiff
    rw [sub_zero] at hsub
    have hid : Tendsto (fun x : ℝ => x) atTop (𝓝 L) := by
      simpa using hsub
    obtain ⟨x, hx1, hx2⟩ := ((hid.eventually (Iio_mem_nhds (show L < L + 1 by linarith))).and
      (eventually_gt_atTop (L + 1))).exists
    linarith
  · rintro ⟨L, hL⟩
    have hsub := hL.sub hdiff_bot
    rw [sub_zero] at hsub
    have hid : Tendsto (fun x : ℝ => x) atBot (𝓝 L) := by
      simpa using hsub
    obtain ⟨x, hx1, hx2⟩ := ((hid.eventually (Ioi_mem_nhds (show L - 1 < L by linarith))).and
      (eventually_lt_atBot (L - 1))).exists
    linarith

end

end awesome_exams.ma117.midterm.y2019_fall.p3
