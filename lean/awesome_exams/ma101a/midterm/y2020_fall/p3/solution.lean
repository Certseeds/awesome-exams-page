module

public import awesome_exams.ma101a.midterm.y2020_fall.p3.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p3

public section

/-! ### 辅助引理 -/

/-- 对数项 `Real.log ((1 + t) / (1 - t))` 在 `[0, x]`（`x < 1`）上连续。 -/
private lemma continuousOn_log_ratio {x : ℝ} (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (Set.Icc 0 x) := by
  have hratio : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Set.Icc 0 x) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.add continuousOn_id
    · exact continuousOn_const.sub continuousOn_id
    · intro t ht
      have htx : t ≤ x := ht.2
      have : 1 - t ≠ 0 := by linarith
      exact this
  refine ContinuousOn.log hratio ?_
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htx : t ≤ x := ht.2
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t := by linarith
  positivity

/-- 有理项 `2 * t / (1 - t ^ 2)` 在 `[0, x]`（`x < 1`）上连续。 -/
private lemma continuousOn_rat {x : ℝ} (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ => 2 * t / (1 - t ^ 2)) (Set.Icc 0 x) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact continuousOn_const.mul continuousOn_id
  · exact continuousOn_const.sub (continuousOn_id.pow 2)
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htx : t ≤ x := ht.2
    have : 1 - t ^ 2 ≠ 0 := by nlinarith
    exact this

/-- `t ↦ log ((1 + t) / (1 - t)) - 2 * t` 在 `[0, x]`（`x < 1`）上连续。 -/
private lemma continuousOn_f {x : ℝ} (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ => Real.log ((1 + t) / (1 - t)) - 2 * t) (Set.Icc 0 x) := by
  have hlin : ContinuousOn (fun t : ℝ => 2 * t) (Set.Icc 0 x) :=
    continuousOn_const.mul continuousOn_id
  exact (continuousOn_log_ratio hx1).sub hlin

/-- `t ↦ 2 * t / (1 - t ^ 2) - log ((1 + t) / (1 - t))` 在 `[0, x]`（`x < 1`）上连续。 -/
private lemma continuousOn_g {x : ℝ} (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t)))
      (Set.Icc 0 x) := by
  exact (continuousOn_rat hx1).sub (continuousOn_log_ratio hx1)

/-- `t ↦ log ((1 + t) / (1 - t))` 在 `(0, 1)` 上的导数。 -/
private lemma hasDerivAt_log_ratio {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
    (hasDerivAt_id' (x := t)).const_add 1
  have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id' (x := t)).const_sub 1
  have hrat : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
    refine (hnum.div hden ?_).congr_deriv ?_
    · linarith
    · field_simp
      ring
  have hne : (1 + t) / (1 - t) ≠ 0 := by
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 1 - t := by linarith
    positivity
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
  have h1t' : 1 - t ≠ 0 := by linarith
  have h1p : 1 + t ≠ 0 := by linarith
  refine (hrat.log hne).congr_deriv ?_
  field_simp
  ring

/-- `x ↦ log ((1 + x) / (1 - x)) - 2 * x` 在 `(0, 1)` 上的导数。 -/
private lemma hasDerivAt_f {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)) - 2 * s)
      (2 * t ^ 2 / (1 - t ^ 2)) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hlog := hasDerivAt_log_ratio ht
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
    hasDerivAt_const_mul (x := t) (2 : ℝ)
  refine (hlog.sub hlin).congr_deriv ?_
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- `x ↦ 2 * x / (1 - x ^ 2) - log ((1 + x) / (1 - x))` 在 `(0, 1)` 上的导数。 -/
private lemma hasDerivAt_g {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => 2 * s / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s)))
      (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
    hasDerivAt_const_mul (x := t) (2 : ℝ)
  have hden : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  have hdenne : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hrat : HasDerivAt (fun s : ℝ => 2 * s / (1 - s ^ 2))
      ((2 * (1 - t ^ 2) - 2 * t * (-(2 * t))) / (1 - t ^ 2) ^ 2) t :=
    hnum.div hden hdenne
  have hlog := hasDerivAt_log_ratio ht
  refine (hrat.sub hlog).congr_deriv ?_
  field_simp
  ring

/-- 若函数在 `[0, x]` 上连续、在 `(0, x)` 上导数恒正且 `h 0 = 0`，则 `h x > 0`。 -/
private lemma pos_of_deriv_pos {x : ℝ} (hx0 : 0 < x) {h h' : ℝ → ℝ}
    (h0 : h 0 = 0) (hcont : ContinuousOn h (Set.Icc 0 x))
    (hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt h (h' t) t)
    (hpos : ∀ t ∈ Set.Ioo 0 x, 0 < h' t) : 0 < h x := by
  obtain ⟨c, hc_mem, hc⟩ :=
    exists_hasDerivAt_eq_slope (f := h) (f' := h') hx0 hcont hderiv
  simp only [h0, sub_zero] at hc
  have hxne : x ≠ 0 := hx0.ne'
  have hmul : h' c * x = h x := (eq_div_iff hxne).mp hc
  rw [← hmul]
  exact mul_pos (hpos c hc_mem) hx0

/-- 左半不等式：`2 * x < log ((1 + x) / (1 - x))`。 -/
private lemma log_ratio_sub_two_mul_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x < Real.log ((1 + x) / (1 - x)) := by
  have hpos : 0 < (fun t : ℝ => Real.log ((1 + t) / (1 - t)) - 2 * t) x := by
    refine pos_of_deriv_pos (h := fun t : ℝ => Real.log ((1 + t) / (1 - t)) - 2 * t)
      (h' := fun t : ℝ => 2 * t ^ 2 / (1 - t ^ 2)) hx0 ?_ (continuousOn_f hx1) ?_ ?_
    · simp
    · intro t ht
      exact hasDerivAt_f ⟨ht.1, lt_trans ht.2 hx1⟩
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := lt_trans ht.2 hx1
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      refine div_pos ?_ h1t
      positivity
  linarith

/-- 右半不等式：`log ((1 + x) / (1 - x)) < 2 * x / (1 - x ^ 2)`。 -/
private lemma log_ratio_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) < 2 * x / (1 - x ^ 2) := by
  have hpos : 0 < (fun t : ℝ => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))) x := by
    refine pos_of_deriv_pos
      (h := fun t : ℝ => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t)))
      (h' := fun t : ℝ => 4 * t ^ 2 / (1 - t ^ 2) ^ 2) hx0 ?_ (continuousOn_g hx1) ?_ ?_
    · simp
    · intro t ht
      exact hasDerivAt_g ⟨ht.1, lt_trans ht.2 hx1⟩
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := lt_trans ht.2 hx1
      have h1t : 0 < 1 - t ^ 2 := by nlinarith
      have hden : 0 < (1 - t ^ 2) ^ 2 := pow_pos h1t 2
      refine div_pos ?_ hden
      positivity
  linarith

/-! ### 主定理 -/

theorem p3 : p3_stmt := by
  intro x hx0 hx1
  exact ⟨log_ratio_sub_two_mul_pos hx0 hx1, log_ratio_lt hx0 hx1⟩

end

end awesome_exams.ma101a.midterm.y2020_fall.p3
