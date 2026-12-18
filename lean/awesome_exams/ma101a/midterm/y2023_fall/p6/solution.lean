module

public import awesome_exams.ma101a.midterm.y2023_fall.p6.statement
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p6

public section

/-- 第 6 题（按题面字面）：$f$ 在 $\mathbb R$ 上不一致连续。

取 $t_k=\pi/2+2\pi k$，令 $x_k=\sqrt{1-1/t_k}$（此时 $|x_k|<1$ 且
$f(x_k)=e^{t_k}\sin t_k=e^{t_k}$），并取 $y_k=1$（此时 $f(1)=0$）。
当 $k\to\infty$ 时 $x_k\to1$，故 $|x_k-1|$ 可任意小，而 $|f(x_k)-f(1)|=e^{t_k}\ge1$，
与一致连续性矛盾。 -/
theorem p6 : p6_stmt := by
  intro h
  rw [Metric.uniformContinuousOn_iff] at h
  obtain ⟨δ, hδ, hball⟩ := h 1 one_pos
  -- 取足够大的自然数 k，使 k > 1/δ 且 k > 1
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / δ) 1)
  have hk1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hk2 : 1 / δ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  -- t = π/2 + 2πk
  set t : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi) with ht_def
  have hklt : (k : ℝ) < (k : ℝ) * (2 * Real.pi) := by
    have hpos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi - 1) := mul_pos hkpos (by linarith)
    nlinarith
  have ht_gt_one : 1 < t := by
    rw [ht_def]
    linarith [hk1, hklt, Real.pi_pos]
  have ht_gt_inv : 1 / δ < t := by
    rw [ht_def]
    linarith [hk2, hklt, Real.pi_pos]
  have htpos : 0 < t := by linarith
  have hinv_pos : 0 < 1 / t := one_div_pos.mpr htpos
  have hinv_lt_one : 1 / t < 1 := by
    rw [div_lt_one htpos]
    exact ht_gt_one
  have hbase_nonneg : 0 ≤ 1 - 1 / t := by linarith
  have hbase_lt_one : 1 - 1 / t < 1 := by linarith
  -- x = sqrt(1 - 1/t) ∈ (0, 1)
  set x : ℝ := Real.sqrt (1 - 1 / t) with hx_def
  have hx_nonneg : 0 ≤ x := by rw [hx_def]; exact Real.sqrt_nonneg _
  have hx_lt_one : x < 1 := by
    rw [hx_def]
    have hsqrt := Real.sqrt_lt_sqrt hbase_nonneg (y := 1) hbase_lt_one
    simpa using hsqrt
  have hx_abs : |x| < 1 := by
    rw [abs_of_nonneg hx_nonneg]
    exact hx_lt_one
  -- 1/(1 - x^2) = t 且 sin t = 1
  have hx_sq : x ^ 2 = 1 - 1 / t := by
    rw [hx_def, Real.sq_sqrt hbase_nonneg]
  have hden : 1 - x ^ 2 = 1 / t := by
    rw [hx_sq]
    ring
  have hrecip : 1 / (1 - x ^ 2) = t := by
    rw [hden, one_div_one_div]
  have hsin : Real.sin t = 1 := by
    rw [ht_def, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hfx : f x = Real.exp t := by
    unfold f
    rw [ite_eq_left hx_abs, hrecip, hsin, mul_one]
  have hf1 : f 1 = 0 := by
    unfold f
    rw [ite_eq_right (by norm_num)]
  -- |x - 1| ≤ 1/t
  have hdist_eq : dist x 1 = 1 - x := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    ring
  have hbound_x : 1 - x ≤ 1 / t := by
    rw [hx_def]
    have hle_sqrt : 1 - 1 / t ≤ Real.sqrt (1 - 1 / t) := by
      rw [Real.le_sqrt hbase_nonneg hbase_nonneg]
      have h1 : 0 ≤ 1 - 1 / t := hbase_nonneg
      have h2 : 1 - 1 / t ≤ 1 := le_of_lt hbase_lt_one
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]
    linarith
  have hdist_lt : dist x 1 < δ := by
    rw [hdist_eq]
    have hdiv : 1 / t < δ := (one_div_lt htpos hδ).mpr ht_gt_inv
    linarith
  -- 一致连续性给出 dist (f x) (f 1) < 1
  have hball_x1 : dist (f x) (f 1) < 1 :=
    hball x (Set.mem_univ x) 1 (Set.mem_univ 1) hdist_lt
  -- 但 dist (f x) (f 1) = e^t ≥ 1，矛盾
  have hdist_f : dist (f x) (f 1) = Real.exp t := by
    rw [hfx, hf1, Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos t)]
  have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  linarith

end

end awesome_exams.ma101a.midterm.y2023_fall.p6
