module

public import awesome_exams.ma101a.final.y2024_fall.p2.statement
import Mathlib.Order.Lattice.Nat

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2024_fall.p2

open Filter
open scoped Topology

public section

/-- 第 2 题：用显式 $\varepsilon$-$N$ 估计证明
$\displaystyle \lim_{n\to\infty}\frac{2n+4}{4n-5}=\frac12$。

对 $n\ge2$，有恒等式
$$\frac{2n+4}{4n-5}-\frac12=\frac{13}{2(4n-5)}.$$
给定 $\varepsilon>0$，取 $N$ 使 $4N-5>\frac{13}{2\varepsilon}$ 且 $N\ge2$；
则对 $n\ge N$ 有
$\left|\frac{2n+4}{4n-5}-\frac12\right|=\frac{13}{2(4n-5)}<\varepsilon$。 -/
theorem p2 : p2_stmt := by
  unfold p2_stmt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (13 / (2 * ε) + 5)
  refine ⟨N, ?_⟩
  intro n hn
  have hN_big : (2 : ℝ) < (N : ℝ) := by
    have hεpos : 0 < 13 / (2 * ε) := by positivity
    linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN_big.le
  have hn2 : 2 ≤ n := le_trans hN2 hn
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hden : 0 < 4 * (n : ℝ) - 5 := by linarith
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : 13 / (2 * ε) < 4 * (n : ℝ) - 5 := by linarith
  have hdiff :
      (2 * (n : ℝ) + 4) / (4 * (n : ℝ) - 5) - 1 / 2 =
        13 / (2 * (4 * (n : ℝ) - 5)) := by
    have hden' : (n : ℝ) * 4 - 5 ≠ 0 := by linarith
    field_simp [hden']
    ring
  rw [Real.dist_eq, hdiff, abs_of_pos (by positivity :
    0 < 13 / (2 * (4 * (n : ℝ) - 5)))]
  have hpos : 0 < 2 * (4 * (n : ℝ) - 5) := by positivity
  rw [div_lt_iff₀ hpos]
  have hmul : 13 < (4 * (n : ℝ) - 5) * (2 * ε) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hbig
  calc
    13 < (4 * (n : ℝ) - 5) * (2 * ε) := hmul
    _ = ε * (2 * (4 * (n : ℝ) - 5)) := by ring

end

end awesome_exams.ma101a.final.y2024_fall.p2
