module

public import awesome_exams.ma101a.midterm.y2022_fall.p5_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_2

open Filter
open scoped Topology

public section

/-- 反例：`a n = (-1)^n`，取 `k = 2`，则 `a (n + 2) = a n`，故 `|a (n + 2) - a n| = 0`，
但 `(-1)^n` 在 `1` 与 `-1` 之间振荡，不收敛。 -/
theorem p5_2 : p5_2_stmt := by
  intro h
  -- 反例数列 `a n = (-1)^n` 满足条件（取 `k = 2`）。
  have hk :
      ∃ k : ℕ, 0 < k ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n →
          |((-1 : ℝ) ^ (n + k)) - (-1 : ℝ) ^ n| < ε := by
    refine ⟨2, by norm_num, ?_⟩
    intro ε hε
    refine ⟨0, ?_⟩
    intro n _hn
    have hpow : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
      rw [pow_add]
      norm_num
    rw [hpow, sub_self, abs_zero]
    exact hε
  obtain ⟨L, hL⟩ := h (fun n => (-1 : ℝ) ^ n) hk
  -- 由收敛性取 `ε = 1`，得到充分大的 `N`，使从 `N` 起都落在 `L` 的 `1` 邻域内。
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL 1 (by norm_num)
  have h1 : dist ((-1 : ℝ) ^ (N + 1)) L < 1 := hN (N + 1) (by omega)
  have h2 : dist L ((-1 : ℝ) ^ (N + 2)) < 1 := by
    rw [dist_comm]
    exact hN (N + 2) (by omega)
  -- 相邻两项一为 `1` 一为 `-1`，距离为 `2`。
  have hx : |(-1 : ℝ) ^ (N + 1)| = 1 := by
    rw [abs_pow]
    norm_num
  have h2pow : (-1 : ℝ) ^ (N + 2) = -((-1 : ℝ) ^ (N + 1)) := by
    rw [pow_succ]
    ring
  have hd : dist ((-1 : ℝ) ^ (N + 1)) ((-1 : ℝ) ^ (N + 2)) = 2 := by
    rw [h2pow, Real.dist_eq]
    have hsub : (-1 : ℝ) ^ (N + 1) - -((-1 : ℝ) ^ (N + 1)) =
        2 * (-1 : ℝ) ^ (N + 1) := by ring
    rw [hsub, abs_mul, hx]
    norm_num
  -- 三角不等式给出距离 `< 2`，与距离等于 `2` 矛盾。
  have htri :
      dist ((-1 : ℝ) ^ (N + 1)) ((-1 : ℝ) ^ (N + 2)) ≤
        dist ((-1 : ℝ) ^ (N + 1)) L + dist L ((-1 : ℝ) ^ (N + 2)) :=
    dist_triangle _ _ _
  linarith

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_2
