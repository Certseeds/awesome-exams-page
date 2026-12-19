module

public import awesome_exams.ma102a.final.y2024_spring.p5.statement
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p5

public section

/-- 第 5 题：在约束 $x+y+z=12$、$x^2+y^2+z^2=56$ 下，
$f(x,y,z)=x+3y+5z$ 的最大值为 $44$，在 $(2,4,6)$ 处取到。 -/
theorem p5 : p5_stmt := by
  constructor
  · intro x y z hf
    obtain ⟨hs, hq⟩ := hf
    let a : ℝ := x - 4
    let b : ℝ := y - 4
    let c : ℝ := z - 4
    have habc : a + b + c = 0 := by
      simp only [a, b, c]
      linarith
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 8 := by
      simp only [a, b, c]
      nlinarith [hs, hq]
    have hL : objective x y z - 36 = -2 * a + 2 * c := by
      unfold objective
      simp only [a, c]
      linarith
    have hcauchy : (-2 * a + 2 * c) ^ 2 ≤ 64 := by
      have hident : 8 * (a ^ 2 + c ^ 2) - (-2 * a + 2 * c) ^ 2 = 4 * (a + c) ^ 2 := by
        ring
      have hnonneg : 0 ≤ 8 * (a ^ 2 + c ^ 2) - (-2 * a + 2 * c) ^ 2 := by
        rw [hident]
        positivity
      have hle : a ^ 2 + c ^ 2 ≤ 8 := by
        have hb : b ^ 2 ≥ 0 := sq_nonneg b
        linarith
      nlinarith
    have ht : -2 * a + 2 * c ≤ 8 := by
      by_contra h
      have hgt : 8 < -2 * a + 2 * c := not_le.mp h
      nlinarith
    linarith
  · refine ⟨2, 4, 6, ?_, ?_⟩
    · norm_num [feasible]
    · norm_num [objective]

end

end awesome_exams.ma102a.final.y2024_spring.p5
