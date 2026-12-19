module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p3

@[expose] public section

/-!
# MA102a 2024 春 期末 第 3 题的给定对象

- 3-1 中的累次积分区域为
  $$\{(x,y):1\le x\le 2,\ 2-x\le y\le \sqrt{2x-1}\};$$
- 3-2 中的累次积分区域为
  $$\{(x,y,z):0\le x\le 1,\ 0\le y\le 1-x,\ 0\le z\le x+y\}.$$
-/

/-- 3-1 的积分区域。 -/
def region31 : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 2 - p.1 ≤ p.2 ∧ p.2 ≤ Real.sqrt (2 * p.1 - 1)}

/-- 3-2 的积分区域。 -/
def region32 : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.1.1 ∧ p.1.1 ≤ 1 ∧ 0 ≤ p.1.2 ∧ p.1.2 ≤ 1 - p.1.1 ∧
    0 ≤ p.2 ∧ p.2 ≤ p.1.1 + p.1.2}

end

end awesome_exams.ma102a.final.y2024_spring.p3
