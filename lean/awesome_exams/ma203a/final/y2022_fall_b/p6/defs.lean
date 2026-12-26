module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p6

@[expose] public section

/-!
# MA203a 2022 秋 期末 B 卷 第六大题的定义

题面：求极限 $\lim_{n \to \infty} \left( \int_1^2 \ln x \cdot \cos^2(nx)\,dx \right)$。

建模说明：
- `I n` 表示第 $n$ 项积分 $\int_1^2 \ln x \cdot \cos^2(nx)\,dx$，
  其中 `n : ℕ` 在 `(n : ℝ) * x` 中强制转换为实数。
-/

/-- 第 $n$ 项积分 $I(n) = \int_1^2 \ln x \cdot \cos^2(nx)\,dx$。 -/
noncomputable def I (n : ℕ) : ℝ :=
  ∫ x in (1 : ℝ)..2, Real.log x * (Real.cos ((n : ℝ) * x)) ^ 2

end

end awesome_exams.ma203a.final.y2022_fall_b.p6
