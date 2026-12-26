module

public import awesome_exams.ma212.midterm.y2022_fall.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-4

原题面：设随机变量 $X\sim U(2,5)$，从该分布独立抽取三次观测，
问至少两次观测值小于 $4$ 的概率。选项：
(A) $\frac{20}{27}$、(B) $\frac{12}{27}$、(C) $\frac25$、(D) $\frac23$。

独立核算与答案：$P(X<4)=\frac{2}{3}$，三次独立观测中“小于 $4$”
的次数 $N\sim\mathrm{Bin}(3,2/3)$，故
$$P(N\ge2)=3\cdot\left(\frac23\right)^2\cdot\frac13
+\left(\frac23\right)^3
=\frac{20}{27}.$$
故正确选项为 (A)。
-/

/-- 选择题 1-4：$X\sim U(2,5)$ 的三次独立观测中至少两次小于 $4$
的概率为 $20/27$。 -/
abbrev p1_4_stmt : Prop :=
  IsProbabilityMeasure uniform25_14 ∧
  IsProbabilityMeasure sample3_14 ∧
  uniform25_14.real (Set.Iio (4 : ℝ)) = 2 / 3 ∧
  sample3_14.real {x : Fin 3 → ℝ | 2 ≤ countLess4_14 x} = 20 / 27

end

end awesome_exams.ma212.midterm.y2022_fall.p1_4
