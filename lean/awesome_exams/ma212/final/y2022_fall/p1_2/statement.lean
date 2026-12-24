module

public import awesome_exams.ma212.final.y2022_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-2

原题面：假设 $Z\sim N(0,1)$。则 $E(1+Z+Z^2+Z^3)$ 的值为（ ）。
- (A) $0$
- (B) $1$
- (C) $2$
- (D) $3$

独立计算与答案：$E[1]=1$，$E[Z]=0$，$E[Z^2]=1$，$E[Z^3]=0$，
所以 $E(1+Z+Z^2+Z^3)=2$，正确选项为 **(C)**。

形式化约定：命题断言标准正态随机变量下该四阶多项式的期望等于 $2$。
-/

/-- 选择题 1-2（正确选项 C）：
对 $Z\sim N(0,1)$，有 $\mathbb E(1+Z+Z^2+Z^3)=2$。 -/
abbrev p1_2_stmt : Prop :=
  ∫ z : ℝ, ((1 : ℝ) + z + z ^ 2 + z ^ 3) ∂standardNormal = 2

end

end awesome_exams.ma212.final.y2022_fall.p1_2
