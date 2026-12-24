module

public import awesome_exams.ma212.final.y2021_fall.p3_2.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_2

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-2

原题面：离散型随机变量 $X$ 的频率函数为

| $x$ | $a$ | $1$ | $4$ |
| :---: | :---: | :---: | :---: |
| $p$ | $a$ | $\frac14$ | $b$ |

且已知 $E(X)=\frac32$。
a) 求常数 $a$ 和 $b$ 的值。
b) 设 $Y=2X+1$，求 $Y$ 的方差 $D(Y)$。

独立核算与答案：
a) 由 $a+b+\frac14=1$ 与 $a^2+\frac14+4b=\frac32$ 解得
$(2a-1)(2a-7)=0$，结合 $b=\frac34-a\ge0$ 得
$a=\frac12$，$b=\frac14$。
b) $E(X^2)=\frac{35}{8}$，$D(X)=\frac{35}{8}-\frac94=\frac{17}{8}$，
故 $D(Y)=4D(X)=\frac{17}{2}$。
-/

/-- 3-2(a) 题：由概率和为 1 与 $E(X)=\frac32$ 确定
$a=\frac12$、$b=\frac14$。 -/
abbrev p3_2_1_stmt : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a + (1 : ℝ) / 4 + b = 1 →
    (∫ x : ℝ, x ∂(probMeasure32 a b) = (3 : ℝ) / 2) →
    a = (1 : ℝ) / 2 ∧ b = (1 : ℝ) / 4

/-- 3-2(b) 题：在上述条件下 $Y=2X+1$ 的方差为 $\frac{17}{2}$。 -/
abbrev p3_2_2_stmt : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a + (1 : ℝ) / 4 + b = 1 →
    (∫ x : ℝ, x ∂(probMeasure32 a b) = (3 : ℝ) / 2) →
    ProbabilityTheory.variance (fun x : ℝ => 2 * x + 1) (probMeasure32 a b) =
      (17 : ℝ) / 2

/-- 第 3-2 题：(a)、(b) 两问的合取。 -/
abbrev p3_2_stmt : Prop :=
  p3_2_1_stmt ∧ p3_2_2_stmt

end

end awesome_exams.ma212.final.y2021_fall.p3_2
