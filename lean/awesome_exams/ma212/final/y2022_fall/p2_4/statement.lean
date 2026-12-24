module

public import awesome_exams.ma212.final.y2022_fall.p2_4.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-4

原题面：设随机变量 $X$ 的频率函数为
$P\{X=-2\}=\frac12,\ P\{X=1\}=a,\ P\{X=3\}=b$，且 $E[X]=0$，
则 $D[X]=\underline{\quad\quad\quad}$。

独立计算与答案：由 $a+b=1/2$ 与 $a+3b=1$ 得 $b=1/4,\ a=1/4$；
$E[X^2]=4\cdot\frac12+1\cdot\frac14+9\cdot\frac14=\frac92$，
结合 $E[X]=0$ 得 $D[X]=\dfrac92$。

形式化约定：命题断言对满足概率归一化与 $E[X]=0$ 的参数 $a,b$，
该分布的方差为 $9/2$。
-/

/-- 填空题 2-4：满足 $E[X]=0$ 时 $D[X]=9/2$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    law24 a b Set.univ = 1 →
    (∫ x : ℝ, x ∂(law24 a b)) = 0 →
    ProbabilityTheory.variance (fun x : ℝ => x) (law24 a b) = 9 / 2

end

end awesome_exams.ma212.final.y2022_fall.p2_4
