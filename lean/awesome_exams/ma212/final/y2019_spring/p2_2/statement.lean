module

public import awesome_exams.ma212.final.y2019_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 填空题 2-2

原题面：设样本 $X_1,X_2,\cdots,X_n$ 为来自总体 $X\sim N(0,1^2)$
的独立样本，则 $\sum_{i=1}^n X_i^2$ 服从
$\underline{\quad\quad\quad}$ 分布，其期望为
$\underline{\quad\quad\quad}$。

独立计算与答案：**$\chi^2(n)$ 分布；期望为 $n$**。

标准正态随机变量 $X_i\sim N(0,1)$ 的平方 $X_i^2\sim\chi^2(1)$，
且各 $X_i^2$ 相互独立；独立 $\chi^2$ 变量之和自由度相加
（Gamma 分布形状参数可加），故
$$\sum_{i=1}^n X_i^2\sim\chi^2(n).$$
又 $E(X_i^2)=D(X_i)+(E X_i)^2=1$，由期望线性性
$$E\left(\sum_{i=1}^n X_i^2\right)=\sum_{i=1}^n E(X_i^2)=n.$$
（也可由 $\chi^2(n)$ 的期望等于其自由度 $n$ 得到。）

形式化命题 `p2_2_stmt`：对任意 $n\ge1$，平方和的推前分布等于
`chiSquareMeasure n`，且在样本联合分布下其积分（期望）等于 `n`。
-/

/-- 第 2-2 题：$\sum_{i=1}^n X_i^2\sim\chi^2(n)$ 且期望为 $n$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ (n : ℕ), 0 < n →
    (Measure.map (sumSquares n) (sampleLaw02 n) = chiSquareMeasure n) ∧
    (∫ ω, sumSquares n ω ∂(sampleLaw02 n) = (n : ℝ))

end

end awesome_exams.ma212.final.y2019_spring.p2_2
