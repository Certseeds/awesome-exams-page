module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 3 题（求极限）

原题面（三、求下列极限）：

- a) $\lim_{x\to0}\frac{2\ln(1+x)-2\sin x+x^2}{\sin^3 x}$；
- b) $\lim_{x\to0}\frac{6\sqrt[3]{1+x^2}-6\cos x-5x^2}{\ln(1+x^4)}$。

形式化约定：
- 两个极限均使用 `Filter.Tendsto`，由于 $x=0$ 时分母为 $0$，用去心邻域 `𝓝[≠] 0`；
- 立方根 $\sqrt[3]{1+x^2}$ 用实数幂 `Real.rpow (1 + x ^ 2) (1 / 3)` 表示
  （底数 $1+x^2>0$）；
- 3-a 的极限值为 $1$；3-b 的极限值为 $-\frac{11}{12}$。
-/

/-- 3-a：$\lim_{x\to0}\frac{2\ln(1+x)-2\sin x+x^2}{\sin^3 x}=1$。 -/
abbrev p3_a_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (2 * Real.log (1 + x) - 2 * Real.sin x + x ^ 2) / Real.sin x ^ 3)
    (𝓝[≠] 0) (𝓝 1)

/-- 3-b：$\lim_{x\to0}\frac{6\sqrt[3]{1+x^2}-6\cos x-5x^2}{\ln(1+x^4)}=-\frac{11}{12}$。 -/
abbrev p3_b_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (6 * Real.rpow (1 + x ^ 2) (1 / 3) - 6 * Real.cos x - 5 * x ^ 2) /
        Real.log (1 + x ^ 4))
    (𝓝[≠] 0) (𝓝 (-11 / 12))

/-- 第 3 题：两个极限结论同时成立。 -/
abbrev p3_stmt : Prop :=
  p3_a_stmt ∧ p3_b_stmt

end

end awesome_exams.ma101a.final.y2021_fall.p3
