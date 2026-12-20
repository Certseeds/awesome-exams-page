module

public import awesome_exams.ma117.final.y2018_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2018 秋 期末 第六题（极限计算）

原题面：Evaluate the following limits:
- (1) $\displaystyle\lim_{x\to1}\frac{x-\sin x}{1-\sec x}$；
- (2) $\displaystyle\lim_{x\to1}x^{\frac{x}{1-x}}$。

题面两小问的极限过程均字面写作 $x\to1$（参考答案也按 $x\to1$ 处理）；
以下按题面字面口径形式化，并在各小题中说明取值。

6(1)：按字面 $x\to1$。当 $x\to1$ 时 $\cos1\ne0$ 且
$1-\sec1=1-1/\cos1\ne0$，分子分母在 $x=1$ 处均连续且分母非零，
故直接代入得
$$\lim_{x\to1}\frac{x-\sin x}{1-\sec x}
  =\frac{1-\sin1}{1-\sec1}
  =\frac{1-\sin1}{1-1/\cos1}.$$
（注：若题面原意为 $x\to0$，则极限为 $0$；但题面与参考答案均按 $x\to1$
处理，这里取字面口径。）

6(2)：按字面 $x\to1$。取对数，
$$\ln\!\left(x^{\frac{x}{1-x}}\right)
  =\frac{x\ln x}{1-x}.$$
由 $\ln x=\ln(1-(1-x))=-(1-x)+O((1-x)^2)$，当 $x\to1$ 时
$\frac{x\ln x}{1-x}\to-1$，故
$$\lim_{x\to1}x^{\frac{x}{1-x}}=e^{-1}.$$
在 $x=1$ 处 Lean 的实幂取值约定不适用，故必须用去心邻域。

形式化约定：

- 两题均使用 `𝓝[≠] 1` 表达字面极限过程 $x\to1$；
- 函数 $g_1,g_2$ 定义在 `defs.lean` 中；
- 命题 (1) 直接断言极限值为 $\dfrac{1-\sin1}{1-1/\cos1}$；
- 命题 (2) 直接断言极限值为 `Real.exp (-1)`。
-/

/-- 6(1)：按题面字面 $x\to1$，$\displaystyle\lim_{x\to1}\frac{x-\sin x}{1-\sec x}
=\frac{1-\sin1}{1-1/\cos1}$。 -/
abbrev p6_1_stmt : Prop :=
  Tendsto g1 (𝓝[≠] 1) (𝓝 ((1 - Real.sin 1) / (1 - 1 / Real.cos 1)))

/-- 6(2)：按题面字面 $x\to1$，$\displaystyle\lim_{x\to1}x^{\frac{x}{1-x}}=e^{-1}$。 -/
abbrev p6_2_stmt : Prop :=
  Tendsto g2 (𝓝[≠] 1) (𝓝 (Real.exp (-1)))

/-- 第六题：两个小题的极限结论同时成立。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma117.final.y2018_fall.p6
