module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2015 秋 期末 填空题 2-2

原题面：
$$\lim_{x\to 0}(\cos x)^{\cot^2 x}=\underline{\quad\quad\quad}.$$

答案：$e^{-1/2}=\dfrac{1}{\sqrt{e}}$。

计算：取对数，
$$\cot^2 x\ln(\cos x)
  =\frac{\cos^2 x}{\sin^2 x}\ln(\cos x).$$
由 $\ln(\cos x)\sim\cos x-1\sim-\dfrac{x^2}{2}$、$\sin^2 x\sim x^2$ 与
$\cos^2 x\to1$，得
$$\cot^2 x\ln(\cos x)\longrightarrow-\frac12,$$
故原极限为 $e^{-1/2}$。

形式化约定：
- $x\to0$ 用去心邻域 `𝓝[≠] 0`；因为在 $x=0$ 处 $\cot^2 x$ 无定义（Lean 中
  除以 $0$ 约定为 $0$，会给出无关的取值）；
- 实幂函数 $( \cos x )^{\cot^2 x}$ 用 `Real.rpow (Real.cos x) (Real.cot x ^ 2)` 编码；
- 命题直接断言极限值为 `Real.exp (-1 / 2)`。
-/

/-- 第 2-2 题：$\displaystyle\lim_{x\to0}(\cos x)^{\cot^2 x}=e^{-1/2}$。 -/
abbrev p2_2_stmt : Prop :=
  Tendsto
    (fun x : ℝ => Real.rpow (Real.cos x) (Real.cot x ^ 2))
    (𝓝[≠] 0) (𝓝 (Real.exp (-1 / 2)))

end

end awesome_exams.ma117.final.y2015_fall.p2_2
