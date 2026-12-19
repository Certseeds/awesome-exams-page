module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 7 题（计算题）

原题面：写出 $f(x)=\sqrt[3]{2-\cos x}$ 的 Maclaurin 展开式到 $x^4$。

展开式为
$$
\sqrt[3]{2-\cos x}=1+\frac{x^2}{6}-\frac{x^4}{24}+o(x^4).
$$

形式化约定：
- $\sqrt[3]{2-\cos x}$ 写为 `Real.rpow (2 - Real.cos x) (1 / 3 : ℝ)`；
- “展开到 $x^4$ 且余项为 $o(x^4)$” 写成 Peano 余项极限
  `Tendsto (fun x => (f x - P x) / x ^ 4) (𝓝 0) (𝓝 0)`，其中
  $P(x)=1+\frac{x^2}{6}-\frac{x^4}{24}$；
- 注意在 $x=0$ 处分母为 $0$，Lean 约定 $0/0=0$，与极限目标 $0$ 相容，
  故使用 `𝓝 0`。
-/

/-- 第 7 题：$\sqrt[3]{2-\cos x}=1+\frac{x^2}{6}-\frac{x^4}{24}+o(x^4)$。 -/
abbrev p7_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (Real.rpow (2 - Real.cos x) (1 / 3 : ℝ) - (1 + x ^ 2 / 6 - x ^ 4 / 24)) / x ^ 4)
    (𝓝 0) (𝓝 0)

end

end awesome_exams.ma101a.final.y2020_fall.p7
