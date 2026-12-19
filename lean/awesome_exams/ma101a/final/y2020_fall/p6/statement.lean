module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 6 题（证明题）

原题面：$f(0)=0$，$f'(0)$ 存在，求证
$\lim_{x\to0^+}x^{f(x)}=1$。

形式化约定：
- 设 $f : \mathbb{R}\to\mathbb{R}$，前提写成 `f 0 = 0` 与 `DifferentiableAt ℝ f 0`
  （即 $f'(0)$ 存在）；
- 右极限 $x\to0^+$ 使用 `𝓝[>] 0`；
- 实指数幂用 `Real.rpow x (f x)`；
- 结论写成 `Tendsto (fun x => Real.rpow x (f x)) (𝓝[>] 0) (𝓝 1)`。
-/

/-- 第 6 题：若 $f(0)=0$ 且 $f$ 在 $0$ 处可导，则
$\lim_{x\to0^+}x^{f(x)}=1$。 -/
abbrev p6_stmt : Prop :=
  ∀ (f : ℝ → ℝ), f 0 = 0 → DifferentiableAt ℝ f 0 →
    Tendsto (fun x : ℝ => Real.rpow x (f x)) (𝓝[>] (0 : ℝ)) (𝓝 1)

end

end awesome_exams.ma101a.final.y2020_fall.p6
