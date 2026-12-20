module

public import awesome_exams.ma117.final.y2023_fall.p2_2.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-2

原题面：若
$$f(t)=\lim_{x\to+\infty}t\left(1+\frac1x\right)^{3tx},$$
则 $f'(1)=\underline{\quad\quad\quad}$。

答案：$4e^3$（即 $4e^3=4\,\mathrm{exp}(3)$）。

计算：对固定 $t$，由重要极限
$\lim_{x\to+\infty}\left(1+\frac1x\right)^x=e$，有
$$\left(1+\frac1x\right)^{3tx}
  =\left[\left(1+\frac1x\right)^x\right]^{3t}\to e^{3t},$$
故 $f(t)=t e^{3t}$。求导得
$$f'(t)=e^{3t}+3t e^{3t}=(1+3t)e^{3t},$$
于是 $f'(1)=4e^3$。

形式化约定：
- 极限值函数定义在 `defs.lean` 的 `f2_2 t = t * Real.exp (3 * t)`；
- 命题包含两部分：
  1. 对每个 $t\in\mathbb R$，极限
     `t * (1 + 1/x)^{3*t*x}`（$x\to+\infty$）等于 `f2_2 t`；
  2. `f2_2` 在 $t=1$ 处可导且导数为 $4e^3$；
- 实幂用 `Real.rpow` 表示（在 $x\to+\infty$ 时底数 $1+1/x$ 最终为正）。
-/

/-- 第 2-2 题：$f(t)=te^{3t}$ 且 $f'(1)=4e^3$。 -/
abbrev p2_2_stmt : Prop :=
  (∀ t : ℝ,
      Tendsto (fun x : ℝ => t * Real.rpow (1 + 1 / x) (3 * t * x))
        atTop (𝓝 (f2_2 t))) ∧
    HasDerivAt f2_2 (4 * Real.exp 3) 1

end

end awesome_exams.ma117.final.y2023_fall.p2_2
