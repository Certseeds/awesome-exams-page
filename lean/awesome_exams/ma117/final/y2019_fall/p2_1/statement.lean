module

public import awesome_exams.ma117.final.y2019_fall.p2_1.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_1

@[expose] public section

/-!
# 第 2(1) 题（选择题，正确选项 A）

题面：$g$ 一一映射，$g(1)=3$，$g(3)=1$，$g'(1)=4$，$g'(3)=28$，
则 $(g^{-1})'(3)=1/4$（选项 A）。

形式化为：对任意单射 $g:\mathbb{R}\to\mathbb{R}$ 及其左逆 $h$
（$h(g(x))=x$），若 $g$ 在 $1,3$ 处分别有导数 $4,28$，且 $h$ 在 $3$ 处可微，
则 $h'(3)=1/4$。这由链式法则作用于 $h\circ g=\mathrm{id}$ 在 $x=1$ 处得到。

注意：原题未假定 `Continuous g`。若额外假定 $g$ 在 $\mathbb{R}$ 上连续且单射，
则 $g$ 必严格单调，从而与 $g(1)=3>1=g(3)$ 及 $g'(1)=4>0, g'(3)=28>0$ 矛盾；
不加连续性假设时，可构造分段（不连续）双射满足全部题设条件，故命题非空真。
-/

/-- 第 2(1) 题命题：反函数在 $3$ 处的导数为 $1/4$（选项 A）。 -/
abbrev p2_1_stmt : Prop :=
  ∀ (g h : ℝ → ℝ),
    Function.Injective g →
    g 1 = 3 → g 3 = 1 →
    HasDerivAt g 4 1 → HasDerivAt g 28 3 →
    Function.LeftInverse h g →
    DifferentiableAt ℝ h 3 →
    deriv h 3 = 1 / 4

end

end awesome_exams.ma117.final.y2019_fall.p2_1
