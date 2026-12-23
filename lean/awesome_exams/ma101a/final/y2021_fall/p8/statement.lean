module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p8

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 8 题（无穷多个根的聚点）

原题面：设函数 $f$ 在区间 $[a,b]$ 上有定义，且满足方程 $f(x)=0$ 有无穷多个根。
证明存在 $x_0\in[a,b]$ 使得对于任意的 $\delta>0$，方程 $f(x)=0$ 在区间
$(x_0-\delta,x_0+\delta)\cap(a,b)$ 上有无穷多个根。（注：早期识别稿曾作 $x_0\in(a,b)$，已校订为 $x_0\in[a,b]$。）

形式化说明：原题结论“$x_0\in(a,b)$”按字面为假。反例：在 $[0,1]$ 上令
$f(x)=0$ 当且仅当 $x=1/n$（$n\ge1$）（其余点取非零值），则根集无限，
但其唯一聚点是端点 $0$，不存在 $x_0\in(0,1)$ 使任意 $δ$-邻域内都有无穷多个根。

因此本题形式化为 Bolzano–Weierstrass 定理给出的正确版本：若根集
$S=\{x\in[a,b]:f(x)=0\}$ 无限，则存在聚点 $x_0\in[a,b]$，使得对任意 $\delta>0$，
$S\cap(x_0-\delta,x_0+\delta)\cap(a,b)$ 仍为无限集。
这里 $f$ 取 `f : ℝ → ℝ`（全实轴上的函数），但只使用其在 $[a,b]$ 上的限制；
并显式假设 `a < b`。原题中“在 $[a,b]$ 上有定义”对结论只通过根集 $S\subseteq[a,b]$
起作用。
-/

/-- 第 8 题（修正版）：$[a,b]$ 上零点的无限集必有聚点 $x_0\in[a,b]$，
且在每个 $\delta$-邻域与 $(a,b)$ 的交中仍有无穷多个零点。 -/
abbrev p8_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a < b →
    Set.Infinite {x : ℝ | x ∈ Set.Icc a b ∧ f x = 0} →
    ∃ x0 ∈ Set.Icc a b, ∀ δ : ℝ, 0 < δ →
      Set.Infinite ({x : ℝ | x ∈ Set.Icc a b ∧ f x = 0} ∩
        Set.Ioo (x0 - δ) (x0 + δ) ∩ Set.Ioo a b)

end

end awesome_exams.ma101a.final.y2021_fall.p8
