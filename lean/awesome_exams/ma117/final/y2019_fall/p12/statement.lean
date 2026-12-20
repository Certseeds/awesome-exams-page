module

public import awesome_exams.ma117.final.y2019_fall.p12.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p12

open Filter
open scoped Topology

@[expose] public section

/-!
# 第 12 题（函数方程）

题面：$g$ 在包含原点的开区间上可微，满足
(i) $g(x+y)=\frac{g(x)+g(y)}{1-g(x)g(y)}$，
(ii) $\lim_{h\to0}g(h)=0$，
(iii) $\lim_{h\to0}\frac{g(h)}{h}=1$。求 $g(x)$。
结论为在定义域上 $g(x)=\tan x$。
-/

/-- 第 12 题命题：设 `I` 为包含原点的开凸集（开区间），
$g$ 在 `I` 上可微，满足题设函数方程、$h\to0$ 的极限条件，
则对所有 $x\in I$ 有 $g(x)=\tan x$。 -/
abbrev p12_stmt : Prop :=
  ∀ (I : Set ℝ) (g : ℝ → ℝ),
    IsOpen I → (0 : ℝ) ∈ I → Convex ℝ I →
    DifferentiableOn ℝ g I →
    FunctionalEquationOn g I →
    Tendsto g (𝓝[≠] 0) (𝓝 0) →
    Tendsto (fun h : ℝ => g h / h) (𝓝[≠] 0) (𝓝 1) →
    ∀ x ∈ I, g x = Real.tan x

end

end awesome_exams.ma117.final.y2019_fall.p12
