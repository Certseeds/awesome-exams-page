module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_5

@[expose] public section

open Filter
open scoped Topology

/-!
# MA117 2019 秋 期末 第 1(5) 题

题面：设 $f(a)=g(a)=0$，$f,g$ 在包含 $a$ 的开区间 $I$ 上可微，
且在 $I$ 上当 $x\ne a$ 时 $g'(x)\ne0$。若
$\lim_{x\to a}\frac{f'(x)}{g'(x)}$ 不存在，则
$\lim_{x\to a}\frac{f(x)}{g(x)}$ 也不存在。

该命题为**假**（洛必达法则的逆命题不成立）。反例：
$a=0$，$I=\mathbb{R}$，$g(x)=x$，
$$f(x)=\begin{cases}x^2\sin\frac1x,&x\ne0\\0,&x=0.\end{cases}$$
此时 $f'(x)=2x\sin(1/x)-\cos(1/x)$（$x\ne0$），$f'(0)=0$，$g'(x)=1$，
故 $f'(x)/g'(x)=2x\sin(1/x)-\cos(1/x)$ 在 $x\to0$ 时极限不存在；
但 $f(x)/g(x)=x\sin(1/x)\to0$ 存在。这里把“极限存在”用
`∃ L, Tendsto ... (𝓝[≠] a) (𝓝 L)` 表示，分母非零条件按删心邻域极限处理。
-/

/-- 第 1(5) 题所述“洛必达法则逆命题”的全称陈述。 -/
def lhopitalConverseStatement : Prop :=
  ∀ (I : Set ℝ) (a : ℝ) (f g : ℝ → ℝ),
    IsOpen I → Convex ℝ I → a ∈ I →
    f a = 0 → g a = 0 →
    DifferentiableOn ℝ f I → DifferentiableOn ℝ g I →
    (∀ x ∈ I, x ≠ a → deriv g x ≠ 0) →
    (¬ ∃ L : ℝ,
      Tendsto (fun x : ℝ => deriv f x / deriv g x) (𝓝[≠] a) (𝓝 L)) →
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => f x / g x) (𝓝[≠] a) (𝓝 L)

end

end awesome_exams.ma117.final.y2019_fall.p1_5
