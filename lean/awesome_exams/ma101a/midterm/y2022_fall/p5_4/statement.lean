module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 5-4 题（判断题）

原题面：设 $f(x)=g(x)\cdot h(x)$，$x\in(0,+\infty)$，这里 $g(x),h(x)$ 在
$(0,+\infty)$ 上一致连续，则 $f(x)$ 也在 $(0,+\infty)$ 上一致连续。

该判断为**假**。反例：取 $g(x)=h(x)=x$。二者均在 $(0,+\infty)$ 上一致连续
（$x$ 是 Lipschitz 常数为 $1$ 的函数，即 $|x-y|=|g(x)-g(y)|$），
但 $f(x)=g(x)h(x)=x^2$ 在 $(0,+\infty)$ 上不一致连续：
取 $x_n=n$、$y_n=n+1/n$，则 $|x_n-y_n|=1/n\to 0$，而
$|x_n^2-y_n^2|=2+1/n^2\to 2\ne 0$。

形式化约定：
- 函数为实值函数 `g h : ℝ → ℝ`；
- 区间 $(0,+\infty)$ 写作 `Set.Ioi (0 : ℝ)`；
- “一致连续” 写作 `UniformContinuousOn`；
- $f(x)=g(x)\cdot h(x)$ 写作 `fun x : ℝ => g x * h x`；
- 原全称断言 “若 $g,h$ 在 $(0,+\infty)$ 上一致连续，则 $g\cdot h$ 也在
  $(0,+\infty)$ 上一致连续” 的量词结构为
  `∀ (g h : ℝ → ℝ), UniformContinuousOn g (Set.Ioi 0) →
    UniformContinuousOn h (Set.Ioi 0) →
    UniformContinuousOn (fun x => g x * h x) (Set.Ioi 0)`；
  本题答案为“否”，故命题取该全称断言的否定 `¬ (...)`，
  它经典等价于存在反例（如 $g=h=\mathrm{id}$）。
-/

/-- 第 5-4 题（判断题，答案“错”）：原命题“$(0,+\infty)$ 上一致连续的两个函数之积
仍一致连续”**不成立**。 -/
abbrev p5_4_stmt : Prop :=
  ¬ (∀ (g h : ℝ → ℝ),
      UniformContinuousOn g (Set.Ioi (0 : ℝ)) →
      UniformContinuousOn h (Set.Ioi (0 : ℝ)) →
      UniformContinuousOn (fun x : ℝ => g x * h x) (Set.Ioi (0 : ℝ)))

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_4
