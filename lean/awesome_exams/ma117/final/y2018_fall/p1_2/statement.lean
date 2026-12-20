module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p1_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2018 秋 期末 判断题 1-2

原题面：If $f(x)>1$ for all $x$ and $\lim_{x\to0} f(x)$ exists, then
$\lim_{x\to0} f(x)>1$.

答案：**错**。存在性不能把严格不等式 $\lim_{x\to0}f(x)\ge 1$ 加强为
$\lim_{x\to0}f(x)>1$。反例：
$$f(x)=\begin{cases}1+e^{-1/x^2},&x\ne0,\\ 2,&x=0.\end{cases}$$
对一切 $x$ 有 $f(x)>1$，且 $\lim_{x\to0}f(x)=1$，并不大于 $1$。

形式化约定：

- $x\to0$ 的极限按数学分析含义使用去心邻域 `𝓝[≠] 0`；
- “$\lim_{x\to0}f(x)$ 存在”编码为存在有限实数 $L$ 使
  `Tendsto f (𝓝[≠] 0) (𝓝 L)`；
- “$\lim_{x\to0}f(x)>1$”编码为 `∃ L, Tendsto f (𝓝[≠] 0) (𝓝 L) ∧ 1 < L`；
- 命题取原全称断言的否定。
-/

/-- 第 1-2 题（判断为错）：断言“$f(x)>1$ 恒成立且 $\lim_{x\to0}f(x)$
存在则其极限值必大于 $1$”的否定。 -/
abbrev p1_2_stmt : Prop :=
  ¬ (∀ f : ℝ → ℝ,
      (∀ x : ℝ, 1 < f x) →
      (∃ L : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 L)) →
      ∃ L : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 L) ∧ 1 < L)

end

end awesome_exams.ma117.final.y2018_fall.p1_2
