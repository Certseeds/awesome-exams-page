module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LocalExtr

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p1_3

@[expose] public section

/-!
# MA127 2019 春 期末 判断题 1-3

原题面：若函数 $f(x,y)$ 有两个局部极大值点，则 $f$ 必有局部极小值点。

答案：**错**。反例：
$$f(x,y)=-(x^2-1)^2-y^2.$$
在 $(1,0)$ 与 $(-1,0)$ 处 $f=0$ 且为（严格）局部极大值；
在 $(0,0)$ 处 $f=-1$，沿 $y$ 方向减小、沿 $x$ 方向增大，是鞍点而非局部极小值；
其余点均非极值点（函数沿 $x$ 或 $y$ 方向可继续增大/减小）。故不存在局部极小值点。

形式化约定：
- 局部极大/极小值采用 Mathlib 的 `IsLocalMax` / `IsLocalMin`（邻域内的非严格极值）；
- “有两个局部极大值点”编码为存在两个不同点 `p ≠ q` 均为 `IsLocalMax f`；
- 命题取原全称陈述的否定。
-/

/-- 第 1-3 题（判断为假）：断言“有两个局部极大值点则必有局部极小值点”
的否定。 -/
abbrev p1_3_stmt : Prop :=
  ¬ (∀ f : ℝ × ℝ → ℝ,
      (∃ p q : ℝ × ℝ, p ≠ q ∧ IsLocalMax f p ∧ IsLocalMax f q) →
      (∃ r : ℝ × ℝ, IsLocalMin f r))

end

end awesome_exams.ma127.final.y2019_spring.p1_3
