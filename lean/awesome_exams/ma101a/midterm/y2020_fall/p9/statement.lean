module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p9

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 9 题（证明题：闭区间连续函数一致连续）

原题面：仅使用有限覆盖定理，证明闭区间上的连续函数必然一致连续。

形式化约定：
- `a b : ℝ`，`f : ℝ → ℝ`；
- “闭区间 `[a,b]` 上连续” 写成 `ContinuousOn f (Set.Icc a b)`；
- “在 `[a,b]` 上一致连续” 写成 `UniformContinuousOn f (Set.Icc a b)`；
- 命题为 `∀ a b f, ContinuousOn f (Icc a b) → UniformContinuousOn f (Icc a b)`；
  当 `a > b` 时 `Icc a b = ∅`、`a = b` 时为单点，`UniformContinuousOn` 均空洞成立，
  命题仍为真；不额外添加 `a < b` 前提（若添加也同真，但会缩小题面范围）。
- “仅使用有限覆盖定理” 是证明方法要求；形式化命题只表达结论。Mathlib 中
  `IsCompact.uniformContinuousOn_of_continuous`（`Topology.UniformSpace.HeineCantor`）
  正是 Heine–Cantor 定理，其证明即有限覆盖论证。
-/

/-- 第 9 题命题：闭区间上的连续函数必然一致连续（Heine–Cantor）。 -/
abbrev p9_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ),
    ContinuousOn f (Set.Icc a b) → UniformContinuousOn f (Set.Icc a b)

end

end awesome_exams.ma101a.midterm.y2020_fall.p9
