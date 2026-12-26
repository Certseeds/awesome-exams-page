module

public import awesome_exams.ma102a.final.y2023_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p8

open MeasureTheory

@[expose] public section

/-!
# MA102a 2023 春 期末 第 8 题

原题面见 `defs.lean` 的说明。原卷在不等号方向（$\partial_y P \ge \partial_x Q$）与所求锐角结论之间存在
矛盾（按原方向只能得到钝角结论；圆盘上 $P=y,Q=0$ 为锐角结论的反例）；题面 Markdown 已修正为
$\partial_y P \le \partial_x Q$ 并加注说明。Lean 保留两个数学上正确的结论的合取：

- `p8_obtuse_stmt`：题面原不等式（$\partial_yP\ge\partial_xQ$ 且某点严格）
  推出存在边界点使 $F\cdot T<0$，即 $\theta>\frac\pi2$；
- `p8_acute_reversed_stmt`：不等式反向（$\partial_yP\le\partial_xQ$ 且某点严格）
  推出存在边界点使 $F\cdot T>0$，即 $\theta<\frac\pi2$。

其中 $T$ 为沿参数增加方向的边界切向量 `dom.tangent t`，区域 `dom : SmoothDiskDomain`
为由 $C^2$ 保定向微分同胚映射欧氏单位圆盘得到的二维光滑正则区域。所需 Green 公式由
`awesome_exams.ma102a.vector_calculus.green_theorem_smoothDiskDomain` 无条件给出，
不再依赖外部 `GreenData` 假设。
-/

/-- 原题面不等式下的数学正确结论：存在边界点使 $F\cdot T<0$（夹角为钝角）。 -/
abbrev p8_obtuse_stmt : Prop :=
  ∀ (dom : SmoothDiskDomain) (P Q : P2 → ℝ),
    ContDiff ℝ 1 P →
    ContDiff ℝ 1 Q →
    (∀ p ∈ dom.D, partialY P p ≥ partialX Q p) →
    (∃ p ∈ dom.D, partialY P p > partialX Q p) →
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      dot2 (vectorField P Q (dom.γ t)) (dom.tangent t) < 0

/-- 不等式反向（题面所求锐角结论的正确版本）：
存在边界点使 $F\cdot T>0$（夹角为锐角）。 -/
abbrev p8_acute_reversed_stmt : Prop :=
  ∀ (dom : SmoothDiskDomain) (P Q : P2 → ℝ),
    ContDiff ℝ 1 P →
    ContDiff ℝ 1 Q →
    (∀ p ∈ dom.D, partialY P p ≤ partialX Q p) →
    (∃ p ∈ dom.D, partialY P p < partialX Q p) →
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < dot2 (vectorField P Q (dom.γ t)) (dom.tangent t)

/-- 第 8 题（修正符号后的两个正确结论）。 -/
abbrev p8_stmt : Prop :=
  p8_obtuse_stmt ∧ p8_acute_reversed_stmt

end

end awesome_exams.ma102a.final.y2023_spring.p8
