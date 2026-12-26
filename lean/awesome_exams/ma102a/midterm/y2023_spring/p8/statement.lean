module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded
public import awesome_exams.ma102a.midterm.y2023_spring.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p8

@[expose] public section

/-!
# MA102a 2023 春 期中 第八题

原题面：
设 $D_{1}, D_{2}$ 是 $\mathbb{R}^{n}$ 中区域，$D_{1} \cap D_{2} \neq \varnothing$。
判断以下命题是否正确，若是请证明，若否请举例：
- 8-1：$D_{1} \cup D_{2}$ 是区域；
- 8-2：$D_{1} \cap D_{2}$ 是区域；
- 8-3：$D_{1} \backslash \bar{D}_{2}$ 是区域。

参考答案判断：
- 8-1 正确：两非空连通开集之交非空，则并集为非空连通开集。
- 8-2 不正确：取 $D_{1} = \text{cutNegXAxis}$，$D_{2} = \text{cutPosXAxis}$，
  交集为去掉整个 $x$ 轴的平面 $\{p \mid p_1 \neq 0\}$，上下半平面分离不连通。
- 8-3 不正确：取 $D_{1} = \text{cutNegXAxis}$，$D_{2} = \text{rightHalfPlane}$，
  $\bar{D}_{2} = \{p \mid 0 \le p_0\}$，差集为 $\{p \mid p_0 < 0 \text{ 且 } p_1 \neq 0\}$，
  第二、三象限分离不连通。反例均在 $n = 2$（`Fin 2 → ℝ`）中给出。
-/

/-- 第 8-1 题（正确）：对任意维数 $n$ 与非空交的区域 $D_1, D_2$，
$D_1 \cup D_2$ 仍是区域。 -/
abbrev p8_1_stmt : Prop :=
  ∀ (n : ℕ) (D1 D2 : Set (Fin n → ℝ)),
    IsRegion D1 → IsRegion D2 → (D1 ∩ D2).Nonempty → IsRegion (D1 ∪ D2)

/-- 第 8-2 题（不正确）：存在 $\mathbb{R}^2$ 中的区域 $D_1, D_2$，
交集非空但 $D_1 \cap D_2$ 不是区域。 -/
abbrev p8_2_stmt : Prop :=
  ∃ D1 D2 : Set (Fin 2 → ℝ),
    IsRegion D1 ∧ IsRegion D2 ∧ (D1 ∩ D2).Nonempty ∧ ¬ IsRegion (D1 ∩ D2)

/-- 第 8-3 题（不正确）：存在 $\mathbb{R}^2$ 中的区域 $D_1, D_2$，
交集非空但 $D_1 \setminus \bar{D}_2$ 不是区域。 -/
abbrev p8_3_stmt : Prop :=
  ∃ D1 D2 : Set (Fin 2 → ℝ),
    IsRegion D1 ∧ IsRegion D2 ∧ (D1 ∩ D2).Nonempty ∧ ¬ IsRegion (D1 \ closure D2)

/-- 第八题总命题：8-1、8-2、8-3 判断结论的合取。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt ∧ p8_3_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring.p8
