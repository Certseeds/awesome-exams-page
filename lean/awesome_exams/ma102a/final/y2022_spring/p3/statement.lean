module

public import awesome_exams.ma102a.final.y2022_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p3

@[expose] public section

/-!
# MA102a 2022 春 期末 第 3 题（本题满分 16 分）

原题面：对以下 $\mathbb R^2$ 中的点集 $E$，求出其内部 $E^\circ$ 与闭包 $\bar E$，
并指出哪些是区域，哪些是闭区域（无需写出理由）：

- 3-1：$E=\{(x,y):\frac{x^2}{4}-1\le y\le2-x\}$；
- 3-2：$E=\{(x,y):x^2+y^2\ne1\}$；
- 3-3：$E=\{(x,y):0<x^2+y^2<1\}$；
- 3-4：$E=\{(x,y):xy=1\}$。

形式化约定：

- 点集在复平面（即 $\mathbb R^2$）中用 `E1`～`E4` 定义（见 `defs.lean`）；
  `IsRegion` 表示非空开连通集，`IsClosedRegion` 表示某个区域的闭包。
- 3-1：$E^\circ=\{x^2/4-1<y<2-x\}$，$\bar E=\{(x,y):x^2/4-1\le y\le2-x\}$，
  是闭区域而非区域。
- 3-2：$E^\circ=E$，$\bar E=\mathbb R^2$，既不是区域也不是闭区域。
- 3-3：$E^\circ=E$，$\bar E=\{(x,y):x^2+y^2\le1\}$，是区域而非闭区域。
- 3-4：$E^\circ=\varnothing$，$\bar E=E$，既不是区域也不是闭区域。
- `p3_stmt` 为四个小题结论的合取。
-/

/-- 3-1：内部、闭包及区域类型判定。 -/
abbrev p3_1_stmt : Prop :=
  interior E1 = E1Int ∧ closure E1 = E1Cl ∧
    IsClosedRegion E1 ∧ ¬ IsRegion E1

/-- 3-2：内部、闭包及区域类型判定。 -/
abbrev p3_2_stmt : Prop :=
  interior E2 = E2Int ∧ closure E2 = Set.univ ∧
    ¬ IsRegion E2 ∧ ¬ IsClosedRegion E2

/-- 3-3：内部、闭包及区域类型判定。 -/
abbrev p3_3_stmt : Prop :=
  interior E3 = E3Int ∧ closure E3 = E3Cl ∧
    IsRegion E3 ∧ ¬ IsClosedRegion E3

/-- 3-4：内部、闭包及区域类型判定。 -/
abbrev p3_4_stmt : Prop :=
  interior E4 = ∅ ∧ closure E4 = E4Cl ∧
    ¬ IsRegion E4 ∧ ¬ IsClosedRegion E4

/-- 第 3 题：四个小题的结论同时成立。 -/
abbrev p3_stmt : Prop :=
  p3_1_stmt ∧ p3_2_stmt ∧ p3_3_stmt ∧ p3_4_stmt

end

end awesome_exams.ma102a.final.y2022_spring.p3
