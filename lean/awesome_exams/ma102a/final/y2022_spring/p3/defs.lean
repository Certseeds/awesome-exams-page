module

public import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p3

@[expose] public section

/-!
# MA102a 2022 春 期末 第 3 题的点集与拓扑概念

原题面：对以下 $\mathbb R^2$ 中的点集 $E$，求出其内部 $E^\circ$ 与闭包 $\bar E$，
并指出哪些是区域，哪些是闭区域（无需写出理由）：

- 3-1：$E=\{(x,y):\frac{x^2}{4}-1\le y\le2-x\}$；
- 3-2：$E=\{(x,y):x^2+y^2\ne1\}$；
- 3-3：$E=\{(x,y):0<x^2+y^2<1\}$；
- 3-4：$E=\{(x,y):xy=1\}$。

用复平面 $\mathbb C$ 表示 $\mathbb R^2$（$z=x+yi$），其中 `z.re` 为 $x$，
`z.im` 为 $y$。按中文数学分析教材的约定：
- **区域**指非空连通开集；
- **闭区域**指某个区域的闭包。
-/

/-- 点集是区域：非空开连通集。 -/
def IsRegion (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U

/-- 点集是闭区域：某个区域的闭包。 -/
def IsClosedRegion (E : Set ℂ) : Prop :=
  ∃ U : Set ℂ, IsRegion U ∧ E = closure U

/-- 3-1 的点集 $E=\{(x,y):x^2/4-1\le y\le2-x\}$。 -/
def E1 : Set ℂ :=
  {z : ℂ | z.re ^ 2 / 4 - 1 ≤ z.im ∧ z.im ≤ 2 - z.re}

/-- 3-1 的预期内部 $\{(x,y):x^2/4-1<y<2-x\}$。 -/
def E1Int : Set ℂ :=
  {z : ℂ | z.re ^ 2 / 4 - 1 < z.im ∧ z.im < 2 - z.re}

/-- 3-1 的预期闭包（与 $E_1$ 相同）。 -/
def E1Cl : Set ℂ :=
  {z : ℂ | z.re ^ 2 / 4 - 1 ≤ z.im ∧ z.im ≤ 2 - z.re}

/-- 3-2 的点集 $E=\{(x,y):x^2+y^2\ne1\}$。 -/
def E2 : Set ℂ :=
  {z : ℂ | z.re ^ 2 + z.im ^ 2 ≠ 1}

/-- 3-2 的预期内部（与 $E_2$ 相同）。 -/
def E2Int : Set ℂ :=
  {z : ℂ | z.re ^ 2 + z.im ^ 2 ≠ 1}

/-- 3-3 的点集 $E=\{(x,y):0<x^2+y^2<1\}$。 -/
def E3 : Set ℂ :=
  {z : ℂ | 0 < z.re ^ 2 + z.im ^ 2 ∧ z.re ^ 2 + z.im ^ 2 < 1}

/-- 3-3 的预期内部（与 $E_3$ 相同）。 -/
def E3Int : Set ℂ :=
  {z : ℂ | 0 < z.re ^ 2 + z.im ^ 2 ∧ z.re ^ 2 + z.im ^ 2 < 1}

/-- 3-3 的预期闭包 $\{x^2+y^2\le1\}$。 -/
def E3Cl : Set ℂ :=
  {z : ℂ | z.re ^ 2 + z.im ^ 2 ≤ 1}

/-- 3-4 的点集 $E=\{(x,y):xy=1\}$。 -/
def E4 : Set ℂ :=
  {z : ℂ | z.re * z.im = 1}

/-- 3-4 的预期闭包（与 $E_4$ 相同）。 -/
def E4Cl : Set ℂ :=
  {z : ℂ | z.re * z.im = 1}

end

end awesome_exams.ma102a.final.y2022_spring.p3
