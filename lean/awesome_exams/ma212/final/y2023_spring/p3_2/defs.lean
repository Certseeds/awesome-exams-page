module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-2 的给定对象

题面给出的联合频率函数表（$X\in\{0,1\}$，$Y\in\{1,2,3\}$）：

| $X\backslash Y$ | 1 | 2 | 3 |
|---|---|---|---|
| 0 | 0.1 | 0.1 | 0.2 |
| 1 | 0.1 | 0.2 | 0.3 |

这里用 `Bool × Fin 3` 表示结果空间：第一坐标 `true/false` 对应 $X=1/0$，
第二坐标 `0,1,2` 对应 $Y=1,2,3$。`jointWeight32` 给出题表各点概率，
`jointMeasure32` 为对应的有限概率测度。`xVal32`、`yVal32`、`zVal32`
分别为 $X$、$Y$ 与 $Z=\max(X,Y)$，`margX32`、`margY32`、`margZ32`
为边际/变换后的频率函数，`IsIndependent32` 表示 $X,Y$ 相互独立。
-/

/-- 题给联合频率表的概率值：`b` 表示 $X=1$（`true`）或 $0$（`false`），
`j` 表示 $Y-1\in\{0,1,2\}$。 -/
noncomputable def table32 (b : Bool) (j : ℕ) : ℝ :=
  match b, j with
  | false, 0 => 1 / 10
  | false, 1 => 1 / 10
  | false, 2 => 2 / 10
  | true, 0 => 1 / 10
  | true, 1 => 2 / 10
  | true, 2 => 3 / 10
  | _, _ => 0

/-- 结果空间上各点的概率权重。 -/
noncomputable def jointWeight32 (ω : Bool × Fin 3) : ℝ :=
  table32 ω.1 ω.2.val

/-- 联合频率函数对应的有限测度。 -/
noncomputable def jointMeasure32 : Measure (Bool × Fin 3) :=
  ∑ ω : Bool × Fin 3, ENNReal.ofReal (jointWeight32 ω) • Measure.dirac ω

/-- 随机变量 $X$（取值为 $0$ 或 $1$）。 -/
def xVal32 (ω : Bool × Fin 3) : ℝ :=
  if ω.1 then 1 else 0

/-- 随机变量 $Y$（对应 `Fin 3` 的 $0,1,2$ 取 $1,2,3$）。 -/
def yVal32 (ω : Bool × Fin 3) : ℝ :=
  (ω.2.val : ℝ) + 1

/-- 随机变量 $Z=\max(X,Y)$。 -/
def zVal32 (ω : Bool × Fin 3) : ℝ :=
  max (xVal32 ω) (yVal32 ω)

/-- $X$ 的边际频率函数（参数 $k=0,1$）。 -/
noncomputable def margX32 (k : Fin 2) : ℝ :=
  jointMeasure32.real {ω : Bool × Fin 3 | xVal32 ω = (k.val : ℝ)}

/-- $Y$ 的边际频率函数（参数 $j=0,1,2$ 对应 $Y=1,2,3$）。 -/
noncomputable def margY32 (j : Fin 3) : ℝ :=
  jointMeasure32.real {ω : Bool × Fin 3 | yVal32 ω = (j.val : ℝ) + 1}

/-- 联合频率函数在 $(i,j)$ 的值（$i=0,1$；$j=0,1,2$ 对应 $Y=1,2,3$）。 -/
noncomputable def jointPoint32 (i : Fin 2) (j : Fin 3) : ℝ :=
  jointMeasure32.real
    {ω : Bool × Fin 3 |
      xVal32 ω = (i.val : ℝ) ∧ yVal32 ω = (j.val : ℝ) + 1}

/-- $X$ 与 $Y$ 相互独立：所有联合概率等于边际概率之积。 -/
def IsIndependent32 : Prop :=
  ∀ (i : Fin 2) (j : Fin 3), jointPoint32 i j = margX32 i * margY32 j

/-- $Z=\max(X,Y)$ 的频率函数（参数 $j=0,1,2$ 对应 $Z=1,2,3$）。 -/
noncomputable def margZ32 (j : Fin 3) : ℝ :=
  jointMeasure32.real {ω : Bool × Fin 3 | zVal32 ω = (j.val : ℝ) + 1}

end

end awesome_exams.ma212.final.y2023_spring.p3_2
