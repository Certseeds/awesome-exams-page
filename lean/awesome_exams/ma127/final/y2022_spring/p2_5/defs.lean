module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-5 的给定对象

题面：求曲线积分
$$\int_C yze^{xz}\,dx+e^{xz}\,dy+xye^{xz}\,dz,$$
其中 $C$ 是从 $(2,1,0)$ 到 $(0,4,5)$ 的路径。

这里 `P3` 表示 $\mathbb R^3$，`vecF25` 是被积向量场，
`lineIntegral25 γ a b` 是沿参数化路径 $\gamma:[a,b]\to\mathbb R^3$ 的第二型曲线积分
$\int_a^b \mathbf F(\gamma(t))\cdot\gamma'(t)\,dt$。
题面要求对任意从起点到终点的路径求值；为规避分段光滑的技术细节，
命题中把“路径”取为全局 $C^1$ 参数曲线（不改变保守场积分值）。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 2-5 题的向量场
$\mathbf F(x,y,z)=(yz e^{xz},\,e^{xz},\,xy e^{xz})$。 -/
noncomputable def vecF25 (p : P3) : P3 :=
  ![p 1 * p 2 * Real.exp (p 0 * p 2),
    Real.exp (p 0 * p 2),
    p 0 * p 1 * Real.exp (p 0 * p 2)]

/-- 沿参数化路径 $\gamma$ 从参数 $a$ 到 $b$ 的第二型曲线积分。 -/
noncomputable def lineIntegral25 (γ : ℝ → P3) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    dot3 (vecF25 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)

/-- 路径起点 $(2,1,0)$。 -/
def start25 : P3 :=
  ![2, 1, 0]

/-- 路径终点 $(0,4,5)$。 -/
def end25 : P3 :=
  ![0, 4, 5]

end

end awesome_exams.ma127.final.y2022_spring.p2_5
