module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p9

@[expose] public section

/-!
# MA127 2023 秋 期末 第九题的给定对象

题面：求向量场
$$\mathbf F=e^{y+2z}(\mathbf i+x\,\mathbf j+2x\,\mathbf k)$$
沿曲面 $x^2+2y^2+3z^2=3$ 与平面 $x+y+z=0$ 的交线，
从点 $A(1,-1,0)$ 到点 $B(-1,1,0)$ 的曲线所做的功。

用 `Fin 3 → ℝ` 的坐标 `0,1,2` 表示 $(x,y,z)$。
`curve9` 给出交线上从 $A$ 到 $B$ 的一条显式光滑参数曲线：
$$\gamma(t)=\Bigl(\cos t+\frac{2}{\sqrt{11}}\sin t,\
 -\cos t+\frac{1}{\sqrt{11}}\sin t,\
 -\frac{3}{\sqrt{11}}\sin t\Bigr),\qquad t\in[0,\pi].$$
直接验证可得 $\gamma(0)=A$、$\gamma(\pi)=B$，
且对任意 $t$ 有
$x^2+2y^2+3z^2=3$、$x+y+z=0$。
`lineIntegral9` 按第二型曲线积分定义
$\int_a^b \mathbf F(\gamma(t))\cdot\gamma'(t)\,dt$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量标准内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 9 题的向量场
$\mathbf F=e^{y+2z}(1,x,2x)$。 -/
noncomputable def vecF9 (p : P3) : P3 :=
  ![Real.exp (p 1 + 2 * p 2),
    p 0 * Real.exp (p 1 + 2 * p 2),
    2 * p 0 * Real.exp (p 1 + 2 * p 2)]

/-- 函数对第 $i$ 个坐标的偏导数。 -/
noncomputable def partial9 (g : P3 → ℝ) (i : Fin 3) (p : P3) : ℝ :=
  deriv (fun t : ℝ => g (Function.update p i (p i + t))) 0

/-- $g$ 是 $\mathbf F$ 的势函数：$\nabla g=\mathbf F$。 -/
def IsPotential9 (g : P3 → ℝ) : Prop :=
  ∀ i : Fin 3, ∀ p : P3, partial9 g i p = vecF9 p i

/-- 势函数 $\varphi(x,y,z)=xe^{y+2z}$。 -/
noncomputable def phi9 (p : P3) : ℝ :=
  p 0 * Real.exp (p 1 + 2 * p 2)

/-- 起点 $A=(1,-1,0)$。 -/
def start9 : P3 :=
  ![1, -1, 0]

/-- 终点 $B=(-1,1,0)$。 -/
def end9 : P3 :=
  ![-1, 1, 0]

/-- 交线上从 $A$ 到 $B$ 的一条显式参数曲线。 -/
noncomputable def curve9 (t : ℝ) : P3 :=
  ![Real.cos t + (2 / Real.sqrt 11) * Real.sin t,
    -Real.cos t + (1 / Real.sqrt 11) * Real.sin t,
    -(3 / Real.sqrt 11) * Real.sin t]

/-- 沿参数曲线 $\gamma$ 从参数 $a$ 到 $b$ 的第二型曲线积分
$\int_a^b \mathbf F(\gamma(t))\cdot\gamma'(t)\,dt$。 -/
noncomputable def lineIntegral9 (γ : ℝ → P3) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    dot3 (vecF9 (γ t))
      (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)

end

end awesome_exams.ma127.final.y2023_fall.p9
