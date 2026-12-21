module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p6

@[expose] public section

/-!
# MA127 2023 春 期末 第六题的给定对象

题面：向量场
$\mathbf F=(y\sin z+2)\mathbf i+(x\sin z)\mathbf j+(xy\cos z)\mathbf k$
是保守场，求 $\mathbf F$ 的势函数，并计算从
$A(1,-2,\frac\pi3)$ 到 $B(2,1,\frac\pi4)$ 的光滑曲线 $C$ 上的曲线积分
$\int_C \mathbf F\cdot d\mathbf r$。

- `IsPotential6 g` 表示 $g$ 是 $\mathbf F$ 的势函数：对每个坐标方向 $i$，
  一元切片 $t\mapsto g(p+t e_i)$ 在 $0$ 处真正可导（`HasDerivAt`）
  且导数等于 $\mathbf F_i(p)$。使用 `HasDerivAt` 而非仅写 `deriv` 等式，
  可排除在不可微点利用 `deriv` 补零约定伪造势函数的可能；
- `lineIntegral6 γ a b` 为沿参数曲线 $\gamma|_{[a,b]}$ 的第二型曲线积分。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 三维向量内积。 -/
def dot3 (u v : P3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 第 6 题的向量场
$\mathbf F(x,y,z)=(y\sin z+2,\ x\sin z,\ xy\cos z)$。 -/
noncomputable def vecF6 (p : P3) : P3 :=
  ![p 1 * Real.sin (p 2) + 2,
    p 0 * Real.sin (p 2),
    p 0 * p 1 * Real.cos (p 2)]

/-- $g$ 是 $\mathbf F$ 的势函数：$\nabla g=\mathbf F$，
即每个坐标方向切片在对应点真正可导且偏导数等于 $\mathbf F$ 的相应分量。 -/
def IsPotential6 (g : P3 → ℝ) : Prop :=
  ∀ i : Fin 3, ∀ p : P3,
    HasDerivAt (fun t : ℝ => g (Function.update p i (p i + t))) (vecF6 p i) 0

/-- 势函数 $\varphi(x,y,z)=xy\sin z+2x$（取常数项为 $0$）。 -/
noncomputable def phi6 (p : P3) : ℝ :=
  p 0 * p 1 * Real.sin (p 2) + 2 * p 0

/-- 曲线起点 $A=(1,-2,\frac\pi3)$。 -/
noncomputable def start6 : P3 :=
  ![1, -2, Real.pi / 3]

/-- 曲线终点 $B=(2,1,\frac\pi4)$。 -/
noncomputable def end6 : P3 :=
  ![2, 1, Real.pi / 4]

/-- 沿参数曲线 $\gamma$ 从参数 $a$ 到 $b$ 的第二型曲线积分
$\int_a^b \mathbf F(\gamma(t))\cdot\gamma'(t)\,dt$。 -/
noncomputable def lineIntegral6 (γ : ℝ → P3) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    dot3 (vecF6 (γ t)) (fun i : Fin 3 => deriv (fun s : ℝ => γ s i) t)

end

end awesome_exams.ma127.final.y2023_spring.p6
