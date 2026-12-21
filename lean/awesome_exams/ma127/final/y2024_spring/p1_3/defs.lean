module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_3

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-3 的给定对象

题面：若 $f(x,y)$ 在 $(0,0)$ 可微且 $\nabla f(0,0)=2i+j$，
则下列哪个值不可能成为 $f$ 在 $(0,0)$ 的某个方向导数？

这里按一元切片定义方向导数
$D_u f(p)=\left.\frac{d}{dt}\right|_{t=0} f(p+t u)$，
方向取单位向量（$u_1^2+u_2^2=1$）。`IsPossibleValue13 c` 表示
存在某个在 $(0,0)$ 可微、两偏导为 $2$ 与 $1$ 的函数 $f$
以及单位方向 $u$，使 $D_u f(0,0)=c$。
-/

/-- 在点 $p$ 沿向量 $v$ 的方向导数
$\left.\frac{d}{dt}\right|_{t=0} f(p+t v)$。 -/
noncomputable def dirDeriv13 (f : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (p.1 + t * v.1, p.2 + t * v.2)) 0

/-- 偏导数 $f_x(p)$（第一变元切片求导）。 -/
noncomputable def partialX13 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$（第二变元切片求导）。 -/
noncomputable def partialY13 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y)) p.2

/-- 单位方向 $u=(u_1,u_2)$，即 $u_1^2+u_2^2=1$。 -/
def IsUnitDir13 (u : ℝ × ℝ) : Prop :=
  u.1 ^ 2 + u.2 ^ 2 = 1

/-- 数值 $c$ 能成为某个在 $(0,0)$ 可微且 $\nabla f(0,0)=(2,1)$ 的
函数沿某单位方向的方向导数值。 -/
def IsPossibleValue13 (c : ℝ) : Prop :=
  ∃ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ),
    DifferentiableAt ℝ f ((0 : ℝ), (0 : ℝ)) ∧
      partialX13 f ((0 : ℝ), (0 : ℝ)) = 2 ∧
      partialY13 f ((0 : ℝ), (0 : ℝ)) = 1 ∧
      IsUnitDir13 u ∧
      dirDeriv13 f ((0 : ℝ), (0 : ℝ)) u = c

end

end awesome_exams.ma127.final.y2024_spring.p1_3
