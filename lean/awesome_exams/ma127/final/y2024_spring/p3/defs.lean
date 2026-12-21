module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2024 春 期末 第三题的给定对象

题面：由方程 $x-y+z+3=xz^2$ 确定的隐函数 $z(x,y)$，
求 $z_x$、$z_y$ 与 $z_{xy}$。

这里 `F3 x y z = x - y + z + 3 - x z^2` 为方程左端移项后的表达式。
在满足 $F_z=1-2xz\ne0$ 的点附近，由隐函数定理存在局部 $C^\infty$
解；`partialX3`、`partialY3` 用一元切片求导定义，`partialXY3` 为
$(z_x)_y$。
-/

/-- 隐式方程左端 $F(x,y,z)=x-y+z+3-xz^2$。 -/
def F3 (x y z : ℝ) : ℝ :=
  x - y + z + 3 - x * z ^ 2

/-- 隐函数 $z:\mathbb R^2\to\mathbb R$ 的第一偏导 $z_x$。 -/
noncomputable def partialX3 (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => z (s, p.2)) p.1

/-- 隐函数 $z:\mathbb R^2\to\mathbb R$ 的第二偏导 $z_y$。 -/
noncomputable def partialY3 (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => z (p.1, s)) p.2

/-- 混合偏导 $z_{xy}=(z_x)_y$。 -/
noncomputable def partialXY3 (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => partialX3 z (p.1, s)) p.2

end

end awesome_exams.ma127.final.y2024_spring.p3
