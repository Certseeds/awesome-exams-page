module

public import awesome_exams.ma127.final.y2024_spring.p3.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2024 春 期末 第三题

题面：由方程 $x-y+z+3=xz^2$ 给定的隐函数 $z(x,y)$，
求 $z_x$、$z_y$ 和 $z_{xy}$。

独立核算：记 $F(x,y,z)=x-y+z+3-xz^2$，则
$$F_x=1-z^2,\qquad F_y=-1,\qquad F_z=1-2xz.$$
在 $F_z\ne0$ 处由隐函数求导公式
$$z_x=-\frac{F_x}{F_z}=\frac{z^2-1}{1-2xz},\qquad
  z_y=-\frac{F_y}{F_z}=\frac{1}{1-2xz}.$$
再对 $z_x$ 关于 $y$ 求偏导：
$$z_{xy}
 =\frac{2z\,z_y(1-2xz)-(z^2-1)(-2x\,z_y)}{(1-2xz)^2}
 =\frac{2(z-xz^2-x)}{(1-2xz)^3}.$$
由原方程 $x-y+z+3=xz^2$ 得 $z-xz^2-x=y-2x-3$，故也可写为
$$z_{xy}=\frac{2(y-2x-3)}{(1-2xz)^3}.$$

形式化口径：命题对任意在 $p$ 附近满足方程、在 $p$ 处 $C^2$ 且
$F_z(p)\ne0$ 的隐函数 $z$，断言上述三个偏导公式在 $p$ 处成立。
-/

/-- 第三题：在正则点 $1-2xz\ne0$ 处，
$z_x=\dfrac{z^2-1}{1-2xz}$，
$z_y=\dfrac{1}{1-2xz}$，
$z_{xy}=\dfrac{2(y-2x-3)}{(1-2xz)^3}$。 -/
abbrev p3_stmt : Prop :=
  ∀ (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
    (∀ᶠ q in 𝓝 p, F3 q.1 q.2 (z q) = 0) →
    ContDiffAt ℝ 2 z p →
    1 - 2 * p.1 * z p ≠ 0 →
      partialX3 z p = (z p ^ 2 - 1) / (1 - 2 * p.1 * z p) ∧
        partialY3 z p = 1 / (1 - 2 * p.1 * z p) ∧
          partialXY3 z p =
            2 * (p.2 - 2 * p.1 - 3) / (1 - 2 * p.1 * z p) ^ 3

end

end awesome_exams.ma127.final.y2024_spring.p3
