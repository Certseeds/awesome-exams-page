module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-1 的给定对象

题面：由方程
$$F(x,y,z)=x^2-2y^2+z^2-4x+2z-5=0$$
确定函数 $z=z(x,y)$，求 $\left.\frac{\partial z}{\partial y}\right|_{(5,2,2)}$。

这里 `SatisfiesImplicit21 z` 表达：$z(5,2)=2$，$z$ 在 $(5,2)$ 的某邻域内满足
方程 $F(x,y,z(x,y))=0$，且一元切片 $y\mapsto z(5,y)$ 在 $y=2$ 处可导。
在点 $(5,2,2)$ 有 $F_z=2\cdot2+2=6\ne0$，由隐函数定理局部解唯一且可微。
-/

/-- 方程左端 $F(x,y,z)=x^2-2y^2+z^2-4x+2z-5$。 -/
def F21 (x y z : ℝ) : ℝ :=
  x ^ 2 - 2 * y ^ 2 + z ^ 2 - 4 * x + 2 * z - 5

/-- 隐函数 $z=z(x,y)$ 在 $(5,2)$ 附近的给定性质。 -/
def SatisfiesImplicit21 (z : ℝ → ℝ → ℝ) : Prop :=
  z 5 2 = 2 ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 ((5 : ℝ), (2 : ℝ)), F21 p.1 p.2 (z p.1 p.2) = 0) ∧
      DifferentiableAt ℝ (fun y : ℝ => z 5 y) 2

end

end awesome_exams.ma127.final.y2022_spring.p2_1
