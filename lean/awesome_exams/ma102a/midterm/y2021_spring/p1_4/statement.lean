module

public import awesome_exams.ma102a.midterm.y2021_spring.p1_4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_4

@[expose] public section

/-- 题 1-4：设 $u = \frac{z}{x^2 + y^2}$，求全微分 $du$。

在定义域 $x^2 + y^2 \neq 0$（即 $(x, y) \neq (0, 0)$）内，$u$ 对三个坐标的一阶偏导数
均存在且等于全微分 $du = u_x\,dx + u_y\,dy + u_z\,dz$ 的三个分量：
$u_x = -\frac{2xz}{(x^2+y^2)^2}$，$u_y = -\frac{2yz}{(x^2+y^2)^2}$，
$u_z = \frac{1}{x^2+y^2}$。 -/
abbrev p1_4_stmt : Prop :=
  ∀ x y z : ℝ, x ^ 2 + y ^ 2 ≠ 0 →
    HasDerivAt (fun t : ℝ => u (t, y, z)) (-2 * x * z / (x ^ 2 + y ^ 2) ^ 2) x ∧
      HasDerivAt (fun t : ℝ => u (x, t, z)) (-2 * y * z / (x ^ 2 + y ^ 2) ^ 2) y ∧
      HasDerivAt (fun t : ℝ => u (x, y, t)) (1 / (x ^ 2 + y ^ 2)) z

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_4
