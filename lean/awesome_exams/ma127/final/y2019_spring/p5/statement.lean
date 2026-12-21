module

public import awesome_exams.ma127.final.y2019_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p5

@[expose] public section

/-!
# MA127 2019 春 期末 第 5 题

原题面：区域 $D$ 由曲面 $z=\sqrt{x^2+y^2}$ 与
$z=\sqrt{1-x^2-y^2}$ 围成。考虑积分
$$\iiint_D (x+z)\,dx\,dy\,dz.$$
- 5-1：把上述积分化为等价的柱坐标累次积分；
- 5-2：把上述积分化为等价的球坐标累次积分。

结论（见 `defs.lean`）：
- 柱坐标：
  $$\int_0^{2\pi}\int_0^{\sqrt2/2}\int_r^{\sqrt{1-r^2}}
    f(r\cos\theta,r\sin\theta,z)\,r\,dz\,dr\,d\theta;$$
- 球坐标：
  $$\int_0^{2\pi}\int_0^{\pi/4}\int_0^1
    f(\rho\sin\varphi\cos\theta,\rho\sin\varphi\sin\theta,\rho\cos\varphi)
    \rho^2\sin\varphi\,d\rho\,d\varphi\,d\theta.$$
对原题面的具体被积函数 $f(x,y,z)=x+z$，该三重积分的值为 $\pi/8$。

形式化约定：
- `cartesian5 f` 是体积测度下区域 `region5` 上的集合积分；
- `cylindrical5 f`、`spherical5 f` 是按题设上下限与雅可比因子写出的迭代区间积分；
- 5-1、5-2 分别对任意连续函数 $f(x,y,z)$ 断言直角坐标积分等于对应坐标下的累次积分，
  从而真正验证柱坐标与球坐标变换本身，而非仅依赖具体被积函数的对称巧合；
- `p5_stmt` 为 5-1、5-2 与原题被积函数 `integrand5` 积分值 $\pi/8$ 的合取。
-/

/-- 第 5-1 题：对任意连续 $f$，区域 `region5` 上的直角坐标三重积分等价于柱坐标累次积分。 -/
abbrev p5_1_stmt : Prop :=
  ∀ f : ℝ → ℝ → ℝ → ℝ,
    Continuous (fun p : Point5 => f p.1.1 p.1.2 p.2) →
    cartesian5 f = cylindrical5 f

/-- 第 5-2 题：对任意连续 $f$，区域 `region5` 上的直角坐标三重积分等价于球坐标累次积分。 -/
abbrev p5_2_stmt : Prop :=
  ∀ f : ℝ → ℝ → ℝ → ℝ,
    Continuous (fun p : Point5 => f p.1.1 p.1.2 p.2) →
    cartesian5 f = spherical5 f

/-- 第 5 题总命题：5-1、5-2 与原题具体被积函数 `integrand5` 的积分值 $\pi/8$。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt ∧ cartesian5 integrand5 = Real.pi / 8

end

end awesome_exams.ma127.final.y2019_spring.p5
