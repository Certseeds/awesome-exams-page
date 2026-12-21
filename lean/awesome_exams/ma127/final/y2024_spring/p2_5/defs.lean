module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-5 的给定对象

题面：设 $C$ 为逆时针方向的圆 $x^2+y^2=1$，求
$\oint_C y\,dx+e^{\cos x}\,dy$。

这里用逆时针参数化 $\gamma(\theta)=(\cos\theta,\sin\theta)$，
$\theta\in[0,2\pi]$，按第二型曲线积分定义
$$\oint_C P\,dx+Q\,dy
 =\int_0^{2\pi}\left(P(\gamma(\theta))\gamma_1'(\theta)
   +Q(\gamma(\theta))\gamma_2'(\theta)\right)d\theta.$$
-/

/-- 逆时针单位圆的参数化 $\gamma(\theta)=(\cos\theta,\sin\theta)$。 -/
noncomputable def curve25 (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ, Real.sin θ)

/-- 沿 $C$ 的第二型曲线积分
$\oint_C y\,dx+e^{\cos x}\,dy$。 -/
noncomputable def lineIntegral25 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((curve25 θ).2 * deriv (fun t : ℝ => (curve25 t).1) θ +
      Real.exp (Real.cos ((curve25 θ).1)) *
        deriv (fun t : ℝ => (curve25 t).2) θ)

end

end awesome_exams.ma127.final.y2024_spring.p2_5
