module

public import awesome_exams.ma127.final.y2023_spring.p6.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p6

@[expose] public section

/-!
# MA127 2023 春 期末 第六题

题面：已知向量场
$F=(y\sin z+2)\mathbf i+(x\sin z)\mathbf j+(xy\cos z)\mathbf k$
是保守场，求 $F$ 的势函数，并计算曲线积分
$\int_C F\cdot dr$。这里 $C$ 是从点 $A(1,-2,\frac\pi3)$ 到点
$B(2,1,\frac\pi4)$ 的光滑曲线。

独立计算：设势函数为 $\varphi$，由
$\varphi_x=y\sin z+2$ 得 $\varphi=xy\sin z+2x+g(y,z)$；
再代入 $\varphi_y=x\sin z$ 得 $g=g(z)$；
再代入 $\varphi_z=xy\cos z$ 得 $g'(z)=0$，故 $g$ 为常数。
因此势函数为 $\varphi(x,y,z)=xy\sin z+2x+C$；取 $C=0$ 得 `phi6`。
由线积分基本定理，对任意从 $A$ 到 $B$ 的光滑曲线，
$$\int_C F\cdot dr=\varphi(B)-\varphi(A)
=\left(2\sin\frac\pi4+4\right)
-\left(-2\sin\frac\pi3+2\right)
=\sqrt2+\sqrt3+2.$$
-/

/-- 第六题：`phi6` 是势函数（偏导数存在且等于场），任一势函数与 `phi6`
相差常数，且从 $A$ 到 $B$ 的任意 $C^1$ 曲线上该曲线积分为
$\sqrt2+\sqrt3+2$。 -/
abbrev p6_stmt : Prop :=
  IsPotential6 phi6 ∧
    (∀ g : P3 → ℝ, IsPotential6 g →
      ∃ c : ℝ, ∀ p : P3, g p = phi6 p + c) ∧
      ∀ (γ : ℝ → P3) (a b : ℝ),
        a < b →
          ContDiff ℝ 1 γ →
            γ a = start6 →
              γ b = end6 →
                lineIntegral6 γ a b = Real.sqrt 2 + Real.sqrt 3 + 2

end

end awesome_exams.ma127.final.y2023_spring.p6
