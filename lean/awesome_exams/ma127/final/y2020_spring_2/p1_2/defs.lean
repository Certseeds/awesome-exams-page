module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p1_2

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）1-2 的给定对象与记号

题面中的二阶导数公式为
$\frac{d^{2}y}{dx^{2}}=\frac{d^{2}y(t)/dt^{2}}{d^{2}x(t)/dt^{2}}$（现行题面已修正早期版本
$d^{2}x/dx^{2}$、$d^{2}g(t)/dt^{2}$ 的笔误），按此公式直接形式化。

对参数曲线 $(x(t),y(t))$（其中 $x(t)=f(t),y(t)=g(t)$ 均二阶连续可导，
且 $x'(t)\ne0$），由链式法则定义的二阶导数为
$$\frac{d^{2}y}{dx^{2}}
  =\frac{\frac{d}{dt}\left(\frac{y'(t)}{x'(t)}\right)}{x'(t)}.$$
题面所给公式 $\frac{d^{2}y}{dx^{2}}
=\frac{y''(t)}{x''(t)}$ 一般**不成立**，故判断题答案应为“假”。
本命题将该全称断言取否定，即断言即使在 $C^2$ 光滑前提下仍存在反例。
-/

/-- 参数曲线 $(x(t),y(t))$ 的二阶导数
$\dfrac{d^{2}y}{dx^{2}}=\dfrac{\frac{d}{dt}(y'(t)/x'(t))}{x'(t)}$
（需 $x'(t)\ne0$）。 -/
noncomputable def parametricSecondDeriv (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun u => deriv y u / deriv x u) t / deriv x t

/-- 第 1-2 题所给的全称断言：
若 $x(t),y(t)\in C^2(\mathbb R)$，且 $x'(t)\ne0,\ x''(t)\ne0$，则
$\dfrac{d^{2}y}{dx^{2}}=\dfrac{d^{2}y/dt^{2}}{d^{2}x/dt^{2}}$。 -/
def claim1_2 : Prop :=
  ∀ (x y : ℝ → ℝ) (t : ℝ),
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y →
    deriv x t ≠ 0 →
    deriv (deriv x) t ≠ 0 →
    parametricSecondDeriv x y t =
      deriv (deriv y) t / deriv (deriv x) t

end

end awesome_exams.ma127.final.y2020_spring_2.p1_2
