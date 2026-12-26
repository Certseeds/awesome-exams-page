module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p7

@[expose] public section

/-!
# 2019 秋 MA117 期中 第七大题

题面：用 $f(x)=\tan x$ 在 $a=\pi/6$ 处的线性近似估计 $\tan\frac{11\pi}{60}$，
并比较估计值与真值的大小。

计算：$\tan(\pi/6)=\frac{\sqrt3}{3}$，$f'(\pi/6)=\frac{1}{\cos^2(\pi/6)}=\frac43$，
增量为 $\frac{11\pi}{60}-\frac{\pi}{6}=\frac{\pi}{60}$，故线性化估计值为
$$L = \frac{\sqrt3}{3} + \frac43\cdot\frac{\pi}{60} = \frac{\sqrt3}{3} + \frac{\pi}{45}.$$
由于 $\tan$ 在 $(0,\pi/2)$ 上严格凸（二阶导 $2\sec^2 x\tan x>0$），切线近似低估真值，
即 $L < \tan\frac{11\pi}{60}$（数值约为 $0.64716 < 0.64941$）。
-/

/-- $f(x)=\tan x$ 在 $a=\pi/6$ 处的线性化函数 $L(x)=f(a)+f'(a)(x-a)$。 -/
noncomputable def tanLinearization (x : ℝ) : ℝ :=
  Real.tan (Real.pi / 6) + deriv Real.tan (Real.pi / 6) * (x - Real.pi / 6)

/-- 第 7 题命题：线性化估计值等于 `√3/3 + π/45`，且真值严格大于估计值。 -/
abbrev p7_stmt : Prop :=
  tanLinearization (11 * Real.pi / 60) = Real.sqrt 3 / 3 + Real.pi / 45 ∧
    Real.sqrt 3 / 3 + Real.pi / 45 < Real.tan (11 * Real.pi / 60)

end

end awesome_exams.ma117.midterm.y2019_fall.p7
