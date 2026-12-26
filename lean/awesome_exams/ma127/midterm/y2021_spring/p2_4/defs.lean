module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_4

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-4 的给定对象

题面函数 $y(x)=\sin x$。平面曲线 $y=y(x)$ 的曲率公式为
$$\kappa(x)=\frac{|y''(x)|}{(1+(y'(x))^2)^{3/2}}
  =\frac{|-\sin x|}{(1+\cos^2x)^{3/2}}
  =\frac{|\sin x|}{(1+\cos^2x)^{3/2}}.$$
这里将 $\kappa$ 记为 `curv24`；分母用实幂 `((3 : ℝ) / 2)`。
-/

/-- 第 2-4 题函数 $y(x)=\sin x$ 的曲率
$\kappa(x)=\dfrac{|\sin x|}{(1+\cos^2x)^{3/2}}$。 -/
noncomputable def curv24 (x : ℝ) : ℝ :=
  |Real.sin x| / (1 + (Real.cos x) ^ 2) ^ ((3 : ℝ) / 2)

end

end awesome_exams.ma127.midterm.y2021_spring.p2_4
