module

public import awesome_exams.ma127.final.y2020_spring_2.p5.defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p5

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）5（解答题）

原题面：给定 $\mathbb R^3$ 中的曲线
$r(t)=(\cos^{3}t,\sin^{3}t,0)$，$0<t<\frac\pi2$，求其曲率与主单位法向量。

计算：$r'(t)=3\sin t\cos t(-\cos t,\sin t,0)$，$|r'(t)|=3\sin t\cos t>0$，
故单位切向量
$$T(t)=(-\cos t,\sin t,0),\qquad T'(t)=(\sin t,\cos t,0),$$
$|T'(t)|=1$。于是
$$\kappa(t)=\frac{|T'(t)|}{|r'(t)|}
=\frac{1}{3\sin t\cos t},$$
主单位法向量
$$N(t)=\frac{T'(t)}{|T'(t)|}=(\sin t,\cos t,0).$$

本命题在 $0<t<\frac\pi2$ 上断言上述曲率与主单位法向量。
-/

/-- 第 5 题：曲线的曲率为 $\dfrac{1}{3\sin t\cos t}$，主单位法向量为
$(\sin t,\cos t,0)$。 -/
abbrev p5_stmt : Prop :=
  ∀ t : ℝ, 0 < t → t < Real.pi / 2 →
    curvature5 t = 1 / (3 * Real.sin t * Real.cos t) ∧
      principalNormal5 t = expectedNormal5 t

end

end awesome_exams.ma127.final.y2020_spring_2.p5
