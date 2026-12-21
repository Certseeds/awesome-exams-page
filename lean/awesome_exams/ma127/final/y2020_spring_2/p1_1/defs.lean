module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p1_1

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）1-1 的给定对象

两条参数曲线：
$r_1(t)=(\cos t,\sin t)$ 与 $r_2(t)=(\sin t,\cos t)$。
-/

/-- 第一条参数曲线 $x(t)=\cos t,\ y(t)=\sin t$。 -/
noncomputable def curve1 (t : ℝ) : ℝ × ℝ :=
  (Real.cos t, Real.sin t)

/-- 第二条参数曲线 $x(t)=\sin t,\ y(t)=\cos t$。 -/
noncomputable def curve2 (t : ℝ) : ℝ × ℝ :=
  (Real.sin t, Real.cos t)

end

end awesome_exams.ma127.final.y2020_spring_2.p1_1
