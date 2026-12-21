module

public import awesome_exams.ma127.final.y2020_spring_2.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_3

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-3（填空题）

原题面：点 $P(1,4,0)$ 到过 $A(0,0,0), B(2,0,1), C(2,-1,0)$ 的平面的
距离为 ____。

计算：$\overrightarrow{AB}=(2,0,1)$，$\overrightarrow{AC}=(2,-1,0)$，
法向量 $\overrightarrow{AB}\times\overrightarrow{AC}=(1,2,-2)$，平面方程为
$x+2y-2z=0$。距离
$$\frac{|1+2\cdot4-2\cdot0|}{\sqrt{1^2+2^2+(-2)^2}}
=\frac{9}{3}=3.$$

本命题用“所有平面上的点到 $P$ 的距离 $\ge3$，且某点距离恰为 $3$”
刻画点到平面的距离等于 $3$。
-/

/-- 3-3：点 $P(1,4,0)$ 到过 $A,B,C$ 的平面的距离为 $3$。 -/
abbrev p3_3_stmt : Prop :=
  (∀ q ∈ planeThrough3_3, (3 : ℝ) ≤ euclidDist3_3 pointP3_3 q) ∧
    (∃ q ∈ planeThrough3_3, euclidDist3_3 pointP3_3 q = 3)

end

end awesome_exams.ma127.final.y2020_spring_2.p3_3
