module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_3

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-3 的给定对象

点 $P=(1,4,0)$ 以及过 $A=(0,0,0), B=(2,0,1), C=(2,-1,0)$ 的平面。

由于 $A=(0,0,0)$，过 $A,B,C$ 的平面为
$$q=s(B-A)+t(C-A)=(2s+2t,\,-t,\,s)\qquad(s,t\in\mathbb R).$$
欧氏距离用三维欧氏距离公式定义。
-/

/-- 三维欧氏距离（坐标为 `(x,y,z)` 的嵌套对）。 -/
noncomputable def euclidDist3_3 (p q : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt
    ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- 过 $A(0,0,0), B(2,0,1), C(2,-1,0)$ 的平面点集。 -/
def planeThrough3_3 : Set (ℝ × ℝ × ℝ) :=
  {q : ℝ × ℝ × ℝ | ∃ s t : ℝ,
    q.1 = 2 * s + 2 * t ∧ q.2.1 = -t ∧ q.2.2 = s}

/-- 题设点 $P(1,4,0)$。 -/
def pointP3_3 : ℝ × ℝ × ℝ := (1, 4, 0)

end

end awesome_exams.ma127.final.y2020_spring_2.p3_3
