module

public import awesome_exams.ma117.final.y2019_fall.p7.defs
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p7

@[expose] public section

/-!
# 第 7 题

题面：点 $P(a,b)$ 在曲线 $(y-x)^3=y+x$ 上且该点切线斜率为 $3$，
求 $a,b$。两组解为
$(a,b)=(-\sqrt6/18,5\sqrt6/18)$ 和
$(a,b)=(\sqrt6/18,-5\sqrt6/18)$。
-/

/-- 第 7 题命题：曲线 $(y-x)^3=y+x$ 在点 $(a,b)$ 处存在斜率为 $3$ 的局部切线分支，
当且仅当 $(a,b)=(-\sqrt6/18,5\sqrt6/18)$ 或 $(\sqrt6/18,-5\sqrt6/18)$。 -/
abbrev p7_stmt : Prop :=
  ∀ a b : ℝ,
    HasTangentSlopeAt a b 3 ↔
      (a = -Real.sqrt 6 / 18 ∧ b = 5 * Real.sqrt 6 / 18) ∨
        (a = Real.sqrt 6 / 18 ∧ b = -(5 * Real.sqrt 6 / 18))

end

end awesome_exams.ma117.final.y2019_fall.p7
