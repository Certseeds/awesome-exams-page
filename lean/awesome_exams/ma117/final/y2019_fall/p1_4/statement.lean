module

public import awesome_exams.ma117.final.y2019_fall.p1_4.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_4

@[expose] public section

/-!
# 第 1(4) 题（判断题，结论为真）

原陈述：若 $|f(x)|$ 在 $x=a$ 处连续，则 $(f(x))^2$ 在 $x=a$ 处连续。
该命题为真，因为 $(f(x))^2=|f(x)|^2$，而连续函数的平方仍连续。
-/

/-- 第 1(4) 题命题：若 $|f|$ 在 $a$ 处连续，则 $f^2$ 在 $a$ 处连续。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a : ℝ),
    ContinuousAt (fun x : ℝ => |f x|) a →
      ContinuousAt (fun x : ℝ => (f x) ^ 2) a

end

end awesome_exams.ma117.final.y2019_fall.p1_4
