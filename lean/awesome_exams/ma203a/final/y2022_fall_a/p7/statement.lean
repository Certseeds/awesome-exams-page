module

public import awesome_exams.ma203a.final.y2022_fall_a.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p7

@[expose] public section

/-- 第七题命题：$\sum_{n=1}^{\infty} a_n^2 = \frac{\pi^3}{36}$，其中 $n+1$ 对应题面从 $n=1$ 起求和。 -/
abbrev p7_stmt : Prop :=
  HasSum (fun n : ℕ => (a (n + 1)) ^ 2) (Real.pi ^ 3 / 36)

end

end awesome_exams.ma203a.final.y2022_fall_a.p7
