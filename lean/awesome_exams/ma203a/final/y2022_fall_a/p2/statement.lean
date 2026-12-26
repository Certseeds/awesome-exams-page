module

public import awesome_exams.ma203a.final.y2022_fall_a.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p2

@[expose] public section

/-- 第二大题命题：$F$ 是旋度场（散度为零），且 `vecPotential` 是 $F$ 的一个向量势（逐点旋度等于 $F$）。 -/
abbrev p2_stmt : Prop :=
  (∀ p : Fin 3 → ℝ, divV F p = 0) ∧ (∀ p : Fin 3 → ℝ, curlV vecPotential p = F p)

end

end awesome_exams.ma203a.final.y2022_fall_a.p2
