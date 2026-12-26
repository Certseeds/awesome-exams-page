module

public import awesome_exams.ma127.midterm.y2018_spring.p1_4.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_4

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  intro u v hu _
  constructor
  · rintro ⟨c, hv⟩
    rw [hv]
    change (crossProduct u) (c • u) = 0
    rw [map_smul, cross_self, smul_zero]
  · intro hcross
    have hnot : ¬ LinearIndependent ℝ ![u, v] := by
      intro hli
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli) hcross
    rw [LinearIndependent.pair_iff' hu] at hnot
    have hex : ∃ c : ℝ, c • u = v := by
      simpa only [Classical.not_forall, not_ne_iff] using hnot
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, hc.symm⟩

end

end awesome_exams.ma127.midterm.y2018_spring.p1_4
