module

public import awesome_exams.ma127.midterm.y2019_spring.p1_3.statement
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_3

open Filter
open scoped Topology

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  intro f x₀ y₀ hx hy
  exact ⟨hx.continuousAt.tendsto, hy.continuousAt.tendsto⟩

end

end awesome_exams.ma127.midterm.y2019_spring.p1_3
