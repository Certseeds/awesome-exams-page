module

public import awesome_exams.ma102a.midterm.y2023_spring.p6.statement
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2023_spring.p6

public section

theorem p6_1 : p6_1_stmt := by
  intro n _hn
  exact isCompact_sphere 0 1

theorem p6_2 : p6_2_stmt := by
  intro n hn f hf hnc
  obtain ⟨u, hu, v, hv, huv⟩ := hnc
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere 0 1
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  have hpre : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := ⟨u, hu⟩
  obtain ⟨xm, hxm, hxmin⟩ := hcomp.exists_isMinOn hne hf
  obtain ⟨xM, hxM, hxmax⟩ := hcomp.exists_isMaxOn hne hf
  have hlt : f xm < f xM := by
    by_contra hnot
    have hle : f xM ≤ f xm := le_of_not_gt hnot
    have h1 : f xm ≤ f u := hxmin hu
    have h2 : f u ≤ f xM := hxmax hu
    have h3 : f xm ≤ f v := hxmin hv
    have h4 : f v ≤ f xM := hxmax hv
    have e1 : f u = f xm := le_antisymm (le_trans h2 hle) h1
    have e2 : f v = f xm := le_antisymm (le_trans h4 hle) h3
    exact huv (e1.trans e2.symm)
  refine ⟨f xm, f xM, hlt, ?_⟩
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hxmin hx, hxmax hx⟩
  · intro hy
    exact (hpre.image f hf).Icc_subset ⟨xm, hxm, rfl⟩ ⟨xM, hxM, rfl⟩ hy

theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma102a.midterm.y2023_spring.p6
