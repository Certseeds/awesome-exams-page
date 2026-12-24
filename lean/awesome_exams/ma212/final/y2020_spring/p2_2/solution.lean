module

public import awesome_exams.ma212.final.y2020_spring.p2_2.statement
import Aesop.Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_2

public section

open MeasureTheory

theorem p2_2 : p2_2_stmt := by
  intro Ω _ μ _ A B hA hB hPA hU hInd
  unfold eventIndep at hInd
  unfold condProb
  have hAmB : MeasurableSet (A ∩ B) := hA.inter hB
  have hBc : MeasurableSet Bᶜ := hB.compl
  have hABc : MeasurableSet (A ∩ Bᶜ) := hA.inter hBc
  -- decomposition A = (A ∩ B) ∪ (A \ B)
  have hdecomp : μ.real (A ∩ B) + μ.real (A \ B) = μ.real A :=
    measureReal_inter_add_sdiff hB
  have hsdiff : (A \ B) = A ∩ Bᶜ := Set.sdiff_eq A B
  have hInd' : μ.real (A ∩ B) = (2 / 5) * μ.real B := by
    rw [hInd, hPA]
  have hdecomp' : μ.real (A ∩ B) + μ.real (A ∩ Bᶜ) = μ.real A := by
    rw [← hsdiff]; exact hdecomp
  have hnum : μ.real (A ∩ Bᶜ) = 2 / 5 - (2 / 5) * μ.real B := by
    linarith
  have hBcompl : μ.real Bᶜ = 1 - μ.real B := by
    rw [measureReal_compl hB, probReal_univ]
  have hunion : μ.real (A ∪ Bᶜ) + μ.real (A ∩ Bᶜ) = μ.real A + μ.real Bᶜ :=
    measureReal_union_add_inter hBc
  have hPB : μ.real B = 1 / 3 := by
    linarith
  have hnum' : μ.real (A ∩ Bᶜ) = 4 / 15 := by
    rw [hnum, hPB]; norm_num
  rw [hnum', hPA]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_2
