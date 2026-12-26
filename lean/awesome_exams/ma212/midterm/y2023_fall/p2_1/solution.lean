module

public import awesome_exams.ma212.midterm.y2023_fall.p2_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_1

open MeasureTheory

@[expose] public section

private lemma atMostOne_compl_eq {Ω : Type*} (A B C : Set Ω) :
    ((A ∩ Bᶜ ∩ Cᶜ) ∪ (Aᶜ ∩ B ∩ Cᶜ) ∪ (Aᶜ ∩ Bᶜ ∩ C) ∪ (Aᶜ ∩ Bᶜ ∩ Cᶜ))ᶜ =
      (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C) := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  tauto

theorem p2_1 : p2_1_stmt := by
  intro Ω _ P _ A B C hA hB hC hPA hPB hPC hInd
  unfold atMostOne21
  rcases hInd with ⟨hAB, hAC, hBC, hABC⟩
  have hAB' : P.real (A ∩ B) = 1 / 4 := by
    rw [hAB, hPA, hPB]; norm_num
  have hAC' : P.real (A ∩ C) = 1 / 6 := by
    rw [hAC, hPA, hPC]; norm_num
  have hBC' : P.real (B ∩ C) = 1 / 6 := by
    rw [hBC, hPB, hPC]; norm_num
  have hABC' : P.real (A ∩ B ∩ C) = 1 / 12 := by
    rw [hABC, hPA, hPB, hPC]; norm_num
  let D1 : Set Ω := A ∩ B
  let D2 : Set Ω := A ∩ C
  let D3 : Set Ω := B ∩ C
  let T : Set Ω := A ∩ B ∩ C
  have hD1 : MeasurableSet D1 := hA.inter hB
  have hD2 : MeasurableSet D2 := hA.inter hC
  have hD3 : MeasurableSet D3 := hB.inter hC
  have hD1val : P.real D1 = 1 / 4 := hAB'
  have hD2val : P.real D2 = 1 / 6 := hAC'
  have hD3val : P.real D3 = 1 / 6 := hBC'
  have hTval : P.real T = 1 / 12 := hABC'
  have hD12 : D1 ∩ D2 = T := by
    ext x; simp [D1, D2, T]; tauto
  have hD13 : D1 ∩ D3 = T := by
    ext x; simp [D1, D3, T]; tauto
  have hD23 : D2 ∩ D3 = T := by
    ext x; simp [D2, D3, T]; tauto
  have hstep1 : P.real (D1 ∪ D2) = P.real D1 + P.real D2 - P.real T := by
    have h := measureReal_union_add_inter (μ := P) (s := D1) (t := D2) hD2
    rw [hD12] at h
    linarith
  have hInterU : (D1 ∪ D2) ∩ D3 = (D1 ∩ D3) ∪ (D2 ∩ D3) := by
    ext x; simp [Set.mem_inter_iff, Set.mem_union]; tauto
  have hstep2 : P.real ((D1 ∪ D2) ∩ D3) = P.real T := by
    rw [hInterU]
    have h := measureReal_union_add_inter (μ := P) (s := D1 ∩ D3) (t := D2 ∩ D3)
      (hD2.inter hD3)
    have htriple : (D1 ∩ D3) ∩ (D2 ∩ D3) = T := by
      ext x; simp [D1, D2, D3, T]; tauto
    rw [htriple, hD13, hD23] at h
    simp [hD13, hD23]
  have hstep3 : P.real ((D1 ∪ D2) ∪ D3) =
      P.real (D1 ∪ D2) + P.real D3 - P.real T := by
    have h := measureReal_union_add_inter (μ := P) (s := D1 ∪ D2) (t := D3) hD3
    rw [hstep2] at h
    linarith
  have hU : P.real ((D1 ∪ D2) ∪ D3) = 5 / 12 := by
    rw [hstep3, hstep1, hD1val, hD2val, hD3val, hTval]
    norm_num
  let S : Set Ω :=
    (A ∩ Bᶜ ∩ Cᶜ) ∪ (Aᶜ ∩ B ∩ Cᶜ) ∪ (Aᶜ ∩ Bᶜ ∩ C) ∪ (Aᶜ ∩ Bᶜ ∩ Cᶜ)
  have hSmeas : MeasurableSet S := by
    unfold S
    measurability
  have hScomp : Sᶜ = (D1 ∪ D2) ∪ D3 := by
    have h := atMostOne_compl_eq A B C
    dsimp only [S, D1, D2, D3] at h ⊢
    exact h
  have hcompl : P.real Sᶜ = 1 - P.real S := by
    have h := measureReal_compl (μ := P) (s := S) hSmeas
    rw [probReal_univ] at h
    exact h
  have hSval : P.real S = 7 / 12 := by
    have hc := hcompl
    rw [hScomp, hU] at hc
    linarith
  change P.real S = 7 / 12
  exact hSval

end

end awesome_exams.ma212.midterm.y2023_fall.p2_1
