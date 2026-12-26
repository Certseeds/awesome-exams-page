module

public import awesome_exams.ma212.midterm.y2021_spring.p2_3.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_3

open MeasureTheory

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  intro Ω _ P _ A B h
  rcases h with ⟨hAm, hBm, hInd, hNN, hDiff⟩
  let a : ℝ := P.real A
  let b : ℝ := P.real B
  have hAB : P.real (A ∩ B) = a * b := hInd
  have hcomp_set : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or]
  have hNN' : P.real (Aᶜ ∩ Bᶜ) = 1 - P.real (A ∪ B) := by
    rw [hcomp_set]
    exact probReal_compl_eq_one_sub (hAm.union hBm)
  have hunion := measureReal_union_add_inter (μ := P) (s := A) (t := B) hBm
  have hprod : (1 - a) * (1 - b) = 1 / 9 := by
    rw [hAB] at hunion
    change P.real (Aᶜ ∩ Bᶜ) = 1 / 9 at hNN
    rw [hNN'] at hNN
    have : P.real (A ∪ B) = a + b - a * b := by linarith
    rw [this] at hNN
    linarith
  have hAcBc : P.real (A ∩ Bᶜ) = a - a * b := by
    have h := measureReal_inter_add_sdiff (μ := P) (s := A) (t := B) hBm
    have hset : A \ B = A ∩ Bᶜ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
    rw [hset, hAB] at h
    linarith
  have hAcB : P.real (Aᶜ ∩ B) = b - a * b := by
    have h := measureReal_inter_add_sdiff (μ := P) (s := B) (t := A) hAm
    have hset : B \ A = Aᶜ ∩ B := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [hset, Set.inter_comm B A, hAB] at h
    linarith
  have hab : a = b := by
    change P.real (A ∩ Bᶜ) = P.real (Aᶜ ∩ B) at hDiff
    rw [hAcBc, hAcB] at hDiff
    linarith
  have hsq : (1 - a) ^ 2 = (1 / 3) ^ 2 := by
    have hprod' : (1 - a) * (1 - a) = 1 / 9 := by
      rw [← hab] at hprod
      exact hprod
    calc (1 - a) ^ 2 = (1 - a) * (1 - a) := by ring
      _ = 1 / 9 := hprod'
      _ = (1 / 3) ^ 2 := by norm_num
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := by
    have h := measureReal_mono (μ := P) (s₁ := A) (s₂ := Set.univ) (Set.subset_univ A)
    rwa [probReal_univ] at h
  have h1ma : 0 ≤ 1 - a := by linarith
  have hroot : 1 - a = 1 / 3 :=
    (sq_eq_sq₀ h1ma (by norm_num : (0 : ℝ) ≤ 1 / 3)).mp hsq
  change P.real A = 2 / 3
  linarith

end

end awesome_exams.ma212.midterm.y2021_spring.p2_3
