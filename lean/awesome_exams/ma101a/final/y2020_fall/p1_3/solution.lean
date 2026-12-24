module

public import awesome_exams.ma101a.final.y2020_fall.p1_3.statement
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p1_3

public section

/-- Dirichlet 函数：有理点处为 $1$，无理点处为 $0$（仅作本题反例）。 -/
private noncomputable def dirichlet (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

private lemma dirichlet_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    dirichlet x = 1 := by
  simp [dirichlet, hx]

private lemma dirichlet_irr {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    dirichlet x = 0 := by
  simp [dirichlet, hx]

private lemma dirichlet_le_one (x : ℝ) : dirichlet x ≤ 1 := by
  by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [dirichlet_rat h]
  · rw [dirichlet_irr h]; norm_num

private lemma zero_le_dirichlet (x : ℝ) : 0 ≤ dirichlet x := by
  by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [dirichlet_rat h]; norm_num
  · rw [dirichlet_irr h]

private lemma sSup_dirichlet_Icc {u v : ℝ} (huv : u < v) :
    sSup (dirichlet '' Set.Icc u v) = 1 := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huv
  have h1 : (1 : ℝ) ∈ dirichlet '' Set.Icc u v :=
    ⟨(q : ℝ), ⟨le_of_lt hq1, le_of_lt hq2⟩, dirichlet_rat ⟨q, rfl⟩⟩
  have hbdd : BddAbove (dirichlet '' Set.Icc u v) :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact dirichlet_le_one x⟩
  exact le_antisymm
    (csSup_le ⟨1, h1⟩ (by rintro _ ⟨x, _, rfl⟩; exact dirichlet_le_one x))
    (le_csSup hbdd h1)

private lemma sInf_dirichlet_Icc {u v : ℝ} (huv : u < v) :
    sInf (dirichlet '' Set.Icc u v) = 0 := by
  obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn huv
  have h0 : (0 : ℝ) ∈ dirichlet '' Set.Icc u v :=
    ⟨r, ⟨le_of_lt hr1, le_of_lt hr2⟩, dirichlet_irr hr⟩
  have hbdd : BddBelow (dirichlet '' Set.Icc u v) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact zero_le_dirichlet x⟩
  exact le_antisymm
    (csInf_le hbdd h0)
    (le_csInf ⟨0, h0⟩ (by rintro _ ⟨x, _, rfl⟩; exact zero_le_dirichlet x))

private lemma sum_sub_succ : ∀ (n : ℕ) (P : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (P i.succ - P i.castSucc) = P (Fin.last n) - P 0
  | 0, P => by simp
  | n + 1, P => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_succ n (fun j => P j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih ⊢
    rw [ih]
    simp only [Fin.succ_last]
    linarith

/-- 第 1-3 题（判断题，结论为假）：取 $[0,1]$ 上的 Dirichlet 函数为反例。 -/
theorem p1_3 : p1_3_stmt := by
  intro H
  have hbdd : BoundedOnInterval dirichlet (Set.Icc (0 : ℝ) 1) := by
    refine ⟨1, fun x _ => ?_⟩
    rw [abs_le]
    exact ⟨by linarith [zero_le_dirichlet x], dirichlet_le_one x⟩
  obtain ⟨n, P, ⟨hP0, hPlast, hPmono⟩, hsum⟩ :=
    (H 0 1 dirichlet hbdd).2 (by norm_num) 1 (by norm_num)
  have hterm : ∀ i : Fin n,
      (sSup (dirichlet '' Set.Icc (P i.castSucc) (P i.succ)) -
        sInf (dirichlet '' Set.Icc (P i.castSucc) (P i.succ))) *
      (P i.succ - P i.castSucc) = P i.succ - P i.castSucc := by
    intro i
    have hlt : P i.castSucc < P i.succ := hPmono i.castSucc_lt_succ
    rw [sSup_dirichlet_Icc hlt, sInf_dirichlet_Icc hlt]
    ring
  simp_rw [hterm] at hsum
  rw [sum_sub_succ, hPlast, hP0] at hsum
  linarith

end

end awesome_exams.ma101a.final.y2020_fall.p1_3
