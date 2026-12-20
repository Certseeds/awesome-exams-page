module

public import awesome_exams.ma117.final.y2023_fall.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter MeasureTheory Set
open scoped Topology Interval

namespace awesome_exams.ma117.final.y2023_fall.p2_5

public section

private lemma f2_5_shift (a : ℝ) :
    f2_5 (a + 2 * Real.pi) =
      f2_5 a + ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (Real.sin t) := by
  let g : ℝ → ℝ := fun t => Real.exp (Real.sin t)
  have hcont : Continuous g := Real.continuous_exp.comp Real.continuous_sin
  have hInt1 : IntervalIntegrable g volume (Real.pi / 2) a := hcont.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable g volume a (a + 2 * Real.pi) := hcont.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
  have hperfun : Function.Periodic g (2 * Real.pi) := by
    intro x
    dsimp [g]
    rw [Real.sin_periodic x]
  have hper : (∫ t in a..a + 2 * Real.pi, g t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
    have h := hperfun.intervalIntegral_add_eq a 0
    simpa using h
  rw [hper] at hadd
  change (∫ t in Real.pi / 2..a + 2 * Real.pi, g t) =
    (∫ t in Real.pi / 2..a, g t) +
      ∫ t in (0 : ℝ)..(2 * Real.pi), g t
  linarith

private lemma f2_5_zero : f2_5 (Real.pi / 2) = 0 := by
  unfold f2_5
  simp

theorem p2_5 : p2_5_stmt := by
  unfold p2_5_stmt
  let g : ℝ → ℝ := fun t => Real.exp (Real.sin t)
  have hcont_g : Continuous g := Real.continuous_exp.comp Real.continuous_sin
  have hstrict : ∀ x : ℝ, HasStrictDerivAt f2_5 (Real.exp (Real.sin x)) x := by
    intro x
    have hInt : IntervalIntegrable g volume (Real.pi / 2) x := hcont_g.intervalIntegrable _ _
    have hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
      hcont_g.stronglyMeasurableAtFilter volume (𝓝 x)
    have hcontat : ContinuousAt g x := hcont_g.continuousAt
    have h := intervalIntegral.integral_hasStrictDerivAt_right hInt hmeas hcontat
    convert h using 1
    funext u
    simp [f2_5, g]
  have hderiv_all : ∀ x : ℝ, HasDerivAt f2_5 (Real.exp (Real.sin x)) x :=
    fun x => (hstrict x).hasDerivAt
  have hmono : StrictMono f2_5 := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hderiv_all x).deriv]
    exact Real.exp_pos _
  have hzero : f2_5 (Real.pi / 2) = 0 := f2_5_zero
  let T : ℝ := 2 * Real.pi
  let C0 : ℝ := ∫ t in (0 : ℝ)..T, Real.exp (Real.sin t)
  have hTpos : 0 < T := by dsimp [T]; linarith [Real.pi_pos]
  have hCpos : 0 < C0 := by
    dsimp [C0]
    apply intervalIntegral.integral_pos hTpos hcont_g.continuousOn
    · intro x hx
      exact le_of_lt (Real.exp_pos _)
    · refine ⟨0, ?_, ?_⟩
      · constructor
        · norm_num
        · dsimp [T]; linarith [Real.pi_pos]
      · exact Real.exp_pos _
  have hshift : ∀ a : ℝ, f2_5 (a + T) = f2_5 a + C0 := by
    intro a
    have h := f2_5_shift a
    dsimp [T, C0]
    exact h
  have htop_val : ∀ n : ℕ, f2_5 (Real.pi / 2 + (n : ℝ) * T) = (n : ℝ) * C0 := by
    intro n
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have hstep : Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * T =
          (Real.pi / 2 + (n : ℝ) * T) + T := by
        push_cast
        ring
      rw [hstep, hshift, ih]
      push_cast
      ring
  have hbot_val : ∀ n : ℕ, f2_5 (Real.pi / 2 - (n : ℝ) * T) = -((n : ℝ) * C0) := by
    intro n
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have hstep : Real.pi / 2 - ((n + 1 : ℕ) : ℝ) * T + T =
          Real.pi / 2 - (n : ℝ) * T := by
        push_cast
        ring
      have hs := hshift (Real.pi / 2 - ((n + 1 : ℕ) : ℝ) * T)
      rw [hstep, ih] at hs
      push_cast at hs ⊢
      linarith
  have hTendTop : Tendsto f2_5 atTop atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt (b / C0)
    have hbn : b ≤ (n : ℝ) * C0 := by
      have h1 : (b / C0) * C0 < (n : ℝ) * C0 := mul_lt_mul_of_pos_right hn hCpos
      have h2 : (b / C0) * C0 = b := div_mul_cancel₀ b (ne_of_gt hCpos)
      linarith
    refine ⟨Real.pi / 2 + (n : ℝ) * T, ?_⟩
    intro a ha
    have hle : f2_5 (Real.pi / 2 + (n : ℝ) * T) ≤ f2_5 a := hmono.monotone ha
    rw [htop_val n] at hle
    linarith
  have hTendBot : Tendsto f2_5 atBot atBot := by
    apply Filter.tendsto_atBot_atBot.mpr
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt ((-b) / C0)
    have hbn : -b ≤ (n : ℝ) * C0 := by
      have h1 : ((-b) / C0) * C0 < (n : ℝ) * C0 := mul_lt_mul_of_pos_right hn hCpos
      have h2 : ((-b) / C0) * C0 = -b := div_mul_cancel₀ (-b) (ne_of_gt hCpos)
      linarith
    refine ⟨Real.pi / 2 - (n : ℝ) * T, ?_⟩
    intro a ha
    have hle : f2_5 a ≤ f2_5 (Real.pi / 2 - (n : ℝ) * T) := hmono.monotone ha
    rw [hbot_val n] at hle
    linarith
  have hcont : Continuous f2_5 :=
    continuous_iff_continuousAt.mpr (fun x => (hderiv_all x).continuousAt)
  have hsurj : Function.Surjective f2_5 := by
    intro y
    rcases (Filter.tendsto_atTop_atTop.mp hTendTop y) with ⟨i_top, hi_top⟩
    rcases (Filter.tendsto_atBot_atBot.mp hTendBot y) with ⟨i_bot, hi_bot⟩
    have hle_bot : f2_5 i_bot ≤ y := hi_bot i_bot le_rfl
    have hle_top : y ≤ f2_5 i_top := hi_top i_top le_rfl
    have hmem : y ∈ Set.Icc (f2_5 i_bot) (f2_5 i_top) := ⟨hle_bot, hle_top⟩
    exact intermediate_value_univ i_bot i_top hcont hmem
  have hbij : Function.Bijective f2_5 := ⟨hmono.injective, hsurj⟩
  have hsp : HasStrictDerivAt f2_5 (Real.exp 1) (Real.pi / 2) := by
    have h := hstrict (Real.pi / 2)
    simpa [Real.sin_pi_div_two] using h
  have hleft : Function.LeftInverse (Function.invFun f2_5) f2_5 :=
    Function.leftInverse_invFun hmono.injective
  have hleft_ev : ∀ᶠ x in 𝓝 (Real.pi / 2),
      (Function.invFun f2_5) (f2_5 x) = x :=
    Filter.Eventually.of_forall hleft
  have hinv_strict := hsp.to_local_left_inverse (Real.exp_pos 1).ne'
    (g := Function.invFun f2_5) hleft_ev
  have hinv : HasDerivAt (Function.invFun f2_5) (1 / Real.exp 1) 0 := by
    have h := hinv_strict.hasDerivAt
    simpa [hzero, one_div] using h
  refine ⟨hderiv_all, hzero, hbij, hinv⟩

end

end awesome_exams.ma117.final.y2023_fall.p2_5
