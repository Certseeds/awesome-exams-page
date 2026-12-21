module

public import awesome_exams.ma127.final.y2022_spring.p2_4.statement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p2_4

open MeasureTheory Filter Set
open scoped Interval Topology

public section

private noncomputable def capIntegrand24 (a θ φ : ℝ) : ℝ :=
  dot3 (vecF24 (spherePoint24 a θ φ)) (sphereNormal24 θ φ) * a ^ 2 * Real.sin φ

private noncomputable def L24 (a φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)

private lemma continuous_log_one_add_sq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous fun x => Real.log (1 + (f x) ^ 2) := by
  have harg : Continuous fun x => 1 + (f x) ^ 2 := by fun_prop
  refine harg.log ?_
  intro x
  have h : 0 ≤ (f x) ^ 2 := sq_nonneg _
  linarith

private lemma L24_continuous (a : ℝ) : Continuous fun φ : ℝ => L24 a φ := by
  unfold L24
  have hjoint : Continuous (Function.uncurry fun φ θ : ℝ =>
      Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)) := by
    apply continuous_log_one_add_sq
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hjoint 0 (2 * Real.pi)

private lemma capIntegrand24_eq (a θ φ : ℝ) :
    capIntegrand24 a θ φ =
      a ^ 3 * Real.sin φ ^ 2 * Real.cos φ * Real.cos θ
      + a ^ 2 * Real.sin φ ^ 2 * Real.exp (Real.sin (a * Real.sin φ * Real.sin θ)) * Real.cos θ
      + a ^ 2 * Real.sin φ ^ 2 * Real.cos (a * Real.cos φ) * Real.sin θ
      - a ^ 3 * Real.sin φ ^ 3 * Real.sin θ ^ 2
      + 2 * a ^ 3 * Real.sin φ * Real.cos φ ^ 2
      + a ^ 2 * Real.sin φ * Real.cos φ * Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2) := by
  unfold capIntegrand24 dot3 vecF24 spherePoint24 sphereNormal24
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma capIntegrand24_continuous (a : ℝ) :
    Continuous fun p : ℝ × ℝ => capIntegrand24 a p.1 p.2 := by
  have hlog : Continuous fun p : ℝ × ℝ =>
      Real.log (1 + (a * Real.sin p.2 * Real.sin p.1) ^ 2) := by
    apply continuous_log_one_add_sq
    fun_prop
  have hfun : (fun p : ℝ × ℝ => capIntegrand24 a p.1 p.2) =
      fun p : ℝ × ℝ =>
        a ^ 3 * Real.sin p.2 ^ 2 * Real.cos p.2 * Real.cos p.1
        + a ^ 2 * Real.sin p.2 ^ 2 *
            Real.exp (Real.sin (a * Real.sin p.2 * Real.sin p.1)) * Real.cos p.1
        + a ^ 2 * Real.sin p.2 ^ 2 * Real.cos (a * Real.cos p.2) * Real.sin p.1
        - a ^ 3 * Real.sin p.2 ^ 3 * Real.sin p.1 ^ 2
        + 2 * a ^ 3 * Real.sin p.2 * Real.cos p.2 ^ 2
        + a ^ 2 * Real.sin p.2 * Real.cos p.2 *
            Real.log (1 + (a * Real.sin p.2 * Real.sin p.1) ^ 2) := by
    funext p
    exact capIntegrand24_eq a p.1 p.2
  rw [hfun]
  have hsum : Continuous fun p : ℝ × ℝ =>
      a ^ 3 * Real.sin p.2 ^ 2 * Real.cos p.2 * Real.cos p.1
      + a ^ 2 * Real.sin p.2 ^ 2 *
          Real.exp (Real.sin (a * Real.sin p.2 * Real.sin p.1)) * Real.cos p.1
      + a ^ 2 * Real.sin p.2 ^ 2 * Real.cos (a * Real.cos p.2) * Real.sin p.1
      - a ^ 3 * Real.sin p.2 ^ 3 * Real.sin p.1 ^ 2
      + 2 * a ^ 3 * Real.sin p.2 * Real.cos p.2 ^ 2 := by
    fun_prop
  have hprod : Continuous fun p : ℝ × ℝ =>
      a ^ 2 * Real.sin p.2 * Real.cos p.2 *
          Real.log (1 + (a * Real.sin p.2 * Real.sin p.1) ^ 2) := by
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      a ^ 2 * Real.sin p.2 * Real.cos p.2) |>.mul hlog
  exact hsum.add hprod

private lemma capIntegrand24_integrableOn (a : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => capIntegrand24 a p.1 p.2)
      (Set.uIoc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIoc (0 : ℝ) (Real.pi / 2)) := by
  have hcont : Continuous fun p : ℝ × ℝ => capIntegrand24 a p.1 p.2 :=
    capIntegrand24_continuous a
  have hK : IsCompact (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIcc (0 : ℝ) (Real.pi / 2)) :=
    isCompact_uIcc.prod isCompact_uIcc
  have hIcc : IntegrableOn (fun p : ℝ × ℝ => capIntegrand24 a p.1 p.2)
      (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIcc (0 : ℝ) (Real.pi / 2)) volume :=
    hcont.continuousOn.integrableOn_compact hK
  refine hIcc.mono_set ?_
  intro p hp
  exact ⟨uIoc_subset_uIcc hp.1, uIoc_subset_uIcc hp.2⟩

private lemma fluxCap24_eq_swapped (a : ℝ) :
    fluxCap24 a =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), capIntegrand24 a θ φ := by
  unfold fluxCap24
  change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ φ in (0 : ℝ)..(Real.pi / 2), capIntegrand24 a θ φ) = _
  exact intervalIntegral_intervalIntegral_swap (F := fun θ φ => capIntegrand24 a θ φ)
    (capIntegrand24_integrableOn a)

private lemma integral_cos_zero_24 :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
  rw [integral_cos]; simp

private lemma integral_sin_zero_24 :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ) = 0 := by
  rw [integral_sin]; simp

private lemma integral_sin_sq_24 :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  rw [integral_sin_sq]; simp

private lemma integral_exp_sin_mul_cos_zero (c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (Real.sin (c * Real.sin θ)) * Real.cos θ) = 0 := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := Real.sin) (f' := Real.cos)
    (g := fun u : ℝ => Real.exp (Real.sin (c * u)))
    (fun x _ => Real.hasDerivAt_sin x)
    (Real.continuous_cos.continuousOn)
    (by fun_prop)
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (Real.sin (c * Real.sin θ)) * Real.cos θ) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((fun u : ℝ => Real.exp (Real.sin (c * u))) ∘ Real.sin) x * Real.cos x := by
    apply intervalIntegral.integral_congr
    intro x _
    rfl
  rw [hcongr]
  simpa [Function.comp_def, Real.sin_zero, Real.sin_two_pi] using h

private lemma cap_theta_integral (a φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), capIntegrand24 a θ φ) =
      -(Real.pi * a ^ 3 * Real.sin φ ^ 3)
      + 4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2
      + a ^ 2 * Real.sin φ * Real.cos φ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)) := by
  let t1 : ℝ → ℝ := fun θ => a ^ 3 * Real.sin φ ^ 2 * Real.cos φ * Real.cos θ
  let t2 : ℝ → ℝ := fun θ =>
    (a ^ 2 * Real.sin φ ^ 2) *
      (Real.exp (Real.sin (a * Real.sin φ * Real.sin θ)) * Real.cos θ)
  let t3 : ℝ → ℝ := fun θ => a ^ 2 * Real.sin φ ^ 2 * Real.cos (a * Real.cos φ) * Real.sin θ
  let t4 : ℝ → ℝ := fun θ => -(a ^ 3 * Real.sin φ ^ 3) * Real.sin θ ^ 2
  let t5 : ℝ → ℝ := fun θ => 2 * a ^ 3 * Real.sin φ * Real.cos φ ^ 2
  let t6 : ℝ → ℝ := fun θ =>
    a ^ 2 * Real.sin φ * Real.cos φ * Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)
  have ht1 : IntervalIntegrable t1 volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable; fun_prop
  have ht2 : IntervalIntegrable t2 volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable; fun_prop
  have ht3 : IntervalIntegrable t3 volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable; fun_prop
  have ht4 : IntervalIntegrable t4 volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable; fun_prop
  have ht5 : IntervalIntegrable t5 volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable; fun_prop
  have ht6 : IntervalIntegrable t6 volume (0 : ℝ) (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    have hlog : Continuous fun θ : ℝ =>
        Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2) := by
      apply continuous_log_one_add_sq
      fun_prop
    fun_prop
  have ht12 : IntervalIntegrable (fun θ => t1 θ + t2 θ) volume (0 : ℝ) (2 * Real.pi) :=
    ht1.add ht2
  have ht123 : IntervalIntegrable (fun θ => t1 θ + t2 θ + t3 θ) volume (0 : ℝ) (2 * Real.pi) :=
    ht12.add ht3
  have ht1234 :
      IntervalIntegrable (fun θ => t1 θ + t2 θ + t3 θ + t4 θ) volume (0 : ℝ) (2 * Real.pi) :=
    ht123.add ht4
  have ht12345 :
      IntervalIntegrable (fun θ => t1 θ + t2 θ + t3 θ + t4 θ + t5 θ) volume (0 : ℝ) (2 * Real.pi) :=
    ht1234.add ht5
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), capIntegrand24 a θ φ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), t1 θ + t2 θ + t3 θ + t4 θ + t5 θ + t6 θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [capIntegrand24_eq]
    dsimp [t1, t2, t3, t4, t5, t6]
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_add ht12345 ht6]
  rw [intervalIntegral.integral_add ht1234 ht5]
  rw [intervalIntegral.integral_add ht123 ht4]
  rw [intervalIntegral.integral_add ht12 ht3]
  rw [intervalIntegral.integral_add ht1 ht2]
  simp only [t1, t2, t3, t4, t5, t6, intervalIntegral.integral_const_mul]
  rw [integral_cos_zero_24, integral_exp_sin_mul_cos_zero, integral_sin_zero_24,
    integral_sin_sq_24]
  simp only [intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  ring

private lemma integral_sin_cube_pi_half :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 3) = 2 / 3 := by
  rw [integral_sin_pow]
  simp
  norm_num

private lemma integral_sin_mul_cos_sq_pi_half :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * Real.cos φ ^ 2) = 1 / 3 := by
  rw [integral_sin_mul_cos_sq]
  simp

private lemma cap_nonlog_integral (a : ℝ) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2),
      (-(Real.pi * a ^ 3 * Real.sin φ ^ 3)
        + 4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2)) =
      2 * Real.pi * a ^ 3 / 3 := by
  let f1 : ℝ → ℝ := fun φ => -(Real.pi * a ^ 3) * Real.sin φ ^ 3
  let f2 : ℝ → ℝ := fun φ => 4 * Real.pi * a ^ 3 * (Real.sin φ * Real.cos φ ^ 2)
  have hcongr : (∫ φ in (0 : ℝ)..(Real.pi / 2),
      -(Real.pi * a ^ 3 * Real.sin φ ^ 3)
        + 4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), f1 φ + f2 φ := by
    apply intervalIntegral.integral_congr
    intro φ _
    dsimp [f1, f2]
    ring
  have hf1 : Continuous f1 := by dsimp [f1]; fun_prop
  have hf2 : Continuous f2 := by dsimp [f2]; fun_prop
  have hi1 : IntervalIntegrable f1 volume (0 : ℝ) (Real.pi / 2) :=
    hf1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable f2 volume (0 : ℝ) (Real.pi / 2) :=
    hf2.intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_add hi1 hi2]
  simp only [f1, f2, intervalIntegral.integral_const_mul]
  rw [integral_sin_cube_pi_half, integral_sin_mul_cos_sq_pi_half]
  ring

private lemma cap_log_term_intervalIntegrable (a : ℝ) :
    IntervalIntegrable (fun φ : ℝ => a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ)
      volume (0 : ℝ) (Real.pi / 2) := by
  have hL : Continuous fun φ : ℝ => L24 a φ := L24_continuous a
  have h1 : Continuous fun φ : ℝ => a ^ 2 * Real.sin φ * Real.cos φ := by fun_prop
  exact (h1.mul hL).intervalIntegrable _ _

private lemma cap_log_integral_eq (a : ℝ) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2),
      a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2) := by
  let H : ℝ → ℝ → ℝ := fun φ θ =>
    a ^ 2 * Real.sin φ * Real.cos φ * Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)
  have hstep1 : (∫ φ in (0 : ℝ)..(Real.pi / 2),
        a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(2 * Real.pi), H φ θ := by
    apply intervalIntegral.integral_congr
    intro φ _
    unfold L24
    change a ^ 2 * Real.sin φ * Real.cos φ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a ^ 2 * Real.sin φ * Real.cos φ * Real.log (1 + (a * Real.sin φ * Real.sin θ) ^ 2)
    rw [← intervalIntegral.integral_const_mul]
  have hHcont : Continuous fun p : ℝ × ℝ => H p.1 p.2 := by
    have hlog : Continuous fun p : ℝ × ℝ =>
        Real.log (1 + (a * Real.sin p.1 * Real.sin p.2) ^ 2) := by
      apply continuous_log_one_add_sq
      fun_prop
    have hpre : Continuous fun p : ℝ × ℝ => a ^ 2 * Real.sin p.1 * Real.cos p.1 := by
      fun_prop
    exact hpre.mul hlog
  have hHintegrable : IntegrableOn (fun p : ℝ × ℝ => H p.1 p.2)
      (Set.uIoc (0 : ℝ) (Real.pi / 2) ×ˢ Set.uIoc (0 : ℝ) (2 * Real.pi)) := by
    have hK : IsCompact (Set.uIcc (0 : ℝ) (Real.pi / 2) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_uIcc.prod isCompact_uIcc
    have hIcc : IntegrableOn (fun p : ℝ × ℝ => H p.1 p.2)
        (Set.uIcc (0 : ℝ) (Real.pi / 2) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) volume :=
      hHcont.continuousOn.integrableOn_compact hK
    refine hIcc.mono_set ?_
    intro p hp
    exact ⟨uIoc_subset_uIcc hp.1, uIoc_subset_uIcc hp.2⟩
  have hstep2 : (∫ φ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), H φ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(Real.pi / 2), H φ θ :=
    intervalIntegral_intervalIntegral_swap (F := H) hHintegrable
  have hstep3 : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(Real.pi / 2), H φ θ) =
        ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2) := by
    intro θ
    have hg : Continuous fun r : ℝ => r * Real.log (1 + (r * Real.sin θ) ^ 2) := by
      have hlog : Continuous fun r : ℝ => Real.log (1 + (r * Real.sin θ) ^ 2) := by
        apply continuous_log_one_add_sq
        fun_prop
      exact continuous_id.mul hlog
    have h := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun φ : ℝ => a * Real.sin φ)
      (f' := fun φ : ℝ => a * Real.cos φ)
      (g := fun r : ℝ => r * Real.log (1 + (r * Real.sin θ) ^ 2))
      (by
        intro x _
        exact (Real.hasDerivAt_sin x).const_mul a)
      ((by fun_prop : Continuous fun x : ℝ => a * Real.cos x).continuousOn)
      hg
    have hcongr : (∫ φ in (0 : ℝ)..(Real.pi / 2), H φ θ) =
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          ((fun r : ℝ => r * Real.log (1 + (r * Real.sin θ) ^ 2)) ∘
            (fun φ : ℝ => a * Real.sin φ)) x * (a * Real.cos x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [H]
      simp only [Function.comp_def]
      ring
    rw [hcongr, h]
    simp
  calc
    (∫ φ in (0 : ℝ)..(Real.pi / 2),
        a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ)
        = ∫ φ in (0 : ℝ)..(Real.pi / 2),
            ∫ θ in (0 : ℝ)..(2 * Real.pi), H φ θ := hstep1
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ φ in (0 : ℝ)..(Real.pi / 2), H φ θ := hstep2
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2) := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact hstep3 θ

private lemma fluxBase24_eq (a : ℝ) :
    fluxBase24 a =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2)) := by
  have hdot : ∀ r θ : ℝ,
      dot3 (vecF24 (diskPoint24 r θ)) baseNormal24 =
        -Real.log (1 + (r * Real.sin θ) ^ 2) := by
    intro r θ
    simp [dot3, Fin.sum_univ_three, vecF24, diskPoint24, baseNormal24]
  have hinner : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..a, dot3 (vecF24 (diskPoint24 r θ)) baseNormal24 * r) =
        -(∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2)) := by
    intro θ
    calc
      (∫ r in (0 : ℝ)..a, dot3 (vecF24 (diskPoint24 r θ)) baseNormal24 * r)
          = ∫ r in (0 : ℝ)..a, -(r * Real.log (1 + (r * Real.sin θ) ^ 2)) := by
            apply intervalIntegral.integral_congr
            intro r _
            dsimp only
            rw [hdot r θ]
            ring
      _ = -(∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2)) :=
            intervalIntegral.integral_neg
  unfold fluxBase24
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..a, dot3 (vecF24 (diskPoint24 r θ)) baseNormal24 * r)
        = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            -(∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2)) := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact hinner θ
    _ = -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2)) :=
          intervalIntegral.integral_neg

private lemma fluxCap24_eq (a : ℝ) :
    fluxCap24 a = 2 * Real.pi * a ^ 3 / 3 +
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2) := by
  have hA : Continuous fun φ : ℝ =>
      -(Real.pi * a ^ 3 * Real.sin φ ^ 3) +
        4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2 := by fun_prop
  have hAint : IntervalIntegrable (fun φ : ℝ =>
      -(Real.pi * a ^ 3 * Real.sin φ ^ 3) +
        4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2)
      volume (0 : ℝ) (Real.pi / 2) := hA.intervalIntegrable _ _
  have hBint := cap_log_term_intervalIntegrable a
  calc
    fluxCap24 a
        = ∫ φ in (0 : ℝ)..(Real.pi / 2),
            ∫ θ in (0 : ℝ)..(2 * Real.pi), capIntegrand24 a θ φ :=
          fluxCap24_eq_swapped a
    _ = ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (-(Real.pi * a ^ 3 * Real.sin φ ^ 3)
            + 4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2
            + a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ) := by
          apply intervalIntegral.integral_congr
          intro φ _
          simpa [L24] using cap_theta_integral a φ
    _ = (∫ φ in (0 : ℝ)..(Real.pi / 2),
            (-(Real.pi * a ^ 3 * Real.sin φ ^ 3)
              + 4 * Real.pi * a ^ 3 * Real.sin φ * Real.cos φ ^ 2)) +
          ∫ φ in (0 : ℝ)..(Real.pi / 2),
            a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ := by
          rw [intervalIntegral.integral_add hAint hBint]
    _ = 2 * Real.pi * a ^ 3 / 3 +
          ∫ φ in (0 : ℝ)..(Real.pi / 2),
            a ^ 2 * Real.sin φ * Real.cos φ * L24 a φ := by
          rw [cap_nonlog_integral a]
    _ = 2 * Real.pi * a ^ 3 / 3 +
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ r in (0 : ℝ)..a, r * Real.log (1 + (r * Real.sin θ) ^ 2) := by
          rw [cap_log_integral_eq a]

theorem p2_4 : p2_4_stmt := by
  intro a _
  unfold flux24
  rw [fluxCap24_eq a, fluxBase24_eq a]
  ring

end

end awesome_exams.ma127.final.y2022_spring.p2_4
