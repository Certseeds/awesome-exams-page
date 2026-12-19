module

public import awesome_exams.ma101a.final.y2025_fall.p7.statement

import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p7

open Filter MeasureTheory
open scoped Topology

public section

/-- 被积函数 $y\mapsto e^{\lfloor y\rfloor}$。 -/
private noncomputable def floorExp (y : ℝ) : ℝ :=
  Real.exp ((Int.floor y : ℤ) : ℝ)

private lemma monotone_floorExp : Monotone floorExp := by
  intro x y hxy
  simp only [floorExp]
  apply Real.exp_le_exp.mpr
  exact_mod_cast Int.floor_mono hxy

private lemma F_eq_int (x : ℝ) :
    F x = ∫ y in (0 : ℝ)..x, floorExp y := by
  simp only [F, floorExp]

private lemma floorExp_intervalIntegrable {a b : ℝ} :
    IntervalIntegrable floorExp volume a b :=
  monotone_floorExp.intervalIntegrable

private lemma F_zero : F 0 = 0 := by
  rw [F_eq_int]
  simp

/-- 在整数点 $N$ 处，$F(N)=\sum_{k=0}^{N-1}e^k=\dfrac{e^N-1}{e-1}$。 -/
private lemma F_nat (N : ℕ) :
    F (N : ℝ) = (Real.exp (N : ℝ) - 1) / (Real.exp 1 - 1) := by
  induction N with
  | zero => simp [F_zero]
  | succ N ih =>
    have hNat : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
      push_cast
      ring
    have hN_le : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hconst : ∀ y ∈ Set.Ioo (N : ℝ) ((N : ℝ) + 1),
        floorExp y = Real.exp (N : ℝ) := by
      intro y hy
      have hfloor : Int.floor y = (N : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor
        · exact_mod_cast le_of_lt hy.1
        · simpa using hy.2
      simp only [floorExp, hfloor, Int.cast_natCast]
    have hunt :
        (∫ y in (N : ℝ)..((N : ℝ) + 1), floorExp y) = Real.exp (N : ℝ) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hN_le hconst]
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := (N : ℝ)) (c := (N : ℝ) + 1)
      floorExp_intervalIntegrable floorExp_intervalIntegrable
    have hFs : F ((N : ℝ) + 1) = F (N : ℝ) + Real.exp (N : ℝ) := by
      rw [F_eq_int ((N : ℝ) + 1), F_eq_int (N : ℝ)]
      rw [← hadd, hunt]
    rw [hNat, hFs, ih]
    have he1pos : 0 < Real.exp 1 - 1 := by
      have h : 1 + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
      linarith
    field_simp [he1pos.ne']
    rw [Real.exp_add]
    ring

/-- 设 $t\ge1$，$m=\lfloor\ln t\rfloor$，则 $t\in[e^m,e^{m+1}]$ 且
$m\le\ln t<m+1$。 -/
private lemma floor_log_bounds {t : ℝ} (ht : 1 ≤ t) {m : ℕ}
    (hm : (m : ℤ) = Int.floor (Real.log t)) :
    Real.exp (m : ℝ) ≤ t ∧ t ≤ Real.exp ((m : ℝ) + 1) ∧
      (m : ℝ) ≤ Real.log t ∧ Real.log t < (m : ℝ) + 1 := by
  have htpos : 0 < t := by linarith
  have hm_real : (m : ℝ) = (Int.floor (Real.log t) : ℝ) := by
    exact_mod_cast hm
  have hmlog : (m : ℝ) ≤ Real.log t := by
    have h := Int.floor_le (Real.log t)
    rwa [← hm_real] at h
  have hlogm : Real.log t < (m : ℝ) + 1 := by
    have h := Int.lt_floor_add_one (Real.log t)
    rw [← hm_real] at h
    exact h
  have htm : Real.exp (m : ℝ) ≤ t := by
    calc
      Real.exp (m : ℝ) ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hmlog
      _ = t := Real.exp_log htpos
  have htM : t ≤ Real.exp ((m : ℝ) + 1) := by
    calc
      t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
      _ ≤ Real.exp ((m : ℝ) + 1) := Real.exp_le_exp.mpr hlogm.le
  exact ⟨htm, htM, hmlog, hlogm⟩

/-- 在 $t\in[e^m,e^{m+1}]$ 时，$x=m+1$ 是 $F(x)-tx$ 在 $x\ge0$ 上的最小值点。 -/
private lemma le_F_sub (m : ℕ) {t : ℝ}
    (htm : Real.exp (m : ℝ) ≤ t)
    (htM : t ≤ Real.exp ((m : ℝ) + 1)) :
    ∀ x ∈ Set.Ici (0 : ℝ),
      F ((m : ℝ) + 1) - t * ((m : ℝ) + 1) ≤ F x - t * x := by
  intro x hx0
  let M : ℝ := (m : ℝ) + 1
  have hM_cast_int : M = ((m : ℤ) : ℝ) + 1 := by
    simp only [M]
    push_cast
    ring
  have hM_cast_int' : (((m : ℤ) + 1 : ℤ) : ℝ) = M := by
    simp only [M]
    push_cast
    ring
  rcases le_total x M with hxM | hMx
  · -- x ≤ M
    have hsplit : F M = F x + ∫ y in x..M, floorExp y := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := x) (c := M)
        floorExp_intervalIntegrable floorExp_intervalIntegrable
      rw [F_eq_int M, F_eq_int x]
      exact hadd.symm
    have hbound_int : (∫ y in x..M, floorExp y) ≤ t * (M - x) := by
      have hpoint : ∀ y ∈ Set.Ioo x M, floorExp y ≤ t := by
        intro y hy
        have hyM : y < M := hy.2
        have hfloor_le : Int.floor y ≤ (m : ℤ) := by
          rw [Int.floor_le_iff]
          rw [hM_cast_int] at hyM
          exact hyM
        have hfloor_le_R : ((Int.floor y : ℤ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hfloor_le
        calc
          floorExp y = Real.exp ((Int.floor y : ℤ) : ℝ) := rfl
          _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hfloor_le_R
          _ ≤ t := htm
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo
        (a := x) (b := M) hxM floorExp_intervalIntegrable
        (intervalIntegrable_const (c := t) :
          IntervalIntegrable (fun _ : ℝ => t) volume x M)
        hpoint
      have hconst : (∫ y in x..M, t) = t * (M - x) := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
        ring
      rw [← hconst]
      exact hmono
    have hI' : (∫ y in x..M, floorExp y) ≤ t * M - t * x := by
      have hMx : t * M - t * x = t * (M - x) := by ring
      linarith [hbound_int, hMx]
    linarith [hsplit, hI']
  · -- M ≤ x
    have hsplit : F x = F M + ∫ y in M..x, floorExp y := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := M) (c := x)
        floorExp_intervalIntegrable floorExp_intervalIntegrable
      rw [F_eq_int x, F_eq_int M]
      exact hadd.symm
    have hbound_int : t * (x - M) ≤ ∫ y in M..x, floorExp y := by
      have hpoint : ∀ y ∈ Set.Icc M x, t ≤ floorExp y := by
        intro y hy
        have hMle_y : M ≤ y := hy.1
        have hfloor_ge : (m : ℤ) + 1 ≤ Int.floor y := by
          rw [Int.le_floor]
          rw [hM_cast_int']
          exact hMle_y
        have hfloor_ge_R : (m : ℝ) + 1 ≤ ((Int.floor y : ℤ) : ℝ) := by
          have h2 : (((m : ℤ) + 1 : ℤ) : ℝ) ≤ ((Int.floor y : ℤ) : ℝ) := by
            exact_mod_cast hfloor_ge
          simpa using h2
        calc
          t ≤ Real.exp ((m : ℝ) + 1) := htM
          _ ≤ Real.exp ((Int.floor y : ℤ) : ℝ) := Real.exp_le_exp.mpr hfloor_ge_R
      have hmono := intervalIntegral.integral_mono_on hMx
        (intervalIntegrable_const (c := t) :
          IntervalIntegrable (fun _ : ℝ => t) volume M x)
        floorExp_intervalIntegrable hpoint
      have hconst : (∫ y in M..x, t) = (x - M) * t := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
      calc
        t * (x - M) = (x - M) * t := by ring
        _ = ∫ y in M..x, t := hconst.symm
        _ ≤ ∫ y in M..x, floorExp y := hmono
    have hI' : t * x - t * M ≤ ∫ y in M..x, floorExp y := by
      have hxM' : t * x - t * M = t * (x - M) := by ring
      linarith [hbound_int, hxM']
    linarith [hsplit, hI']

/-- 当 $t\ge1$ 时，$G(t)=F(m+1)-t(m+1)$，其中 $m=\lfloor\ln t\rfloor$；
再利用 $F(m+1)$ 的整数点公式。 -/
private lemma G_eq {t : ℝ} (ht : 1 ≤ t) {m : ℕ}
    (hm : (m : ℤ) = Int.floor (Real.log t)) :
    G t = (Real.exp ((m : ℝ) + 1) - 1) / (Real.exp 1 - 1) -
      t * ((m : ℝ) + 1) := by
  obtain ⟨htm, htM, _hmlog, _hlogm⟩ := floor_log_bounds ht hm
  have hmem : F ((m : ℝ) + 1) - t * ((m : ℝ) + 1) ∈
      (fun x : ℝ => F x - t * x) '' Set.Ici (0 : ℝ) := by
    refine ⟨(m : ℝ) + 1, ?_, rfl⟩
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    change (0 : ℝ) ≤ (m : ℝ) + 1
    linarith
  have hlower : ∀ b ∈ (fun x : ℝ => F x - t * x) '' Set.Ici (0 : ℝ),
      F ((m : ℝ) + 1) - t * ((m : ℝ) + 1) ≤ b := by
    rintro b ⟨x, hx, rfl⟩
    exact le_F_sub m htm htM x hx
  have hbdd : BddBelow ((fun x : ℝ => F x - t * x) '' Set.Ici (0 : ℝ)) :=
    ⟨F ((m : ℝ) + 1) - t * ((m : ℝ) + 1), hlower⟩
  have hGval : G t = F ((m : ℝ) + 1) - t * ((m : ℝ) + 1) := by
    unfold G
    exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ hlower)
  have hFval : F ((m : ℝ) + 1) =
      (Real.exp ((m : ℝ) + 1) - 1) / (Real.exp 1 - 1) := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      push_cast
      ring
    rw [← hcast]
    exact F_nat (m + 1)
  rw [hGval, hFval]

/-- 第 7 题：由 $G(t)$ 的分段线性凸结构得到
$G(t)=F(\lfloor\ln t\rfloor+1)-t(\lfloor\ln t\rfloor+1)$，
再估计 $\frac{G(t)}{t\ln t}\to-1$。 -/
theorem p7 : p7_stmt := by
  change Tendsto (fun t : ℝ => G t / (t * Real.log t)) atTop (𝓝 (-1))
  have he1pos : 0 < Real.exp 1 - 1 := by
    have h : 1 + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
    linarith
  let C : ℝ := Real.exp 1 / (Real.exp 1 - 1) + 1
  have hbound : ∀ᶠ t : ℝ in atTop,
      (0 : ℝ) ≤ |G t / (t * Real.log t) - (-1)| ∧
      |G t / (t * Real.log t) - (-1)| ≤ C / Real.log t := by
    refine Filter.eventually_atTop.mpr ⟨Real.exp 1, ?_⟩
    intro t ht
    have he1 : 1 ≤ Real.exp 1 := by
      have h : 1 + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
      linarith
    have ht1 : 1 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have hs1 : 1 ≤ Real.log t := by
      have h := Real.log_le_log (Real.exp_pos 1) ht
      simpa using h
    have hspos : 0 < Real.log t := by linarith
    let m := (Int.floor (Real.log t)).toNat
    have hm_int : (m : ℤ) = Int.floor (Real.log t) :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.log_nonneg ht1))
    obtain ⟨htm, htM, hmlog, hlogm⟩ := floor_log_bounds ht1 hm_int
    have hGm := G_eq ht1 hm_int
    let M : ℝ := (m : ℝ) + 1
    have hM_nonneg : 0 ≤ M := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      simp only [M]
      linarith
    have hA_nonneg : 0 ≤ Real.exp M - 1 := by
      have h1 : 1 ≤ Real.exp M := Real.one_le_exp hM_nonneg
      linarith
    have hexpM_le : Real.exp M ≤ t * Real.exp 1 := by
      have hMexpr : Real.exp M = Real.exp (m : ℝ) * Real.exp 1 := by
        simp only [M]
        rw [Real.exp_add]
      rw [hMexpr]
      exact mul_le_mul_of_nonneg_right htm (Real.exp_pos 1).le
    -- 代数分解
    have hR_eq : G t / (t * Real.log t) - (-1) =
        (Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t)) +
          (Real.log t - M) / Real.log t := by
      rw [hGm]
      simp only [M]
      field_simp [htpos.ne', hspos.ne', he1pos.ne']
      ring
    have hterm1_nonneg :
        0 ≤ (Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t)) :=
      div_nonneg hA_nonneg
        (mul_nonneg he1pos.le (mul_pos htpos hspos).le)
    have hterm1_le :
        (Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t)) ≤
          Real.exp 1 / ((Real.exp 1 - 1) * Real.log t) := by
      have hdenpos : 0 < (Real.exp 1 - 1) * (t * Real.log t) :=
        mul_pos he1pos (mul_pos htpos hspos)
      calc
        (Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t))
            ≤ Real.exp M / ((Real.exp 1 - 1) * (t * Real.log t)) := by
              apply div_le_div_of_nonneg_right _ hdenpos.le
              linarith [Real.exp_pos M]
        _ ≤ (t * Real.exp 1) / ((Real.exp 1 - 1) * (t * Real.log t)) := by
              exact div_le_div_of_nonneg_right hexpM_le hdenpos.le
        _ = Real.exp 1 / ((Real.exp 1 - 1) * Real.log t) := by
              field_simp [htpos.ne']
    have hterm2_abs :
        |(Real.log t - M) / Real.log t| ≤ 1 / Real.log t := by
      have h_abs_M : |Real.log t - M| ≤ 1 := by
        have hM_eq : M = (m : ℝ) + 1 := rfl
        have hpos : 0 ≤ M - Real.log t := by
          simp only [M]
          linarith
        have hle : M - Real.log t ≤ 1 := by
          simp only [M]
          linarith
        rw [abs_sub_comm, abs_of_nonneg hpos]
        exact hle
      rw [abs_div, abs_of_pos hspos]
      exact div_le_div_of_nonneg_right h_abs_M hspos.le
    have hR_abs_le :
        |G t / (t * Real.log t) - (-1)| ≤
          Real.exp 1 / ((Real.exp 1 - 1) * Real.log t) + 1 / Real.log t := by
      calc
        |G t / (t * Real.log t) - (-1)|
            = |(Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t)) +
                (Real.log t - M) / Real.log t| := by rw [hR_eq]
        _ ≤ |(Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t))| +
              |(Real.log t - M) / Real.log t| := abs_add_le _ _
        _ = (Real.exp M - 1) / ((Real.exp 1 - 1) * (t * Real.log t)) +
              |(Real.log t - M) / Real.log t| := by
              rw [abs_of_nonneg hterm1_nonneg]
        _ ≤ Real.exp 1 / ((Real.exp 1 - 1) * Real.log t) +
              1 / Real.log t := add_le_add hterm1_le hterm2_abs
    have hC_eq :
        Real.exp 1 / ((Real.exp 1 - 1) * Real.log t) + 1 / Real.log t =
          C / Real.log t := by
      simp only [C]
      field_simp [hspos.ne', he1pos.ne']
    exact ⟨abs_nonneg _, by rwa [hC_eq] at hR_abs_le⟩
  have hlim : Tendsto (fun t : ℝ => C / Real.log t) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using h
  have hnorm_lim :
      Tendsto (fun t : ℝ => |G t / (t * Real.log t) - (-1)|) atTop (𝓝 0) :=
    squeeze_zero' (hbound.mono fun _ ht => ht.1) (hbound.mono fun _ ht => ht.2) hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hnorm_lim

end

end awesome_exams.ma101a.final.y2025_fall.p7
