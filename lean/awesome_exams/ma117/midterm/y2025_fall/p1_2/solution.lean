module

public import awesome_exams.ma117.midterm.y2025_fall.p1_2.statement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_2

open Filter Topology

public section

private noncomputable def hroot (u : ℝ) : ℝ :=
  (1 - Real.sqrt (1 + 4 * u)) / 2

private lemma hroot_sq_sub (u : ℝ) (hu : -1 / 4 ≤ u) :
    hroot u ^ 2 - hroot u = u := by
  unfold hroot
  have hs : Real.sqrt (1 + 4 * u) ^ 2 = 1 + 4 * u := Real.sq_sqrt (by linarith)
  field_simp
  nlinarith [hs]

theorem p1_2 : p1_2_stmt := by
  intro f hf0 ⟨L, hL⟩
  have hbound_ev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), -1 / 4 < u := by
    have hmem : Set.Ioi (-1 / 4 : ℝ) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioi.mem_nhds (by norm_num)
    exact nhdsWithin_le_nhds hmem
  have hroot_cont : Continuous hroot := by
    unfold hroot
    fun_prop
  have hroot_tendsto : Tendsto hroot (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := hroot_cont.tendsto (0 : ℝ)
      have hzero : hroot 0 = 0 := by
        unfold hroot
        norm_num [Real.sqrt_one]
      rw [hzero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hbound_ev, self_mem_nhdsWithin] with u hu hune
      intro hzero
      have hs := hroot_sq_sub u hu.le
      rw [hzero] at hs
      have hu0 : u = 0 := by simpa using hs.symm
      have hu_ne : u ≠ 0 := by simpa using hune
      exact hu_ne hu0
  have hcomp : Tendsto (fun u : ℝ => f (hroot u ^ 2 - hroot u) / hroot u)
      (𝓝[≠] (0 : ℝ)) (𝓝 L) := hL.comp hroot_tendsto
  have hroot_minus : Tendsto (fun u : ℝ => hroot u - 1) (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    have h0 : Tendsto hroot (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      hroot_tendsto.mono_right nhdsWithin_le_nhds
    have h1 := h0.sub_const (1 : ℝ)
    simpa using h1
  have hdiv : Tendsto (fun u : ℝ =>
      (f (hroot u ^ 2 - hroot u) / hroot u) / (hroot u - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (L / (-1))) :=
    hcomp.div hroot_minus (by norm_num)
  have hroot_rel : (fun u : ℝ => f u / u) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun u : ℝ => (f (hroot u ^ 2 - hroot u) / hroot u) / (hroot u - 1)) := by
    filter_upwards [hbound_ev, self_mem_nhdsWithin] with u hu hune
    have hu_ne : u ≠ 0 := by simpa using hune
    have hid : hroot u ^ 2 - hroot u = u := hroot_sq_sub u hu.le
    have hne0 : hroot u ≠ 0 := by
      intro h0
      have : u = 0 := by rw [← hid, h0]; norm_num
      exact hu_ne this
    have hne1 : hroot u - 1 ≠ 0 := by
      intro h0
      have h1 : hroot u = 1 := by linarith
      have : u = 0 := by rw [← hid, h1]; norm_num
      exact hu_ne this
    rw [hid]
    field_simp [hne0, hne1, hu_ne]
    have hmul : hroot u * (hroot u - 1) = u := by
      calc hroot u * (hroot u - 1) = hroot u ^ 2 - hroot u := by ring
        _ = u := hid
    rw [mul_assoc, hmul]
  have hlim : Tendsto (fun u : ℝ => f u / u) (𝓝[≠] (0 : ℝ)) (𝓝 (-L)) := by
    have hdiv' : Tendsto (fun u : ℝ =>
        (f (hroot u ^ 2 - hroot u) / hroot u) / (hroot u - 1))
        (𝓝[≠] (0 : ℝ)) (𝓝 (-L)) := by
      rw [show L / (-1) = -L by ring] at hdiv
      exact hdiv
    exact hdiv'.congr' hroot_rel.symm
  have hderiv : HasDerivAt f (-L) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [hf0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hlim
  exact hderiv.differentiableAt

end

end awesome_exams.ma117.midterm.y2025_fall.p1_2
