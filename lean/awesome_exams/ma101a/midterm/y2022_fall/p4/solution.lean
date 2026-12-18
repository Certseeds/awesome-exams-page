module

public import awesome_exams.ma101a.midterm.y2022_fall.p4.statement
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p4

open Filter
open scoped Topology

public section

/-- 第 4 题：在开区间上连续、非负且两端极限为 0 的函数必在开区间内取到最大值。 -/
theorem p4 : p4_stmt := by
  intro a b hab f hcont hnonneg ha hb
  -- 把 `f` 在开区间外延拓为 `0`，得到闭区间 `[a,b]` 上的连续函数 `F`
  let F : ℝ → ℝ := fun x => if x ∈ Set.Ioo a b then f x else 0
  have hF_mem : ∀ x ∈ Set.Ioo a b, F x = f x := by
    intro x hx
    change (if x ∈ Set.Ioo a b then f x else 0) = f x
    exact ite_eq_left hx
  have hF_out : ∀ x, x ∉ Set.Ioo a b → F x = 0 := by
    intro x hx
    change (if x ∈ Set.Ioo a b then f x else 0) = 0
    exact ite_eq_right hx
  -- `F` 在左端点 `a` 处右连续
  have hF_left : ContinuousWithinAt F (Set.Icc a b) a := by
    have hFa : F a = 0 := by
      apply hF_out
      simp
    have hcont_Ici : ContinuousWithinAt F (Set.Ici a) a := by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto F (𝓝[>] a) (𝓝 (F a))
      rw [hFa]
      have heq : f =ᶠ[𝓝[>] a] F := by
        filter_upwards [Ioo_mem_nhdsGT hab] with x hx
        exact (hF_mem x hx).symm
      exact ha.congr' heq
    change Tendsto F (𝓝[Set.Icc a b] a) (𝓝 (F a))
    rw [nhdsWithin_Icc_eq_nhdsGE hab]
    exact hcont_Ici
  -- `F` 在右端点 `b` 处左连续
  have hF_right : ContinuousWithinAt F (Set.Icc a b) b := by
    have hFb : F b = 0 := by
      apply hF_out
      simp
    have hcont_Iic : ContinuousWithinAt F (Set.Iic b) b := by
      rw [← continuousWithinAt_Iio_iff_Iic]
      change Tendsto F (𝓝[<] b) (𝓝 (F b))
      rw [hFb]
      have heq : f =ᶠ[𝓝[<] b] F := by
        filter_upwards [Ioo_mem_nhdsLT hab] with x hx
        exact (hF_mem x hx).symm
      exact hb.congr' heq
    change Tendsto F (𝓝[Set.Icc a b] b) (𝓝 (F b))
    rw [nhdsWithin_Icc_eq_nhdsLE hab]
    exact hcont_Iic
  -- 内点处 `F` 与 `f` 局部一致，故连续
  have hF_int : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt F (Set.Icc a b) x := by
    intro x hx
    have hopen : Set.Ioo a b ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hfx : ContinuousAt f x := hcont.continuousAt hopen
    have heq : f =ᶠ[𝓝 x] F := by
      filter_upwards [hopen] with y hy
      exact (hF_mem y hy).symm
    exact (hfx.congr heq).continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    intro x hx
    rcases hx with ⟨hax, hxb⟩
    by_cases hxa : x = a
    · rw [hxa]; exact hF_left
    · have hxa' : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
      by_cases hxb' : x = b
      · rw [hxb']; exact hF_right
      · exact hF_int x ⟨hxa', lt_of_le_of_ne hxb hxb'⟩
  -- 紧区间 `[a,b]` 上连续函数 `F` 取到最大值
  obtain ⟨x0, hx0, hmax⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hF_cont
  rw [isMaxOn_iff] at hmax
  by_cases hx0int : x0 ∈ Set.Ioo a b
  · -- 最大值点在开区间内，直接取 `ξ = x0`
    refine ⟨x0, hx0int, fun x hx => ?_⟩
    have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have h := hmax x hxIcc
    rw [hF_mem x hx, hF_mem x0 hx0int] at h
    exact h
  · -- 最大值点只能在端点，此时 `F x0 = 0`，由非负性知 `f` 在开区间上恒为 0
    have hF0 : F x0 = 0 := hF_out x0 hx0int
    have hzero : ∀ x ∈ Set.Ioo a b, f x = 0 := by
      intro x hx
      have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
      have hle : f x ≤ 0 := by
        have h := hmax x hxIcc
        rw [hF0, hF_mem x hx] at h
        exact h
      exact le_antisymm hle (hnonneg x hx)
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
    have hx0' : f x = 0 := hzero x hx
    have hξ0 : f ((a + b) / 2) = 0 := hzero _ ⟨by linarith, by linarith⟩
    linarith

end

end awesome_exams.ma101a.midterm.y2022_fall.p4
