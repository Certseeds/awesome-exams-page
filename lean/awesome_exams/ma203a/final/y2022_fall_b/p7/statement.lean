module

public import awesome_exams.ma203a.final.y2022_fall_b.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p7

@[expose] public section

/-!
数学依据说明：
- 由 `DifferentiableOn ℝ (F n) (Set.Icc a b)` 可得 `F n` 在 `[a, b]` 上连续，
  且在开区间 `(a, b)` 内每点可导（因 `Ioo a b` 为 `Icc a b` 的内点邻域），满足拉格朗日中值定理条件。
- 由导数一致有界得所有 `F n` 在 `[a, b]` 上共享同一 Lipschitz 常数（等度连续）；
  再用 `[a, b]` 上的有限均匀网格点与逐点收敛即可得一致收敛。
-/

/-- 第七题命题：闭区间 `[a, b]`（`a ≤ b`）上可微、逐点收敛于 `L` 且导函数列一致有界的函数列 `F`
在 `[a, b]` 上一致收敛于 `L`。 -/
abbrev p7_stmt : Prop :=
  ∀ (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (a b : ℝ), a ≤ b →
    (∀ n : ℕ, DifferentiableOn ℝ (F n) (Set.Icc a b)) →
    DerivUniformlyBoundedOn F (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, Filter.Tendsto (fun n : ℕ => F n x) Filter.atTop (nhds (L x))) →
    TendstoUniformlyOn F L Filter.atTop (Set.Icc a b)

end

end awesome_exams.ma203a.final.y2022_fall_b.p7
