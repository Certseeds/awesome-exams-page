module

public import awesome_exams.ma111.midterm.y2024_spring.p5.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p5

public section

universe u v

/-- 第 5-1 题：自然映射 $l : \mathrm{id} \Rightarrow (-)^{**}$ 对所有 `K`-线性映射
`f : M →ₗ[K] N` 自然，即 `l_N ∘ f = f** ∘ l_M`。 -/
theorem p5_1 : p5_1_stmt.{u, v} := by
  intro K _ M _ _ N _ _ f
  ext m ψ
  simp [lM, doubleDual, LinearMap.dualMap_apply, Module.Dual.eval_apply]

/-- 第 5-2 题：对 `M` 的任意基 `b` 及对偶基 `b*`，有 `l_M(b_i) = b_i**`。 -/
theorem p5_2 : p5_2_stmt.{u, v} := by
  intro K _ M _ _ d b i
  apply b.dualBasis.ext
  intro j
  simp [lM, Module.Dual.eval_apply]

/-- 第 5 题整题：5-1 与 5-2。 -/
theorem p5 : p5_stmt.{u, v} := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p5
