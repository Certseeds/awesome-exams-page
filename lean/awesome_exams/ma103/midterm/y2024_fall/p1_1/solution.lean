module

public import awesome_exams.ma103.midterm.y2024_fall.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_1

open scoped Matrix

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro m n h A hsurj
  choose f hf using hsurj
  let R : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => f (fun k => if k = j then 1 else 0) i
  refine ⟨R, ?_⟩
  apply Matrix.ext
  intro i j
  have hij := congrFun (hf (fun k => if k = j then 1 else 0)) i
  change (∑ k, A i k * f (fun k => if k = j then 1 else 0) k) = (if i = j then 1 else 0) at hij
  change (∑ k, A i k * f (fun k => if k = j then 1 else 0) k) = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  rw [hij, Matrix.one_apply]

end

end awesome_exams.ma103.midterm.y2024_fall.p1_1
