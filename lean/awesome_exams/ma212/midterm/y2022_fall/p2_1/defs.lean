module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-1 的给定对象

原题面：将 3 本书随机放入 4 个抽屉，问 3 本书在同一个抽屉中的概率。

独立核算与答案：每本书可等可能地放入 4 个抽屉之一，共有
$4^3=64$ 种等可能结果；三本书在同一抽屉有 4 种结果，故
$$P=\frac{4}{4^3}=\frac{1}{16}.$$

建模约定：以函数 $f:\mathrm{Fin}\,3\to\mathrm{Fin}\,4$ 表示三本书的
抽屉编号，在所有此类函数上取均匀测度。
-/

/-- 3 本书放入 4 个抽屉的等可能分配测度。 -/
noncomputable def placeMeasure21 : Measure (Fin 3 → Fin 4) :=
  Measure.uniformOfFinset Finset.univ

end

end awesome_exams.ma212.midterm.y2022_fall.p2_1
