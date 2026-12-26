module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-4 的给定对象

原题面：设随机变量 $X\sim U(2,5)$，从该分布独立抽取三次观测，
问至少两次观测值小于 $4$ 的概率。选项：
(A) $\frac{20}{27}$、(B) $\frac{12}{27}$、(C) $\frac25$、(D) $\frac23$。

独立核算与答案：$[2,5]$ 上均匀分布的密度为 $1/3$，故
$$p=P(X<4)=\frac{4-2}{5-2}=\frac{2}{3}.$$
三次独立观测中“小于 $4$”的次数服从 $\mathrm{Bin}(3,p)$，于是
$$P(\text{至少两次}<4)=3p^2(1-p)+p^3
=3\cdot\frac49\cdot\frac13+\frac{8}{27}
=\frac{12+8}{27}=\frac{20}{27}.$$
故选 (A)。

建模约定：`uniform25_14` 为 $(2,5)$ 上归一化的均匀概率测度，
`sample3_14` 为其三次乘积测度；`countLess4_14` 统计三次观测中
小于 $4$ 的个数。
-/

/-- $(2,5)$ 上归一化的均匀概率测度（密度 $1/3$）。 -/
noncomputable def uniform25_14 : Measure ℝ :=
  ENNReal.ofReal ((1 : ℝ) / 3) • volume.restrict (Set.Ico (2 : ℝ) 5)

/-- 三次独立观测的乘积测度。 -/
noncomputable def sample3_14 : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => uniform25_14)

/-- 三次观测中取值小于 $4$ 的次数。 -/
noncomputable def countLess4_14 (x : Fin 3 → ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 => x i < 4)).card

end

end awesome_exams.ma212.midterm.y2022_fall.p1_4
