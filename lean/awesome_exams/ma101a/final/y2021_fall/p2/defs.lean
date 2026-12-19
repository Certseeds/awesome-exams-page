module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p2

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 2 题（计算定积分 2-a~2-c）的给定对象

原题面（二、计算下列定积分）：

- 2-a：$\int_0^\pi x\sin x\,dx$；
- 2-b：$\int_0^2 \frac{x^3}{1+x^2}\,dx$；
- 2-c：$\int_9^{2\pi}\sin^n x\,dx,\ n\in\mathbb N$。

关于 2-c 的说明：题面字面下界为 $9$，上界为 $2\pi\approx 6.283$，
下界大于上界；这可能是原题笔误（例如本意可能是 $0$），但为避免静默改动题面，
本题严格按字面 $9$ 与 $2\pi$ 形式化，并给出对所有 $n\in\mathbb N$ 都精确成立的原函数族 `F`。
由于区间方向为从 $9$ 到 $2\pi$，由 Newton–Leibniz 公式仍有
$$\int_9^{2\pi}\sin^n x\,dx = F_n(2\pi)-F_n(9).$$

原函数族 `F : ℕ → ℝ → ℝ` 由分部积分递推定义：
$$F_0(x)=x,\qquad F_1(x)=-\cos x,$$
$$F_{n+2}(x)=-\frac{\sin^{n+1}x\cos x}{n+2}+\frac{n+1}{n+2}F_n(x).$$
它满足 $F_n'(x)=\sin^n x$（对一切 $n:\mathbb N$ 与 $x:\mathbb R$）。
-/

/-- 2-c 中 $\sin^n$ 的原函数族，按分部积分递推定义。 -/
noncomputable def F : ℕ → ℝ → ℝ
  | 0, x => x
  | 1, x => -Real.cos x
  | n + 2, x =>
      -(Real.sin x) ^ (n + 1) * Real.cos x / ((n : ℝ) + 2) +
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * F n x

end

end awesome_exams.ma101a.final.y2021_fall.p2
