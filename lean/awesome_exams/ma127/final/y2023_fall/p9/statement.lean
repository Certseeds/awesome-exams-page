module

public import awesome_exams.ma127.final.y2023_fall.p9.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p9

@[expose] public section

/-!
# MA127 2023 秋 期末 第九题

题面：求向量场
$\mathbf F=e^{y+2z}(\mathbf i+x\,\mathbf j+2x\,\mathbf k)$
沿曲面 $x^2+2y^2+3z^2=3$ 与平面 $x+y+z=0$ 的交线，
从点 $A(1,-1,0)$ 到点 $B(-1,1,0)$ 的曲线所做的功。

独立核算：$\mathbf F=(e^{y+2z},\ xe^{y+2z},\ 2xe^{y+2z})$
是保守场，势函数可取
$$\varphi(x,y,z)=x e^{y+2z},$$
因为 $\varphi_x=e^{y+2z}$、$\varphi_y=xe^{y+2z}$、
$\varphi_z=2xe^{y+2z}$ 恰为 $\mathbf F$ 的三个分量。
由线积分基本定理，沿任意从 $A$ 到 $B$ 的曲线（特别地，沿给定两曲面的交线）
所做的功为
$$\int_C \mathbf F\cdot d\mathbf r
 =\varphi(B)-\varphi(A)
 =(-1)e^{1}-1\cdot e^{-1}
 =-e-e^{-1}.$$
（交线上的两条连接 $A,B$ 的弧给出相同结果，因为场是保守场。）
`curve9` 显式给出其中一条满足两曲面方程的交线弧，用于保证非空性；
命题同时对任意位于交线上的光滑曲线断言同一数值。
-/

/-- 第九题：`phi9` 是势函数；显式曲线 `curve9` 位于两曲面交线上连接
$A$ 到 $B$，且沿任意此类光滑曲线从 $A$ 到 $B$ 的曲线积分
（功）都等于 $-e-e^{-1}$。 -/
abbrev p9_stmt : Prop :=
  IsPotential9 phi9 ∧
    curve9 0 = start9 ∧
      curve9 Real.pi = end9 ∧
        (∀ t : ℝ,
          curve9 t 0 ^ 2 + 2 * curve9 t 1 ^ 2 + 3 * curve9 t 2 ^ 2 = 3 ∧
            curve9 t 0 + curve9 t 1 + curve9 t 2 = 0) ∧
          lineIntegral9 curve9 0 Real.pi = -Real.exp 1 - Real.exp (-1) ∧
            ∀ (γ : ℝ → P3) (a b : ℝ),
              a < b →
                ContDiff ℝ 1 γ →
                  γ a = start9 →
                    γ b = end9 →
                      (∀ t ∈ Set.Icc a b,
                        γ t 0 ^ 2 + 2 * γ t 1 ^ 2 + 3 * γ t 2 ^ 2 = 3 ∧
                          γ t 0 + γ t 1 + γ t 2 = 0) →
                        lineIntegral9 γ a b = -Real.exp 1 - Real.exp (-1)

end

end awesome_exams.ma127.final.y2023_fall.p9
