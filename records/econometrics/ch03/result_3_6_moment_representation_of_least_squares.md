[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.6 moment representation of least squares)

**Depends on:** Definition (3.3 moment estimator), Definition (3.3 plug-in estimator), Definition (3.2 population linear projection), Definition 3.1

**Regime.** Sample analogues of the projection moments with an invertible regressor second-moment matrix.

**Delivers.** The plug-in moment estimator equals the least squares coefficient.

**Statement.**
The moment estimator of $\beta$ replaces the population moments in (3.1) with the sample moments:

$$
    \begin{aligned}
    \widehat{\beta} & =\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X Y} \cr
    & =\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \cr
    & =\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right)
    \end{aligned}
$$

which is identical with (3.11).

**Referenced equations:**

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (3.1)
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

**Proof.**
Alternatively, equation (3.1) writes the projection coefficient $\beta$ as an explicit function of the population moments $𝑸 _ {X Y}$ and $𝑸 _ {X X}$. Their moment estimators are the sample moments

$$
    \begin{aligned}
    & \widehat{𝑸} _ {X Y}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i} \cr
    & \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $(Y _ {i}, X _ {i}) \in ℝ \times ℝ^{k}$ ($1 \le i \le n$), and $𝑺 := \sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} \gt 0$ (necessitating $n \ge k$ since $\mathop{\mathrm{rank}}\nolimits(𝑺) \le \min(n, k){}$). Because $n \gt 0$, $\widehat{𝑸} _ {XX} = n^{-1}𝑺 \gt 0$ is nonsingular with $(n^{-1}𝑺)(n𝑺^{-1}) = 𝑰 _ {k}$, so unique two-sided inversion (`Definition (A.6 matrix rank nonsingularity and inverse)`) gives $\widehat{𝑸} _ {XX}^{-1} = n𝑺^{-1}$ and $\widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY} = (n𝑺^{-1})(n^{-1}\sum _ {i=1}^{n} X _ {i}Y _ {i}) = 𝑺^{-1}(\sum _ {i=1}^{n} X _ {i}Y _ {i})$, matching (3.11); equivalently, $\widehat{\beta}$ is the exact linear projection coefficient (3.1) of `Theorem 2.9` evaluated under the empirical probability distribution $\widehat{F} _ {n} = n^{-1}\sum _ {i=1}^{n}\delta _ {(Y _ {i}, X _ {i})}$.

**Note.** The sample moments introduced immediately before the statement are substituted and the two factors of sample size cancel in the statement's display. The sample moments used here are defined at the end of folio 67. Section 3.6 Solving for Least Squares with Multiple Regressors. Source passage: Ch_03/Ch_03.md, lines 228-238; proof lines 219-226; manuscript p. 68.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L232-L251)
