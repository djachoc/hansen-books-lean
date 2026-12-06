[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.5 scalar least squares coefficient)

**Depends on:** Definition 3.1

**Regime.** Deterministic scalar regression through the origin with a positive sum of squared regressors.

**Delivers.** The ratio of the sample cross-product to the regressor sum of squares minimizes squared error.

**Statement.**
Thus the minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ is

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} X _ {i} Y _ {i}}{\sum _ {i=1}^{n} X _ {i}^{2}} . \qquad (3.7)
$$

Technically, the estimator $\widehat{\beta}$ in (3.7) only exists if the denominator is non-zero. Since it is a sum of squares it is necessarily non-negative. Thus $\widehat{\beta}$ exists if $\sum _ {i=1}^{n} X _ {i}^{2}\gt0$.

**Proof.**
The sum of squared errors is the function

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i} \beta\right)^{2}=\left(\sum _ {i=1}^{n} \mkern0mu Y _ {i}^{2}\right)-2 \beta\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right)+\beta^{2}\left(\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right) .
$$

The OLS estimator $\widehat{\beta}$ minimizes this function. From elementary algebra we know that the minimizer of the quadratic function $a-2 b x+c x^{2}$ is $x=b / c$.

**Note (addendum).** Mathematical completion (valid proof of global unique minimization and degenerate counterexample): Assume $n \ge 1$, real pairs $(Y _ {i}, X _ {i}) \in ℝ \times ℝ$ ($1 \le i \le n$), and $c := \sum _ {i=1}^{n} X _ {i}^{2} \gt 0$ (equivalently $(X _ {1}, \dots, X _ {n})^{\prime} \ne 𝟎 _ {n}$). Setting $a := \sum _ {i=1}^{n} Y _ {i}^{2}$, $b := \sum _ {i=1}^{n} X _ {i}Y _ {i}$, and $\widehat{\beta} := b/c$, completing the square yields $\mathop{\mathrm{SSE}}\nolimits(\beta) = a - 2b\beta + c\beta^{2} = (a - b^{2}/c) + c(\beta - \widehat{\beta})^{2} = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) + (\sum _ {i=1}^{n} X _ {i}^{2})(\beta - \widehat{\beta})^{2}$ for every $\beta \in ℝ$. Because $c \gt 0$ and $(\beta - \widehat{\beta})^{2} \gt 0$ for all $\beta \ne \widehat{\beta}$, $\mathop{\mathrm{SSE}}\nolimits(\beta) \gt \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})$ strictly for all $\beta \ne \widehat{\beta}$, proving without calculus that $\widehat{\beta} = (\sum _ {i=1}^{n} X _ {i}Y _ {i})/(\sum _ {i=1}^{n} X _ {i}^{2})$ is the **unique** global minimizer on $ℝ$ with minimized value $\mathop{\mathrm{SSE}}\nolimits(\widehat{\beta}) = \sum _ {i=1}^{n} Y _ {i}^{2} - (\sum _ {i=1}^{n} X _ {i}Y _ {i})^{2}/(\sum _ {i=1}^{n} X _ {i}^{2}) \ge 0$ (recovering `Result (Schwarz Inequality B.12)`). Dropping $\sum _ {i=1}^{n} X _ {i}^{2} \gt 0$ falsifies uniqueness and (3.7): if $X _ {1} = \dots = X _ {n} = 0$, then $\mathop{\mathrm{SSE}}\nolimits(\beta) \equiv \sum _ {i=1}^{n} Y _ {i}^{2}$ is constant so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ} \mathop{\mathrm{SSE}}\nolimits(\beta) = ℝ$, while (3.7) is ${0}/0$ undefined.

**Note.** Section 3.5 expands the objective and identifies the minimizer of the scalar quadratic immediately before (3.7). Section 3.5 Solving for Least Squares with One Regressor. Source passage: Ch_03/Ch_03.md, lines 139-143, 160-160; proof lines 130-134, 138-138; manuscript p. 64-65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L148-L184)
