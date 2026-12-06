[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.27 empirical projection coefficient)

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.10 bootstrap probability and expectation)

**Regime.** Pairs drawn from the empirical distribution, invertible original sample design matrix.

**Delivers.** OLS equals the bootstrap population projection coefficient and the bootstrap errors are observed residuals.

**Statement.**
We see that the true value in the bootstrap distribution is the least squares estimator $\widehat{\beta}$.

The bootstrap observations satisfy the projection equation

$$
    \begin{aligned}
    Y _ {i}^{\ast} & =X _ {i}^{\ast \prime} \widehat{\beta}+e _ {i}^{\ast}  \qquad (10.33)\cr
    𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}\right] & =0 .
    \end{aligned}
$$

For each bootstrap pair $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)=\left(Y _ {j}, X _ {j}\right)$ the true error $e _ {i}^{\ast}=\widehat{e} _ {j}$ equals the least squares residual from the original dataset. This is because each bootstrap pair corresponds to an actual observation.

**Proof.**
What is the nature of the bootstrap distribution of $\widehat{\beta}^{\ast}$ ? It is useful to start with the distribution of the bootstrap observations $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)$, which is the discrete distribution which puts mass ${1} / n$ on each observation pair $\left(Y _ {i}, X _ {i}\right)$. The bootstrap universe can be thought of as the empirical scatter plot of the observations. The true value of the projection coefficient in this bootstrap universe is

$$
    \left(𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu X _ {i}^{\ast \prime}\right]\right)^{-1}\left(𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu Y _ {i}^{\ast}\right]\right)=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{\beta} .
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.27 empirical projection coefficient)`): Assuming $𝑿'𝑿 = \sum _ {j=1}^n X _ j X _ j' \gt 0$ on the observed sample, conditional expectation under $P _ n$ yields $𝔼^\ast[X _ i^\ast X _ i^{\ast\prime}] = \frac{1}{n}𝑿'𝑿 \gt 0$, $𝔼^\ast[X _ i^\ast Y _ i^\ast] = \frac{1}{n}𝑿'𝒀$, and for $e _ i^\ast = Y _ i^\ast - X _ i^{\ast\prime}\widehat{\beta} = \widehat{e} _ {I _ i^\ast}$, the sample OLS normal equations $𝑿'\widehat{𝒆} = 0$ (`Theorem 3.2`) give $𝔼^\ast[X _ i^\ast e _ i^\ast] = \frac{1}{n}\sum _ {j=1}^n X _ j \widehat{e} _ j = 0$ identically! Crucially, note that while pairs bootstrap satisfies the **linear projection** orthogonality $𝔼^\ast[X _ i^\ast e _ i^\ast] = 0$, it generally **violates the conditional mean restriction $𝔼^\ast[e _ i^\ast \mid X _ i^\ast] = 0$**: if $X _ 1, \dots, X _ n$ are distinct (e.g. continuous $X _ i$), conditioning on $X _ i^\ast = X _ j$ pins down $e _ i^\ast = \widehat{e} _ j$ deterministically so $𝔼^\ast[e _ i^\ast \mid X _ i^\ast = X _ j] = \widehat{e} _ j \neq 0$ and $\mathop{\mathrm{var}}\nolimits^\ast(e _ i^\ast \mid X _ i^\ast = X _ j) = 0$! This explains why pairs bootstrap correctly mimics unconditional projection / heteroskedasticity-robust inference (Freedman (1981)), whereas fixed-design inference imposing $𝔼^\ast[e _ i^\ast \mid X _ i] = 0$ motivates the wild bootstrap in Section 10.29.

**Note.** The argument is in the running text on working-copy lines 1421–1425. Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1427-1438; proof lines 1421-1425; manuscript p. 293.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L76-L105)
