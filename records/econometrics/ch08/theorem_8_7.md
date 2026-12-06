[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.7

**Depends on:** Assumption 8.1, Assumption 8.2, Definition (8.5 minimum distance estimator), Exercise 8.12, Assumption 7.2

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, positive definite limiting weight and valid full-rank restrictions, inherited: Assumptions 7.2, 8.1, 8.2

**Delivers.** Convergence in distribution of the centered, root-n-scaled minimum distance estimator to a normal law with covariance (8.24).

**Statement.**
**Theorem 8.7 Asymptotic Normality**
Under Assumptions 7.2, 8.1, and 8.2,

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}(𝑾)\right)
$$

as $n \rightarrow \infty$, where

$$
    \begin{gathered}
    𝑽 _ {\beta}(𝑾)=𝑽 _ {\beta}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} \cr
    -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \cr
    +𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \qquad (8.24)
    \end{gathered}
$$

and $𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.12."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.7`): Under `Assumption 7.2`, `Theorem 7.2` and `Theorem 7.3` ensure $\Omega = 𝔼[XX^{\prime}e^{2}]$ is finite, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$, and $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\beta})$ with $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}$ (fourth moments suffice for $\Omega \lt \infty$ by Cauchy–Schwarz but are not needed: `Assumption 7.1` with $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ already gives the Gaussian limit, e.g. $e$ bounded, mean zero and independent of $X$ with $𝔼\Vert X\Vert^{4} = \infty$; when $\Omega$ is infinite, $\sqrt{n}(\widehat{\beta} - \beta)$ need not converge to a Gaussian limit). By `Assumption 8.2` and `Assumption 8.1`, $ℙ(\widehat{𝑾} \gt 0) \to 1$ and $𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ (`Theorem A.4`). On the $\text{probability-}(1 - o(1))$ event $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace \widehat{𝑾} \gt 0\rbrace$, subtracting $\beta$ from (8.23) and substituting $𝒄 = 𝑹^{\prime}\beta$ (`Assumption 8.1`) gives $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta) = \widehat{𝑮} _ {n}\sqrt{n}(\widehat{\beta} - \beta)$, where $\widehat{𝑮} _ {n} := 𝑰 _ {k} - \widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}𝑹^{\prime}$. By `Theorem 6.6`, $\widehat{𝑮} _ {n} \xrightarrow{p} 𝑮(𝑾) := 𝑰 _ {k} - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime}$. Applying Slutsky's theorem via `Theorem 6.7` (`hansen_2022_probabilitystatistics :: Theorem 8.7`) and `Theorem 5.2` yields $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta) \xrightarrow{d} 𝑮(𝑾)Z \sim \mathrm{N}(0, 𝑮(𝑾)𝑽 _ {\beta}𝑮(𝑾)^{\prime})$. Expanding $𝑮(𝑾)𝑽 _ {\beta}𝑮(𝑾)^{\prime} = (𝑰 _ {k} - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime})𝑽 _ {\beta}(𝑰 _ {k} - 𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime}𝑾^{-1})$ reproduces the four-term covariance (8.24) $𝑽 _ {\beta}(𝑾)$ (matching Newey and McFadden (1994, Theorem 3.2) under $\beta(\theta) = \beta _ {0} + 𝑹 _ {\perp}\theta$). Note that $𝑹^{\prime}𝑮(𝑾) = 0$ implies $𝑹^{\prime}𝑽 _ {\beta}(𝑾) = 0$, so $𝑽 _ {\beta}(𝑾) \ge 0$ is singular of rank at most $k - q$ whenever $q \ge 1$ (`Result (6.4 singular covariance in the CLT)`).

**Note.** The book defers the proof to Exercise 8.12, which is marked UNVERIFIED (an exercise posed without a solution). Section 7.3 defines Ω as the second moment of the product of the regressor vector and the projection error. The population regressor second-moment matrix is given in Assumption 7.1. Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 409-426; manuscript p. 204.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L513-L574)
