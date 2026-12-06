[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.5 simplifications of asymptotic score covariance)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance), Exercise 11.1, Exercise 11.2, Exercise 11.3

**Regime.** Projection system (11.9) under (i) conditional homoskedasticity (11.8), (ii) common regressors X_j = X, or (iii) both.

**Delivers.** Simplified expressions (11.10), (11.11), and (11.12) for the cross-equation score covariance matrix Omega.

**Statement.**
Under conditional homoskedasticity (11.8) the matrix $\Omega$ simplifies to

$$
    \Omega=𝔼\left[\bar{X} _ {i}^{\prime} \Sigma \bar{X} _ {i}\right] \qquad (11.10)
$$

(see Exercise 11.1). When the regressors are common it simplies to

$$
    \Omega=𝔼\left[e e^{\prime} \otimes X X^{\prime}\right] \qquad (11.11)
$$

(see Exercise 11.2). Under both conditions (homoskedasticity and common regressors) it simplifies to

$$
    \Omega=\Sigma \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.12)
$$

(see Exercise 11.3).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "(see Exercise 11.1)", "(see Exercise 11.2)", and "(see Exercise 11.3)".

**Note (addendum).** Mathematical completion (omitted proofs of (11.10)–(11.12)): Assume $(e _ {i}, X _ {1i}, \dots, X _ {mi})$ are identically distributed with $𝔼[\Vert\bar{X} _ {i}\Vert _ {F}^{2}\Vert e _ {i}\Vert^{2}] \lt \infty$ (guaranteed under fourth moments $\max _ {j}𝔼[e _ {ji}^{4}] \lt \infty$ and $\max _ {j}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$), and let $X _ {i}$ denote the union of $(X _ {1i}, \dots, X _ {mi})$ so $\bar{X} _ {i}$ is $\sigma(X _ {i})$-measurable. (1) *Proof of (11.10)*: Under (11.8) $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \Sigma$ a.s. (finite second moments $𝔼\Vert\bar{X} _ {i}\Vert _ {F}^{2} \lt \infty$ and $𝔼\Vert e _ {i}\Vert^{2} \lt \infty$ already suffice here, because `Theorem 2.3` needs each entry of $\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}$ to be integrable and (11.8) gives this: for each entry $x$ of $\bar{X} _ {i}$ and each $r$, `Theorem 2.3` applied to the bounded factor $\min(x^{2}, N)$ gives $𝔼[\min(x^{2}, N)e _ {ri}^{2}] = \Sigma _ {rr}𝔼[\min(x^{2}, N)]$, so monotone convergence yields $𝔼[x^{2}e _ {ri}^{2}] = \Sigma _ {rr}𝔼[x^{2}] \lt \infty$, and $\vert x\tilde{x}e _ {ri}e _ {si}\vert \le \frac{1}{2}(x^{2}e _ {ri}^{2} + \tilde{x}^{2}e _ {si}^{2})$ for entries $x, \tilde{x}$), applying the conditioning theorem (`Theorem 2.3`) entrywise gives $\Omega = 𝔼[𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i} \mid X _ {i}]] = 𝔼[\bar{X} _ {i}^{\prime}𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}]\bar{X} _ {i}] = 𝔼[\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i}]$ (note that conditioning on the *joint* regressor vector $X _ {i}$ in (11.8) is essential: marginal homoskedasticity $𝔼[e _ {ji}^{2} \mid X _ {ji}] = \sigma _ {j}^{2}$ alone does not fix cross-equation blocks $𝔼[e _ {ji}e _ {\ell i}X _ {ji}X _ {\ell i}^{\prime}]$). (2) *Proof of (11.11)*: When $X _ {ji} = X _ {i} \in ℝ^{k}$ for all $j = 1, \dots, m$, $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$; applying `Theorem A.7` parts 4 and 2 ($(𝑨 \otimes 𝑩)^{\prime} = 𝑨^{\prime} \otimes 𝑩^{\prime}$ and $(𝑨 \otimes 𝑩)(𝑪 \otimes 𝑫) = 𝑨𝑪 \otimes 𝑩𝑫$; Magnus and Neudecker (2019, eqs. (2.3) and (2.6))) yields $\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i} = (𝑰 _ {m} \otimes X _ {i})(e _ {i}e _ {i}^{\prime} \otimes 1)(𝑰 _ {m} \otimes X _ {i}^{\prime}) = (e _ {i}e _ {i}^{\prime}) \otimes (X _ {i}X _ {i}^{\prime})$, and taking expectations gives $\Omega = 𝔼[ee^{\prime} \otimes XX^{\prime}]$. (3) *Proof of (11.12)*: Under both $X _ {j i} = X _ {i}$ and (11.8), conditioning on $X _ {i}$ inside (11.11) via `Theorem 2.3` and pulling the constant matrix $\Sigma$ through the bilinear Kronecker product gives $\Omega = 𝔼[𝔼[ee^{\prime} \mid X] \otimes XX^{\prime}] = 𝔼[\Sigma \otimes XX^{\prime}] = \Sigma \otimes 𝔼[XX^{\prime}]$.

**Note.** The book defers the derivations of (11.10), (11.11), and (11.12) to Exercise 11.1, Exercise 11.2, and Exercise 11.3, which are marked UNVERIFIED (exercises posed without solutions). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 329-347; manuscript p. 311.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L1021-L1134)
