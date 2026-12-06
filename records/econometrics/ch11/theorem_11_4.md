[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.4

**Depends on:** Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.7 SUR and iterated SUR estimators), Exercise 11.11, Assumption 7.2

**Regime.** i.i.d. observations; conditional homoskedasticity E[ee' &#124; X] = Sigma (11.8), finite fourth moments, and positive definite Sigma and E[X_bar' Sigma^{-1} X_bar]; inherited: Assumption 7.2.

**Delivers.** Asymptotic normality sqrt(n)(beta_hat_sur - beta) ->\_d N(0, V_beta^\*) with V_beta^\* = (E[X_bar' Sigma^{-1} X_bar])^{-1}.

**Statement.**
**Theorem 11.4** Under Assumption 7.2 and (11.8)

$$
    \sqrt{n}\left(\widehat{\beta} _ {\text {sur }}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}^{\ast}\right)
$$

where $𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime} \Sigma^{-1} \bar{X}\right]\right)^{-1}$.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.11."

**Note (addendum).** Mathematical completion (essential cross-equation exogeneity hypothesis, counterexample, and omitted proof): Beyond the $m$-equation `Assumption 7.2` of `Theorem 11.1` and conditional homoskedasticity (11.8) $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \Sigma$ (where $X _ {i}$ is the union of $(X _ {1i}, \dots, X _ {mi}){}$), `Theorem 11.4` implicitly requires ${\Sigma \gt 0}$ (so $\Sigma^{-1}$ exists) AND **system exogeneity** $𝔼[e _ {i} \mid X _ {i}] = 0$ from (11.15)—or at minimum **cross-equation orthogonality** $𝔼[X _ {ji}e _ {\ell i}] = 0$ for all $j, \ell \in \lbrace1, \dots, m\rbrace$! Equation-by-equation projection $𝔼[X _ {j i}e _ {j i}] = 0$ (11.9) plus (11.8) is *false* for `Theorem 11.4`: take $m = 2$, $X _ {1i} \sim \mathrm{Rademacher}(\pm 1)$ ($X _ {1i}^{2} \equiv 1$), $X _ {2i} \equiv 1$, $\eta _ {i} \sim \mathrm{N}(0, 1)$ independent of $X _ {1i}$, $e _ {1i} = \eta _ {i}$, and $e _ {2i} = \eta _ {i} + X _ {1i}$; then `Assumption 7.2`, $𝔼[X _ {1i}e _ {1i}] = 0$, $𝔼[X _ {2i}e _ {2i}] = 0$, and exact conditional homoskedasticity $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 2}\bigr] = \Sigma \gt 0$ all hold, yet $𝔼[X _ {1i}e _ {2i}] = 1 \ne 0$ and $(\Sigma^{-1}) _ {12} = -1$ give $(𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}e _ {i}]) _ {1} = -1 \ne 0$, so $\widehat{\beta} _ {\mathrm{sur},1} \xrightarrow{p} \beta _ {1} - 1/2 \ne \beta _ {1}$ is inconsistent! *Proof* (under $m$-equation `Assumption 7.2`, ${\Sigma \gt 0}$, $𝔼[X _ {ji}e _ {\ell i}] = 0$ $\forall j, \ell$, and (11.8); cf. Lutkepohl (2005, Proposition 5.1)): (1) Since ${\Sigma \gt 0}$, $\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \ge \lambda _ {\max}(\Sigma)^{-1}\bar{X} _ {i}^{\prime}\bar{X} _ {i}$, so $𝑴 _ {\Sigma} := 𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}] \ge \lambda _ {\max}(\Sigma)^{-1}𝑸 \gt 0$ is nonsingular with inverse $𝑽 _ {\beta}^{\ast} = 𝑴 _ {\Sigma}^{-1}$. (2) For the infeasible GLS score $u _ {i} := \bar{X} _ {i}^{\prime}\Sigma^{-1}e _ {i}$, block $j$ equals $\sum _ {\ell=1}^{m}(\Sigma^{-1}) _ {j\ell}X _ {ji}e _ {\ell i}$, so cross-equation orthogonality gives $𝔼[u _ {i}] = 0$, Cauchy–Schwarz (`Result (Cauchy-Schwarz Inequality B.32)`) gives $𝔼\Vert u _ {i}\Vert^{2} \le \Vert\Sigma^{-1}\Vert^{2}(𝔼\Vert\bar{X} _ {i}\Vert _ {F}^{4})^{1/2}(𝔼\Vert e _ {i}\Vert^{4})^{1/2} \lt \infty$, and `Theorem 2.3` under (11.8) gives $\mathop{\mathrm{var}}\nolimits[u _ {i}] = 𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}]\Sigma^{-1}\bar{X} _ {i}] = 𝑴 _ {\Sigma}$; thus `Theorem 6.3` gives $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}u _ {i} \xrightarrow{d} \mathrm{N}(0, 𝑴 _ {\Sigma})$. (3) By step (1) of the proof of `Theorem 11.3`, $\widehat{\Sigma} \xrightarrow{p} \Sigma \gt 0$, so $ℙ(\widehat{\Sigma} \gt 0) \to 1$ and $\widehat{\Sigma}^{-1} - \Sigma^{-1} = o _ {p}(1)$ by `Theorem 6.6`. Sub-multiplicativity gives $\Vert\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\widehat{\Sigma}^{-1} - \Sigma^{-1})\bar{X} _ {i}\Vert \le \Vert\widehat{\Sigma}^{-1} - \Sigma^{-1}\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert^{2}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$, while `Theorem 6.2` gives $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \xrightarrow{p} 𝑴 _ {\Sigma} \gt 0$, whence $\widehat{𝑴} _ {\widehat{\Sigma}}^{-1} := (\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i})^{-1} \xrightarrow{p} 𝑴 _ {\Sigma}^{-1}$. Crucially, block $j$ of $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\widehat{\Sigma}^{-1} - \Sigma^{-1})e _ {i}$ expands as $\sum _ {\ell=1}^{m}((\widehat{\Sigma}^{-1}) _ {j\ell} - (\Sigma^{-1}) _ {j\ell})\bigl(\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}X _ {ji}e _ {\ell i}\bigr) = \sum _ {\ell=1}^{m}o _ {p}(1)O _ {p}(1) = o _ {p}(1)$ because `Theorem 6.3` ensures $\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}X _ {ji}e _ {\ell i} = O _ {p}(1)$ under $𝔼[X _ {ji}e _ {\ell i}] = 0$ and fourth moments. Hence $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \beta) = \widehat{𝑴} _ {\widehat{\Sigma}}^{-1}\bigl(\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}u _ {i} + o _ {p}(1)\bigr) = \sqrt{n}(\widehat{\beta} _ {\mathrm{gls}} - \beta) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta}^{\ast})$ by `Theorem 6.7`. (Note that $\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \widehat{\beta} _ {\mathrm{gls}}) = o _ {p}(1)$ holds even *without* conditional homoskedasticity (11.8), yielding asymptotic variance $𝑴 _ {\Sigma}^{-1}𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}e _ {i}e _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}]𝑴 _ {\Sigma}^{-1}$, which under conditional heteroskedasticity $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \Sigma(X _ {i})$ is no more efficient than (and in general strictly less efficient than; under common regressors all three reduce to OLS) optimal linear system GMM on $e _ {i} \otimes X _ {i}$ with weight $(𝔼[e _ {i}e _ {i}^{\prime} \otimes X _ {i}X _ {i}^{\prime}])^{-1}$.)

**Note.** The book defers the proof to Exercise 11.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 510-516; manuscript p. 314.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L3632-L3810)
