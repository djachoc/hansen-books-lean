[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.12

**Depends on:** Definition (12.27 expectation-error generated regressor model and joint OLS estimator)

**Regime.** i.i.d.; expectation-error model of Section 12.27 with E[Y^4] < inf, E&#124;&#124;Z&#124;&#124;^4 < inf, E&#124;&#124;X&#124;&#124;^4 < inf, A' E[ZZ'] A > 0, and E[uu'] > 0

**Delivers.** joint asymptotic normality sqrt(n)((beta_hat - beta)', (alpha_hat - alpha)')' ->\_d N(0, V) in (12.58)

**Statement.**
**Theorem 12.12** For the model and estimators described in this section, with $𝔼\left[Y^{4}\right]\lt\infty, 𝔼\Vert Z\Vert^{4}\lt\infty, 𝔼\Vert X\Vert^{4}\lt\infty, 𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\gt0$, and $𝔼\left[u u^{\prime}\right]\gt0$, as $n \rightarrow \infty$

$$
    \sqrt{n}\binom{\widehat{\beta}-\beta}{\widehat{\alpha}-\alpha} \underset{d}{\rightarrow} \mathrm{\nobreakspace N}(0, 𝑽) \qquad (12.58)
$$

where

$$
    𝑽=\left(\begin{array}{ll}
    𝑽 _ {\beta \beta} & 𝑽 _ {\beta \alpha} \cr
    𝑽 _ {\alpha \beta} & 𝑽 _ {\alpha \alpha}
    \end{array}\right)
$$

and

$$
    \begin{aligned}
    𝑽 _ {\beta \beta} & =\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1}\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime} e^{2}\right] 𝑨\right)\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} \cr
    𝑽 _ {\alpha \beta} & =\left(𝔼\left[u u^{\prime}\right]\right)^{-1}\left(𝔼\left[u Z^{\prime} e \nu\right] 𝑨\right)\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} \cr
    𝑽 _ {\alpha \alpha} & =\left(𝔼\left[u u^{\prime}\right]\right)^{-1} 𝔼\left[u u^{\prime} \nu^{2}\right]\left(𝔼\left[u u^{\prime}\right]\right)^{-1} .
    \end{aligned}
$$

**Proof.**
We now examine the asymptotic distributions of these estimators.

By the first-step regression $𝒁^{\prime} \widehat{𝑼}=0, \widehat{𝑾}^{\prime} \widehat{𝑼}=0$ and $𝑾^{\prime} \widehat{𝑼}=0$. This means that $\widehat{\beta}$ and $\widehat{\alpha}$ can be computed separately. Notice that

$$
    \widehat{\beta}=\left(\widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1} \widehat{𝑾}^{\prime} 𝒀
$$

and

$$
    𝒀=\widehat{𝑾} \beta+𝑼 \alpha+(𝑾-\widehat{𝑾}) \beta+\boldsymbol{\nu} .
$$

Substituting, using $\widehat{𝑾}^{\prime} \widehat{𝑼}=0$ and $𝑾-\widehat{𝑾}=-𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑼$ we find

$$
    \begin{aligned}
    \widehat{\beta}-\beta & =\left(\widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1} \widehat{𝑾}^{\prime}(𝑼 \alpha+(𝑾-\widehat{𝑾}) \beta+\boldsymbol{\nu}) \cr
    & =\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1} \widehat{𝑨}^{\prime} 𝒁^{\prime}(𝑼 \alpha-𝑼 \beta+\boldsymbol{\nu}) \cr
    & =\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1} \widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒆
    \end{aligned}
$$

where

$$
    e _ {i}=v _ {i}+u _ {i}^{\prime}(\alpha-\beta)=Y _ {i}-X _ {i}^{\prime} \beta .
$$

We also find

$$
    \widehat{\alpha}=\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1} \widehat{𝑼}^{\prime} 𝒀 .
$$

Since $\widehat{𝑼}^{\prime} 𝑾=0, 𝑼-\widehat{𝑼}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑼$ and $\widehat{𝑼}^{\prime} 𝒁=0$ then

$$
    \begin{aligned}
    \widehat{\alpha}-\alpha & =\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1} \widehat{𝑼}^{\prime}(𝑾 \beta+(𝑼-\widehat{𝑼}) \alpha+\boldsymbol{\nu}) \cr
    & =\left(\widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1} \widehat{𝑼}^{\prime} \boldsymbol{\nu} .
    \end{aligned}
$$

Together, we establish the following distributional result.

**Note (printed slip).** In the proof, the composite-error display prints Latin $v _ i$ instead of Greek $\nu _ i$ in $e _ i = v _ i + u _ i'(\alpha - \beta)$.

**Note (addendum).** Mathematical completion: With the corrected structural equation $Y = W^{\prime}\beta + u^{\prime}\alpha + \nu$ from `Definition (12.27 expectation-error generated regressor model and joint OLS estimator)` and adding the omitted instrument rank hypothesis $𝔼[ZZ^{\prime}] \gt 0$ (needed when $\ell \gt k$ so $\widehat{𝑨} = (𝒁^{\prime}𝒁)^{-1}(𝒁^{\prime}𝑿) \xrightarrow{p} 𝑨 = 𝔼[ZZ^{\prime}]^{-1}𝔼[ZX^{\prime}]$), we supply the complete joint CLT derivation omitted at the end of the printed proof (Pagan (1984, Theorem 7)): Step 1 (*Fourth-moment bounds*): Under $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, and $𝔼\Vert Z\Vert^{4} \lt \infty$, `Result (Minkowski's Inequality B.34)` implies $𝔼\Vert u\Vert^{4} = 𝔼\Vert X - 𝑨^{\prime}Z\Vert^{4} \lt \infty$, $𝔼[e^{4}] = 𝔼[(Y - X^{\prime}\beta)^{4}] \lt \infty$, and $𝔼[\nu^{4}] = 𝔼[(e - u^{\prime}(\alpha - \beta))^{4}] \lt \infty$. By `Result (Cauchy-Schwarz Inequality B.32)`, $𝔼\Vert Ze\Vert^{2} \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$ and $𝔼\Vert u\nu\Vert^{2} \le (𝔼\Vert u\Vert^{4})^{1/2}(𝔼[\nu^{4}])^{1/2} \lt \infty$. Step 2 (*Asymptotic linear representations*): From the printed algebra, $\sqrt{n}(\widehat{\beta} - \beta) = (\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨})^{-1}\widehat{𝑨}^{\prime}(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}e _ {i})$ where $\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨} \xrightarrow{p} 𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$. For $\widehat{\alpha}$, note $\widehat{𝑼} = 𝑴 _ {𝒁}𝑿 = 𝑴 _ {𝒁}(𝒁𝑨 + 𝑼) = 𝑴 _ {𝒁}𝑼$. By Khinchin's WLLN (`Theorem 6.1`) and $𝔼[Zu^{\prime}] = 0$, $n^{-1}\widehat{𝑼}^{\prime}\widehat{𝑼} = n^{-1}𝑼^{\prime}𝑼 - (n^{-1}𝑼^{\prime}𝒁)\widehat{𝑸} _ {ZZ}^{-1}(n^{-1}𝒁^{\prime}𝑼) \xrightarrow{p} 𝔼[uu^{\prime}] - 0 = 𝔼[uu^{\prime}] \gt 0$. Crucially, in the numerator $n^{-1/2}\widehat{𝑼}^{\prime}\boldsymbol{\nu} = n^{-1/2}𝑼^{\prime}\boldsymbol{\nu} - (n^{-1}𝑼^{\prime}𝒁)\widehat{𝑸} _ {ZZ}^{-1}(n^{-1/2}𝒁^{\prime}\boldsymbol{\nu})$, *both* $𝔼[Zu^{\prime}] = 0$ (giving $n^{-1}𝑼^{\prime}𝒁 = o _ {p}(1)$ by WLLN) *and* $𝔼[Z\nu] = 0$ (giving $n^{-1/2}𝒁^{\prime}\boldsymbol{\nu} = O _ {p}(1)$ by CLT `Theorem 6.3`) combine so $(n^{-1}𝑼^{\prime}𝒁)\widehat{𝑸} _ {ZZ}^{-1}(n^{-1/2}𝒁^{\prime}\boldsymbol{\nu}) = o _ {p}(1)\cdot O _ {p}(1) = o _ {p}(1)$! Hence first-stage estimation of $\widehat{u} _ {i}$ has *zero* first-order asymptotic effect on $\sqrt{n}(\widehat{\alpha} - \alpha) = (𝔼[uu^{\prime}])^{-1}(n^{-1/2}\sum _ {i=1}^{n}u _ {i}\nu _ {i}) + o _ {p}(1)$! Step 3 (*Joint multivariate CLT*): Since $𝔼[Z _ {i}e _ {i}] = 𝔼[Z _ {i}\nu _ {i}] + 𝔼[Z _ {i}u _ {i}^{\prime}] (\alpha - \beta) = 0$ and $𝔼[u _ {i}\nu _ {i}] = 0$, applying `Theorem 6.3` to the stacked i.i.d. zero-mean vector $\psi _ {i} := (e _ {i}Z _ {i}^{\prime}, \nu _ {i}u _ {i}^{\prime})^{\prime} \in ℝ^{\ell + k}$ gives $n^{-1/2}\sum _ {i=1}^{n}\psi _ {i} \xrightarrow{d} \mathrm{N}\Big(0, \bigl[\substack{𝔼[ZZ^{\prime}e^{2}]\cr 𝔼[uZ^{\prime}e\nu]}\mkern4mu \substack{𝔼[Zu^{\prime}e\nu]\cr 𝔼[uu^{\prime}\nu^{2}]}\bigr]\Big)$; pre-multiplying by $\mathop{\mathrm{diag}}\nolimits\big((\widehat{𝑨}^{\prime}\widehat{𝑸} _ {ZZ}\widehat{𝑨})^{-1}\widehat{𝑨}^{\prime}, (n^{-1}\widehat{𝑼}^{\prime}\widehat{𝑼})^{-1}\big)$ via Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) yields (12.58) with $𝑽 _ {\beta\alpha} = 𝑽 _ {\alpha\beta}^{\prime}$.

**Note.** The orthogonal decomposition of $\widehat{\beta} - \beta$ and $\widehat{\alpha} - \alpha$ precedes the theorem box in Section 12.27. Section 12.27 Regression with Expectation Errors. Source passage: Ch_12/Ch_12.md, lines 1776-1799; proof lines 1729-1774; manuscript p. 369.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L2802-L2964)
