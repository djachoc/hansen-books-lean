[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 8 of 14

### Definition (12.26 homoskedastic Wald and F statistics for generated regressors)

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Statement.**
In the special case that $\widehat{𝑨}=𝑨(𝑿, 𝒁)$ and $v \mid X, Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ there is a finite sample version of the previous result. Let $W^{0}$ be the Wald statistic constructed with a homoskedastic covariance matrix estimator, and let

$$
    F=W / q \qquad (12.53)
$$

be the the $F$ statistic, where $q=\mathop{\mathrm{dim}}\nolimits\left(\beta _ {2}\right)$.

**Note (printed slip).** Equation (12.53) prints $F = W/q$ using the heteroskedasticity-robust Wald statistic $W$ rather than $F = W^0/q$ using the homoskedastic Wald statistic $W^0$ introduced in the preceding clause.

**Note (addendum).** Mathematical completion: To align with the exact finite-sample $F _ {q, n - k}$ distribution in `Theorem 12.10`, the homoskedastic covariance estimator underlying $W^{0}$ and $F = W^{0}/q$ must use the degrees-of-freedom-adjusted residual variance $s^{2} := (n - k)^{-1}\sum _ {i=1}^{n}\widehat{v} _ {i}^{2}$ (requiring $n \gt k$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) = k$), i.e., $\widehat{𝑽} _ {\beta}^{0} := (n^{-1}\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}s^{2}$, $W^{0} := n\widehat{\beta} _ {2}^{\prime}([\widehat{𝑽} _ {\beta}^{0}] _ {22})^{-1}\widehat{\beta} _ {2} = \widehat{\beta} _ {2}^{\prime}([(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}] _ {22})^{-1}\widehat{\beta} _ {2}/s^{2}$, and $F = W^{0}/q$. Also, in the conditioning notation $v \mid X, Z \sim \mathrm{N}(0, \sigma^{2})$, $𝑿$ denotes the auxiliary first-stage sample matrix used to construct $\widehat{𝑨} = 𝑨(𝑿, 𝒁)$, and the exact finite-sample assumption is joint conditional normality across all $n$ observations: $𝒗 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ with $\sigma^{2} \gt 0$ (`Section 5.3`).

**Note.** Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1635-1641; manuscript p. 366.

---

### Theorem 12.10

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator), Definition (12.26 homoskedastic Wald and F statistics for generated regressors)

**Regime.** exact normal regression v &#124; X, Z ~ N(0, sigma^2) with A_hat = A(X, Z) and W_hat = (W_1, W_hat_2) under H_0: beta_2 = 0

**Delivers.** exact finite-sample null distributions for two-step t and F statistics testing beta_2 = 0

**Statement.**
**Theorem 12.10** Take model (12.48) with $\widehat{𝑨}=𝑨(𝑿, 𝒁), v \mid X, Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ and $\widehat{W}=\left(W _ {1}, \widehat{W} _ {2}\right)$. Under $ℍ _ {0}: \beta _ {2}=0$, t-statistics have exact N $(0,1)$ distributions, and the $F$ statistic (12.53) has an exact $F _ {q, n-k}$ distribution where $q=\mathop{\mathrm{dim}}\nolimits\left(\beta _ {2}\right)$ and $k=\mathop{\mathrm{dim}}\nolimits(\beta)$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

$$
    F=W / q \qquad (12.53)
$$

**Proof.** Not proved in source.

**Note (addendum).** Under $v \mid X, Z \sim \mathrm{N}(0, \sigma^2)$ with unknown $\sigma^2$ estimated from two-step OLS residuals, exact null $t$-statistics conditional on $(X, Z)$ follow the Student $t _ {n-k}$ distribution rather than $\mathrm{N}(0, 1)$. Likewise, an exact $F _ {q, n-k}$ distribution requires the homoskedastic statistic $F = W^0 / q$ constructed with the degrees-of-freedom-adjusted error variance estimator $(n - k)^{-1}\sum _ {i=1}^n \widehat{v} _ i^2$, whereas (12.53) prints $F = W / q$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 12.10): State exact `Mathlib` hypotheses (Pagan (1984, Theorem 2)): let $n \gt k \ge q \ge 1$, assume $𝒗 = (v _ {1}, \dots, v _ {n})^{\prime}$ satisfies $𝒗 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ with $\sigma^{2} \gt 0$, assume $\widehat{𝑨} = 𝑨(𝑿, 𝒁)$ and $𝑾 _ {1}$ are $(𝑿, 𝒁)$-measurable so that the $n \times k$ design matrix $\widehat{𝑾} := [𝑾 _ {1}, \widehat{𝑾} _ {2}]$ (with $\widehat{𝑾} _ {2} = 𝒁\widehat{𝑨} _ {2}$) is completely $(𝑿, 𝒁)$-measurable, and assume $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) = k$ $ℙ$-a.s. Complete conditional-Gaussian proof: Under $ℍ _ {0} : \beta _ {2} = 0$, the data-generating equation $𝒀 = 𝑾 _ {1}\beta _ {1} + 𝑾 _ {2}\beta _ {2} + 𝒗$ reduces to $𝒀 = 𝑾 _ {1}\beta _ {1} + 𝒗 = \widehat{𝑾}\beta + 𝒗$ because $\beta = (\beta _ {1}^{\prime}, 0 _ {q}^{\prime})^{\prime}$ multiplies $\widehat{𝑾} _ {2}$ by ${0}$! Condition on $(𝑿, 𝒁)$ on the $\text{probability-}{1}$ event $\lbrace\mathop{\mathrm{rank}}\nolimits(\widehat{𝑾}) = k\rbrace$, where $\widehat{𝑾}^{\prime}\widehat{𝑾} \gt 0$ is deterministic: (1) By `Theorem 5.4` (and `Theorem 5.2`), $\widehat{\beta} - \beta = (\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}𝒗 \mid (𝑿, 𝒁) \sim \mathrm{N}\big(0, \sigma^{2}(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\big)$, so under $\beta _ {2} = 0$, $\widehat{\beta} _ {2} \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑫 _ {22})$ where $𝑫 _ {22} := [(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}] _ {22} \gt 0$, hence $\widehat{\beta} _ {2}^{\prime}𝑫 _ {22}^{-1}\widehat{\beta} _ {2}/\sigma^{2} \mid (𝑿, 𝒁) \sim \chi _ {q}^{2}$ (`Theorem 5.3`). (2) The residual vector $\widehat{𝒗} = 𝒀 - \widehat{𝑾}\widehat{\beta} = (𝑰 _ {n} - 𝑷 _ {\widehat{𝑾}})𝒗$ satisfies $\widehat{𝑾}^{\prime}\widehat{𝒗} = 0$; since $(\widehat{\beta} - \beta, \widehat{𝒗})$ are jointly Gaussian given $(𝑿, 𝒁)$ with zero cross-covariance $\sigma^{2}(\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}(𝑰 _ {n} - 𝑷 _ {\widehat{𝑾}}) = 0$, $\widehat{\beta} _ {2}$ and $s^{2} := (n - k)^{-1}\widehat{𝒗}^{\prime}\widehat{𝒗}$ are conditionally independent given $(𝑿, 𝒁)$, and because $𝑰 _ {n} - 𝑷 _ {\widehat{𝑾}}$ is symmetric idempotent of rank $n - k$, $(n - k)s^{2}/\sigma^{2} \mid (𝑿, 𝒁) \sim \chi _ {n - k}^{2}$ (`Theorem 5.3`, `Theorem 5.4`). (3) By definition of the Student $t$ and Snedecor $F$ distributions (`Theorem 5.6`; `hansen_2022_probabilitystatistics :: Theorem 5.20`; `hansen_2022_probabilitystatistics :: Theorem 5.21`), conditional on $(𝑿, 𝒁)$, each coordinate $t$-ratio $t _ {j} := \widehat{\beta} _ {2,j}/(s\sqrt{[𝑫 _ {22}] _ {jj}})$ follows the exact Student $t _ {n - k}$ distribution (it is exact $\mathrm{N}(0, 1)$ only when $\sigma^{2}$ is *known* rather than estimated by $s^{2}$, as noted in the addendum above!), and the homoskedastic $F$ statistic $F = W^{0}/q = (\widehat{\beta} _ {2}^{\prime}𝑫 _ {22}^{-1}\widehat{\beta} _ {2}/q)/s^{2}$ follows the exact $F _ {q, n - k}$ distribution. Finally, because neither $t _ {n - k}$ nor $F _ {q, n - k}$ depends on $(𝑿, 𝒁)$, for every Borel set $B \subseteq ℝ$, the Law of Iterated Expectations (`Theorem 2.1`) gives $ℙ(F \in B) = 𝔼[ℙ(F \in B \mid 𝑿, 𝒁)] = ℙ(F _ {q, n - k} \in B)$, establishing the exact *unconditional* null distributions.

**Note.** Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1643-1643; manuscript p. 366.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L1381-L1684)

---

### Theorem 12.11

**Depends on:** Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators), Definition (12.26 generated regressors model and two-step OLS estimator), Theorem 12.9

**Regime.** i.i.d.; model (12.48) and linear projection first stage (12.54) with E[Y^4] < inf, E&#124;&#124;Z&#124;&#124;^4 < inf, A' E[ZZ'] A > 0, and A_hat = (Z'Z)^{-1}(Z'X)

**Delivers.** unrestricted asymptotic normality sqrt(n)(beta_hat - beta) ->\_d N(0, V_beta) with composite error e = Y - X'beta and consistency V_hat_beta ->\_p V_beta

**Statement.**
**Theorem 12.11** Take model (12.48) and (12.54) with $𝔼\left[Y^{4}\right]\lt\infty, 𝔼\Vert Z\Vert^{4}\lt\infty$, $𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\gt0$, and $\widehat{𝑨}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$. As $n \rightarrow \infty, \sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}$ is given in (12.56) with $e$ defined in (12.55). For $\widehat{𝑽} _ {\beta}$ given in (12.57), $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =W^{\prime} \beta+v  \qquad (12.48)\cr
    W & =𝑨^{\prime} Z \cr
    𝔼[Z v] & =0 .
    \end{aligned}
$$

$$
    \widehat{\beta}-\beta=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i}\left(\left(W _ {i}-\widehat{W} _ {i}\right)^{\prime} \beta+v _ {i}\right)\right) . \qquad (12.50)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1}\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{\Omega} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1} \qquad (12.40)
$$

**Proof.**
For the remainder of this section we examine the setting where the estimators $\widehat{𝑨}$ take a least squares form so for some $𝑿$ can be written as $\widehat{𝑨}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$. Such estimators correspond to the multivariate projection model

$$
    \begin{aligned}
    X & =𝑨^{\prime} Z+u  \qquad (12.54)\cr
    𝔼\left[Z u^{\prime}\right] & =0 .
    \end{aligned}
$$

This class of estimators includes 2SLS and the expectation model described above. We can write the matrix of generated regressors as $\widehat{𝑾}=𝒁 \widehat{𝑨}$ and then (12.50) as

$$
    \begin{aligned}
    \widehat{\beta}-\beta & =\left(\widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}\left(\widehat{𝑾}^{\prime}((𝑾-\widehat{𝑾}) \beta+𝒗)\right) \cr
    & =\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1}\left(\widehat{𝑨}^{\prime} 𝒁^{\prime}\left(-𝒁\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑼\right) \beta+𝒗\right)\right) \cr
    & =\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1}\left(\widehat{𝑨}^{\prime} 𝒁^{\prime}(-𝑼 \beta+𝒗)\right) \cr
    & =\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1}\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒆\right)
    \end{aligned}
$$

where

$$
    e=v-u^{\prime} \beta=Y-X^{\prime} \beta . \qquad (12.55)
$$

This estimator has the asymptotic distribution $\sqrt{n}(\widehat{\beta}-\beta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    𝑽 _ {\beta}=\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1}\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime} e^{2}\right] 𝑨\right)\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} . \qquad (12.56)
$$

Under conditional homoskedasticity the covariance matrix simplifies to

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} 𝔼\left[e^{2}\right] .
$$

An appropriate estimator of $𝑽 _ {\beta}$ is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\beta} & =\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}  \qquad (12.57)\cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} .
    \end{aligned}
$$

Under the assumption of conditional homoskedasticity this can be simplified as usual.

This appears to be the usual covariance matrix estimator, but it is not because the least squares residuals $\widehat{v} _ {i}=Y _ {i}-\widehat{W} _ {i}^{\prime} \widehat{\beta}$ have been replaced with $\widehat{e} _ {i}$. This is exactly the substitution made by the 2SLS covariance matrix formula. Indeed, the covariance matrix estimator $\widehat{𝑽} _ {\beta}$ precisely equals (12.40).

**Note (addendum).** Mathematical completion: Critically, the printed statement of `Theorem 12.11` omits two hypotheses required for its conclusion and one optional non-degeneracy condition (Pagan (1984, Theorem 3(iii))): (1) *Missing fourth-moment hypothesis* $𝔼\Vert X\Vert^{4} \lt \infty$ *(or* $𝔼\Vert u\Vert^{4} \lt \infty$): Counterexample if $𝔼\Vert X\Vert^{4} \lt \infty$ is omitted—take scalar i.i.d. data with $Y _ {i} \equiv 1$, $Z _ {i} \equiv 1$, $A = 1$, $W _ {i} \equiv 1$, $\beta = 1$, $v _ {i} \equiv 0$, and $X _ {i} = 1 + u _ {i}$ where $u _ {i}$ is symmetric Pareto with $𝔼\vert u _ {i}\vert^{3/2} \lt \infty$ and $𝔼[u _ {i}^{2}] = \infty$; then $𝔼[Y^{4}] = 1 \lt \infty$, $𝔼\Vert Z\Vert^{4} = 1 \lt \infty$, $A^{\prime}𝔼[Z^{2}]A = 1 \gt 0$, $𝔼[Z v] = 0$, and $𝔼[Z u] = 0$ all hold, yet $e _ {i} = v _ {i} - u _ {i}\beta = -u _ {i}$ has $𝔼[Z _ {i}^{2}e _ {i}^{2}] = 𝔼[u _ {i}^{2}] = \infty$, so $\sqrt{n}(\widehat{\beta} - \beta) = -(n^{-1}\sum _ {i=1}^{n}X _ {i})^{-1}(n^{-1/2}\sum _ {i=1}^{n}u _ {i})$ diverges in probability rather than converging to a normal law! (2) *Missing positive-definiteness* $𝔼[ZZ^{\prime}] \gt 0$: When $\ell \gt k$, $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$ guarantees invertibility of the $k \times k$ compressed matrix $𝑨^{\prime}𝑸 _ {ZZ}𝑨$ only, whereas forming $\widehat{𝑨} = (𝒁^{\prime}𝒁)^{-1}(𝒁^{\prime}𝑿)$ requires $𝔼[ZZ^{\prime}] \gt 0$ so $n^{-1}𝒁^{\prime}𝒁$ is invertible w.p.a. 1. (3) *Optional*: $𝑨^{\prime}𝔼[ZZ^{\prime}e^{2}]𝑨 \gt 0$ makes $\mathrm{N}(0, 𝑽 _ {\beta})$ non-degenerate; the limit itself holds without it, with $𝑽 _ {\beta} \ge 0$. Complete reduction to `Theorem 12.2` and `Theorem 12.3`: Under i.i.d. $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying (12.48) and (12.54) with $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝔼[ZZ^{\prime}] \gt 0$, $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 \gt 0$, and $𝑨^{\prime}𝔼[ZZ^{\prime}e^{2}]𝑨 \gt 0$, observe from (12.54) that $𝑨 = 𝔼[ZZ^{\prime}]^{-1}𝔼[ZX^{\prime}]$, so $𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨 = 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 0 \iff \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$, while $e = v - u^{\prime}\beta = Y - X^{\prime}\beta$ satisfies $𝔼[Ze] = 𝔼[Zv] - 𝔼[Zu^{\prime}]\beta = 0$. Moreover, $\widehat{𝑾} = 𝒁\widehat{𝑨} = 𝑷 _ {𝒁}𝑿$, so $\widehat{\beta} = (\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}𝒀 = (𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝒀 \equiv \widehat{\beta} _ {2\mathrm{sls}}$ and $\widehat{𝑽} _ {\beta}$ in (12.57) equals (12.40) identically! Thus the proofs of `Theorem 12.2` and `Theorem 12.3` apply directly; they use ${\Omega \gt 0}$ only for non-degeneracy, so neither ${\Omega \gt 0}$ nor $𝑨^{\prime}\Omega 𝑨 \gt 0$ is needed for the limit or for $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. Note finally (Pagan (1984, Theorem 3(iv))) that if $𝔼[v^{2} \mid Z] = \sigma _ {v}^{2}$, $𝔼[uu^{\prime} \mid Z] = \Sigma _ {uu}$, and $𝔼[vu^{\prime} \mid Z] = 0$, then $𝔼[e^{2} \mid Z] = \sigma _ {v}^{2} + \beta^{\prime}\Sigma _ {uu}\beta \ge \sigma _ {v}^{2}$, so replacing true $W$ by $\widehat{W}$ inflates the asymptotic covariance by $(𝑨^{\prime}𝑸 _ {ZZ}𝑨)^{-1}(\beta^{\prime}\Sigma _ {uu}\beta) \ge 0$.

**Note.** The derivation precedes the theorem box, introducing the multivariate projection first stage (12.54) and simplifying (12.50) via $e = v - u'\beta = Y - X'\beta$ in (12.55) to obtain (12.56) and (12.57). Section 12.26 Generated Regressors. Source passage: Ch_12/Ch_12.md, lines 1700-1700; proof lines 1649-1698; manuscript p. 367.

**Note (references).** (1) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L1094-L1716)

---

### Definition (12.27 expectation-error generated regressor model and joint OLS estimator)

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Statement.**
In this section we examine a generated regressor model which includes expectation errors in the regression. This is an important class of generated regressor models and is relatively straightforward to characterize. The model is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+u^{\prime} \alpha+\nu \cr
    W & =𝑨^{\prime} Z \cr
    X & =W+u \cr
    𝔼[Z \nu] & =0 \cr
    𝔼[u \nu] & =0 \cr
    𝔼\left[Z u^{\prime}\right] & =0 .
    \end{aligned}
$$

The observables are $(Y, X, Z)$. This model states that $W$ is the expectation of $X$ (or more generally, the projection of $X$ on $Z$ ) and $u$ is its expectation error. The model allows for exogenous regressors as in the standard IV model if they are listed in $W, X$, and $Z$. This model is used, for example, to decompose the effect of expectations from expectation errors. In some cases it is desired to include only the expectation error $u$, not the expectation $W$. This does not change the results described here.

The model is estimated as follows. First, $𝑨$ is estimated by multivariate least squares of $X$ on $Z$, $\widehat{𝑨}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$, which yields as by-products the fitted values $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ and residuals $\widehat{u} _ {i}=\widehat{X} _ {i}-\widehat{W} _ {i}$. Second, the coefficients are estimated by least squares of $Y$ on the fitted values $\widehat{W}$ and residuals $\widehat{u}$

$$
    Y _ {i}=\widehat{W} _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} .
$$

**Note (printed slip).** The first-step residual formula prints $\widehat{u} _ i = \widehat{X} _ i - \widehat{W} _ i$ with an extraneous hat on the observed regressor $X _ i$; read $\widehat{u} _ i = X _ i - \widehat{W} _ i$.

**Note (addendum).** Mathematical completion: **Critical structural-equation correction**: The first line of the displayed model prints $Y = X^{\prime}\beta + u^{\prime}\alpha + \nu$, which is a typographical slip for **$Y = W^{\prime}\beta + u^{\prime}\alpha + \nu$** (Pagan (1984, Section 3, Model (25)))! Indeed, since $X = W + u$, writing $Y = X^{\prime}\beta + u^{\prime}\alpha + \nu$ would equal $W^{\prime}\beta + u^{\prime}(\beta + \alpha) + \nu$, so second-step OLS of $Y$ on $(\widehat{W}, \widehat{u})$ would estimate $(\beta, \beta + \alpha)$ rather than $(\beta, \alpha)$; by contrast, the Section 12.27 proof explicitly writes $𝒀 = \widehat{𝑾}\beta + 𝑼\alpha + (𝑾 - \widehat{𝑾})\beta + \boldsymbol{\nu}$ and $e _ {i} = \nu _ {i} + u _ {i}^{\prime}(\alpha - \beta) = Y _ {i} - X _ {i}^{\prime}\beta$, and Section 12.28 (`Theorem 12.13`) explicitly maps $Y = X^{\prime}\beta + u _ {2}^{\prime}\alpha + \nu$ into Section 12.27 via $Y = W^{\prime}\beta + u _ {2}^{\prime}\gamma + \nu$ with $\gamma = \alpha + \beta _ {2}$—all of which hold if and only if Section 12.27's structural equation is $Y = W^{\prime}\beta + u^{\prime}\alpha + \nu$! Second, note a rank caveat when exogenous regressors $X _ {1} = Z _ {1}$ are listed in $W, X$, and $Z$: for those $k _ {1}$ coordinates, $W _ {1} = X _ {1}$ and the expectation error vanishes identically ($u _ {1} \equiv 0$, $\widehat{u} _ {1} = 𝑴 _ {𝒁}Z _ {1} \equiv 0$), violating $𝔼[uu^{\prime}] \gt 0$ and $\widehat{𝑼}^{\prime}\widehat{𝑼} \gt 0$ unless $\widehat{u}$ in the second-step regression includes *only* the non-degenerate $k _ {2}$-dimensional expectation-error subvector $\widehat{u} _ {2}$ (as done explicitly in Section 12.28). In finite samples (with $u$ purely non-degenerate), the joint OLS estimator $(\widehat{\beta}, \widehat{\alpha})$ exists and is unique if and only if $𝒁^{\prime}𝒁 \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$, and $\widehat{𝑼}^{\prime}\widehat{𝑼} = 𝑿^{\prime}𝑴 _ {𝒁}𝑿 \gt 0$ (requiring $n \ge \ell + k$), in which case block orthogonality $\widehat{𝑾}^{\prime}\widehat{𝑼} = 𝑿^{\prime}𝑷 _ {𝒁}𝑴 _ {𝒁}𝑿 = 0$ decouples $\widehat{\beta} = (\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}𝒀$ and $\widehat{\alpha} = (\widehat{𝑼}^{\prime}\widehat{𝑼})^{-1}\widehat{𝑼}^{\prime}𝒀$ identically.

**Note.** Section 12.27 Regression with Expectation Errors. Source passage: Ch_12/Ch_12.md, lines 1708-1727; manuscript p. 367-368.

**Note (references).** (1) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

---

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

---

### Definition (12.27 covariance matrix estimators for expectation-error regression)

**Depends on:** Definition (12.27 expectation-error generated regressor model and joint OLS estimator)

**Statement.**
The asymptotic covariance matrix is estimated by

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\beta \beta}=\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1} \cr
    & \widehat{𝑽} _ {\alpha \beta}=\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{u} _ {i} \widehat{W} _ {i}^{\prime} \widehat{e} _ {i} \widehat{\nu} _ {i}\right)\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1} \cr
    & \widehat{𝑽} _ {\alpha \alpha}=\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{U} _ {i} \widehat{U} _ {i}^{\prime} \mkern0mu \widehat{\nu} _ {i}^{2}\right)\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}
    \end{aligned}
$$

where

$$
    \begin{aligned}
    \widehat{W} _ {i} & =\widehat{𝑨}^{\prime} Z _ {i} \cr
    \widehat{u} _ {i} & =\widehat{X} _ {i}-\widehat{W} _ {i} \cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} \cr
    \widehat{\nu} _ {i} & =Y _ {i}-\widehat{W} _ {i}^{\prime} \widehat{\beta}-\widehat{u} _ {i}^{\prime} \widehat{\alpha} .
    \end{aligned}
$$

Under conditional homoskedasticity, specifically

$$
    𝔼\left[\left.\left(\begin{array}{cc}
    e _ {i}^{2} & e _ {i} \nu _ {i} \cr
    e _ {i} \nu _ {i} & v _ {i}^{2}
    \end{array}\right) \right\rvert\thinspace Z _ {i}\right]=𝑪
$$

then $𝑽 _ {\alpha \beta}=0$ and the coefficient estimates $\widehat{\beta}$ and $\widehat{\alpha}$ are asymptotically independent. The variance components also simplify to

$$
    \begin{aligned}
    𝑽 _ {\beta \beta} & =\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} 𝔼\left[e _ {i}^{2}\right] \cr
    𝑽 _ {\alpha \alpha} & =\left(𝔼\left[u u^{\prime}\right]\right)^{-1} 𝔼\left[\nu^{2}\right] .
    \end{aligned}
$$

In this case we have the covariance matrix estimators

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\beta \beta}^{0}=\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}\right) \cr
    & \widehat{𝑽} _ {\alpha \alpha}^{0}=\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu \widehat{\nu} _ {i}^{2}\right)
    \end{aligned}
$$

and $\widehat{𝑽} _ {\alpha \beta}^{0}=0$.

**Note (printed slip).** In $\widehat{𝑽} _ {\alpha\alpha}$, the middle sum prints uppercase $\widehat{U} _ i \widehat{U} _ i' \widehat{\nu} _ i^2$ in place of the observation vector $\widehat{u} _ i \widehat{u} _ i' \widehat{\nu} _ i^2$; the residual list repeats $\widehat{u} _ i = \widehat{X} _ i - \widehat{W} _ i$ instead of $X _ i - \widehat{W} _ i$; and the $(2, 2)$ entry of the conditional homoskedasticity display prints Latin $v _ i^2$ instead of $\nu _ i^2$.

**Note (addendum).** Mathematical completion: **Critical correction to the conditional homoskedasticity condition**: Conditioning *only* on $Z _ {i}$ in $𝔼\big[\bigl(\substack{e _ {i}^{2}\cr e _ {i}\nu _ {i}}\mkern4mu \substack{e _ {i}\nu _ {i}\cr \nu _ {i}^{2}}\bigr) \mid Z _ {i}\big] = 𝑪$ suffices for $𝑽 _ {\beta\beta} = (𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨)^{-1}𝔼[e _ {i}^{2}]$ (by `Theorem 2.1`, $𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] = 𝔼[Z _ {i}Z _ {i}^{\prime}𝔼[e _ {i}^{2} \mid Z _ {i}]] = C _ {11}𝔼[Z _ {i}Z _ {i}^{\prime}]$), **but does NOT imply $𝑽 _ {\alpha\beta} = 0$ or $𝑽 _ {\alpha\alpha} = (𝔼[uu^{\prime}])^{-1}𝔼[\nu^{2}]$** because $u _ {i} = X _ {i} - 𝑨^{\prime}Z _ {i}$ is NOT $Z _ {i}$-measurable! Explicit counterexample: take $k = \ell = 1$, $Z _ {i} \equiv 1$, $A = 1$, $\alpha = \beta$ (so $e _ {i} = \nu _ {i}$), $u _ {i} \sim \mathrm{N}(0, 1)$, and $\nu _ {i} := \xi _ {i}(1 + u _ {i})$ where $\xi _ {i} \in \lbrace-1, +1\rbrace$ is an independent Rademacher variable ($𝔼[\xi _ {i}] = 0$, $\xi _ {i}^{2} = 1$). Then $𝔼[Z _ {i}\nu _ {i}] = 0$, $𝔼[u _ {i}\nu _ {i}] = 𝔼[\xi _ {i}]𝔼[u _ {i}(1 + u _ {i})] = 0$, $𝔼[Z _ {i}u _ {i}] = 0$, and since $Z _ {i} \equiv 1$ is deterministic, $𝔼\big[\bigl(\substack{e _ {i}^{2}\cr e _ {i}\nu _ {i}}\mkern4mu \substack{e _ {i}\nu _ {i}\cr \nu _ {i}^{2}}\bigr) \mid Z _ {i}\big] = \bigl(\substack{2\cr 2}\mkern4mu \substack{2\cr 2}\bigr)$ is a constant matrix $𝑪$; yet $𝔼[u _ {i}Z _ {i}^{\prime}e _ {i}\nu _ {i}] = 𝔼[u _ {i}(1 + u _ {i})^{2}] = 𝔼[u _ {i} + 2u _ {i}^{2} + u _ {i}^{3}] = 2 \neq 0$ (giving $𝑽 _ {\alpha\beta} = 2 \neq 0$) and $𝔼[u _ {i}^{2}\nu _ {i}^{2}] = 𝔼[u _ {i}^{2}(1 + u _ {i})^{2}] = 1 + 3 = 4 \neq 2 = 𝔼[u _ {i}^{2}]𝔼[\nu _ {i}^{2}]$ (giving $𝑽 _ {\alpha\alpha} = 4 \neq 2$)! Exact sufficient conditions for all three homoskedastic simplifications are $𝔼[\nu _ {i} \mid X _ {i}, Z _ {i}] = 0$, $𝔼[\nu _ {i}^{2} \mid X _ {i}, Z _ {i}] = \sigma _ {\nu}^{2}$ (homoskedasticity of $\nu _ {i}$ given $(X _ {i}, Z _ {i}){}$), and $𝔼[u _ {i}u _ {i}^{\prime} \mid Z _ {i}] = \Sigma _ {uu}$ (first-stage homoskedasticity of $u _ {i}$ given $Z _ {i}$, Pagan (1984, Theorem 7)): then $e _ {i} = \nu _ {i} + u _ {i}^{\prime}(\alpha - \beta)$ satisfies $𝔼[e _ {i}\nu _ {i} \mid X _ {i}, Z _ {i}] = \sigma _ {\nu}^{2}$, so $𝔼[u _ {i}Z _ {i}^{\prime}e _ {i}\nu _ {i}] = \sigma _ {\nu}^{2}𝔼[u _ {i}Z _ {i}^{\prime}] = 0$ ($𝑽 _ {\alpha\beta} = 0$), $𝔼[u _ {i}u _ {i}^{\prime}\nu _ {i}^{2}] = \sigma _ {\nu}^{2}𝔼[u _ {i}u _ {i}^{\prime}]$ ($𝑽 _ {\alpha\alpha} = \Sigma _ {uu}^{-1}\sigma _ {\nu}^{2}$), and $𝔼[e _ {i}^{2} \mid Z _ {i}] = \sigma _ {\nu}^{2} + (\alpha - \beta)^{\prime}\Sigma _ {uu}(\alpha - \beta) = 𝔼[e _ {i}^{2}]$ ($𝑽 _ {\beta\beta} = (𝑨^{\prime}𝑸 _ {ZZ}𝑨)^{-1}𝔼[e _ {i}^{2}]$). Under the general conditions of `Theorem 12.12` (with $𝔼[ZZ^{\prime}] \gt 0$), expanding $\widehat{u} _ {i} = u _ {i} - (\widehat{𝑨} - 𝑨)^{\prime}Z _ {i}$, $\widehat{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widehat{\beta} - \beta)$, and $\widehat{\nu} _ {i} = \nu _ {i} - Z _ {i}^{\prime}(\widehat{𝑨}\widehat{\beta} - 𝑨\beta) - \widehat{u} _ {i}^{\prime}\widehat{\alpha} + u _ {i}^{\prime}\alpha$ via `Result (Hölder's Inequality B.31)` and `Theorem 6.1` proves $(\widehat{𝑽} _ {\beta\beta}, \widehat{𝑽} _ {\alpha\beta}, \widehat{𝑽} _ {\alpha\alpha}) \xrightarrow{p} (𝑽 _ {\beta\beta}, 𝑽 _ {\alpha\beta}, 𝑽 _ {\alpha\alpha})$.

**Note.** Section 12.27 Regression with Expectation Errors. Source passage: Ch_12/Ch_12.md, lines 1801-1849; manuscript p. 369.

**Note (references).** (1) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)

---

[Previous part](part_07.md) · [Next part](part_09.md)
