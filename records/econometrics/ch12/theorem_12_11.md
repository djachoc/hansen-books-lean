[Econometrics: records](../README.md) / [`ch12`](README.md)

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
