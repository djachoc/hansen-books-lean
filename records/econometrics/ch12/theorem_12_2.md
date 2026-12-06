[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.2

**Depends on:** Definition (12.12 two-stage least squares estimator), Assumption 12.1, Theorem 12.1, Assumption 12.2, Result (Minkowski's Inequality B.34), Result (Cauchy-Schwarz Inequality B.32)

**Regime.** i.i.d.; finite fourth moments of (Y_1, X, Z), Omega = E[ZZ'e^2] > 0, full rank and instrument exogeneity; inherited: Assumption 12.1, Assumption 12.2

**Delivers.** asymptotic normality sqrt(n)(beta_hat_2sls - beta) ->\_d N(0, V_beta) with sandwich asymptotic covariance V_beta

**Statement.**
**Theorem 12.2** Under Assumption 12.2, as $n \rightarrow \infty$.

$$
    \sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where

$$
    𝑽 _ {\beta}=\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1}\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} \Omega 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}(𝑿 \beta+𝒆) \cr
    & =\beta+\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒆 . \qquad (12.39)
    \end{aligned}
$$

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
The derivation of the asymptotic distribution builds on the proof of consistency. Using equation (12.39) we have

$$
    \sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}-\beta\right)=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right) .
$$

We apply the WLLN and CMT for the moment matrices involving $𝑿$ and $𝒁$ the same as in the proof of consistency. In addition, by the CLT for i.i.d. observations

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} e _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega)
$$

because the vector $Z _ {i} e _ {i}$ is i.i.d. and mean zero under Assumptions 12.1.1 and 12.1.7, and has a finite second moment as we verify below.

We obtain

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}-\beta\right) & =\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} 𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} \mathrm{\nobreakspace N}(0, \Omega)=\mathrm{N}\left(0, 𝑽 _ {\beta}\right)
    \end{aligned}
$$

as stated.

To complete the proof we demonstrate that $Z e$ has a finite second moment under Assumption 12.2. To see this, note that by Minkowski's inequality (B.34)

$$
    \left(𝔼\left[e^{4}\right]\right)^{1 / 4}=\left(𝔼\left[\left(Y _ {1}-X^{\prime} \beta\right)^{4}\right]\right)^{1 / 4} \leq\left(𝔼\left[Y _ {1}^{4}\right]\right)^{1 / 4}+\Vert\beta\Vert\left(𝔼\Vert X\Vert^{4}\right)^{1 / 4}\lt\infty
$$

under Assumptions 12.2.1 and 12.2.2. Then by the Cauchy-Schwarz inequality (B.32)

$$
    𝔼\Vert Z e\Vert^{2} \leq\left(𝔼\Vert Z\Vert^{4}\right)^{1 / 2}\left(𝔼\left[e^{4}\right]\right)^{1 / 2}\lt\infty
$$

using Assumptions 12.2.3.

**Note (addendum).** Mathematical completion: Complete `Mathlib` verification of `Theorem 12.2` and its Gauss–Markov / GMM efficiency characterization: (1) *CLT, Slutsky, and positive definiteness of* $𝑽 _ {\beta}$: Under `Assumption 12.2`, $W _ {i} := Z _ {i}e _ {i}$ are i.i.d. in $ℝ^{\ell}$ with $𝔼[W _ {i}] = 0$ (part 7 of `Assumption 12.1`) and $\mathop{\mathrm{Cov}}\nolimits(W _ {i}) = 𝔼[W _ {i}W _ {i}^{\prime}] = \Omega$ finite (`Result (Minkowski's Inequality B.34)` and `Result (Cauchy-Schwarz Inequality B.32)`). By the multivariate Lindeberg–Lévy CLT (`Theorem 6.3`; `hansen_2022_probabilitystatistics :: Theorem 8.5`), $n^{-1/2}\sum _ {i=1}^{n}Z _ {i}e _ {i} \xrightarrow{d} \xi \sim \mathrm{N}(0, \Omega)$. Simultaneously, from `Theorem 12.1`, $\widehat{𝑮} _ {n} := (\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})^{-1}\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1} \xrightarrow{p} 𝑮 := (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝑸 _ {XZ}𝑸 _ {ZZ}^{-1} \in ℝ^{k \times \ell}$. By Slutsky's theorem for matrix-vector products (`hansen_2022_probabilitystatistics :: Theorem 8.7`, part 2), $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) = \widehat{𝑮} _ {n}(n^{-1/2}𝒁^{\prime}𝒆) \xrightarrow{d} 𝑮\xi \sim \mathrm{N}(0, 𝑮\Omega 𝑮^{\prime}) = \mathrm{N}(0, 𝑽 _ {\beta})$. Moreover, since $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ and $𝑸 _ {ZZ} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑮) = k$, so part 4 of `Assumption 12.2` (${\Omega \gt 0}$) implies $𝑽 _ {\beta} = 𝑮\Omega 𝑮^{\prime} \gt 0$ (`Theorem A.4`; note that if ${\Omega \ge 0}$ is singular, e.g., $e \equiv 0$, the weak limit $\mathrm{N}(0, 𝑮\Omega 𝑮^{\prime})$ still holds as a degenerate Gaussian law by `Result (6.4 singular covariance in the CLT)`, whereas studentization in `Theorem 12.6` requires $𝑽 _ {\beta} \gt 0$). (2) *Asymptotic optimality of 2SLS under homoskedasticity versus inefficiency under heteroskedasticity* (`Theorem 13.5`, `Theorem 13.6`; Newey and McFadden (1994, Theorem 5.2)): Consider any linear IV / GMM estimator $\widetilde{\beta}(\widehat{𝑨}) := (\widehat{𝑨}^{\prime}𝒁^{\prime}𝑿)^{-1}\widehat{𝑨}^{\prime}𝒁^{\prime}𝒀 _ {1}$ with $\widehat{𝑨} \xrightarrow{p} 𝑨 \in ℝ^{\ell \times k}$ and $\det(𝑨^{\prime}𝑸 _ {ZX}) \neq 0$ (equivalently linear GMM with weight matrix $𝑾$ where $𝑨 = 𝑾𝑸 _ {Z X}$), whose asymptotic variance is $𝑽(𝑨) = (𝑨^{\prime}𝑸 _ {ZX})^{-1}𝑨^{\prime}\Omega 𝑨(𝑸 _ {XZ}𝑨)^{-1}$. By the matrix Cauchy–Schwarz inequality (`Theorem 13.5`), for $𝑨^{\ast} := \Omega^{-1}𝑸 _ {ZX}$ we have $𝑽(𝑨) - (𝑸 _ {XZ}\Omega^{-1}𝑸 _ {ZX})^{-1} = 𝑫𝑫^{\prime} \ge 0$ where $𝑫 := (𝑨^{\prime}𝑸 _ {ZX})^{-1}𝑨^{\prime}\Omega^{1/2} - (𝑸 _ {XZ}\Omega^{-1}𝑸 _ {ZX})^{-1}𝑸 _ {XZ}\Omega^{-1/2}$, with equality $𝑫 = 0$ if and only if $\mathop{\mathrm{col}}\nolimits(𝑨) = \mathop{\mathrm{col}}\nolimits(\Omega^{-1}𝑸 _ {ZX})$. Under conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2} \gt 0$, $\Omega = \sigma^{2}𝑸 _ {ZZ}$ gives $\Omega^{-1}𝑸 _ {ZX} = \sigma^{-2}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$, so 2SLS ($𝑨 _ {2\mathrm{sls}} = 𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$) attains the smallest asymptotic variance among linear IV estimators, $𝑽 _ {\beta}^{0} = \sigma^{2}(𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}$ (`Theorem 13.6`). Conversely, under conditional heteroskedasticity when $\ell \gt k$ and $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}) \neq \mathop{\mathrm{col}}\nolimits(\Omega^{-1}𝑸 _ {ZX})$, $𝑽 _ {\beta} - (𝑸 _ {XZ}\Omega^{-1}𝑸 _ {ZX})^{-1} \gt 0$ along non-zero directions of $𝑫$, so 2SLS is strictly asymptotically inefficient relative to two-step efficient GMM (`Theorem 13.6`).

**Note.** The derivation appears in the running text of Section 12.16 after the homoskedastic-variance discussion, where $𝑽 _ \beta^0 = (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}\sigma^2$ under $𝔼[e^2 \mid Z] = \sigma^2$ is also defined. Section 12.16 Asymptotic Distribution of 2SLS. Source passage: Ch_12/Ch_12.md, lines 1037-1047; proof lines 1053-1090; manuscript p. 353.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2879-L2963)
