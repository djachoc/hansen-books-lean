[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 4 of 14

### Theorem 12.1

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.12 two-stage least squares estimator), Assumption 12.1

**Regime.** i.i.d.; E[Y_1^2] < inf, E&#124;&#124;X&#124;&#124;^2 < inf, E&#124;&#124;Z&#124;&#124;^2 < inf, E[ZZ'] > 0, rank(E[ZX']) = k, E[Ze] = 0; inherited: Assumption 12.1

**Delivers.** consistency beta_hat_2sls ->\_p beta as n -> inf

**Statement.**
**Theorem 12.1** Under Assumption 12.1, $\widehat{\beta} _ {2 \text { sls }} \xrightarrow[p]{ } \beta$ as $n \rightarrow \infty$.

**Proof.**
The proof of this consistency result is similar to that for least squares. Take the structural equation $𝒀=𝑿 \beta+𝒆$ in matrix format and substitute it into the expression for the estimator. We obtain

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}(𝑿 \beta+𝒆) \cr
    & =\beta+\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒆 . \qquad (12.39)
    \end{aligned}
$$

This separates out the stochastic component. Re-writing and applying the WLLN and CMT

$$
    \begin{gathered}
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} \cr
    \times\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝒆\right) \cr
    \underset{p}{\longrightarrow}\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} 𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝔼[Z e]=0
    \end{gathered}
$$

where

$$
    \begin{aligned}
    𝑸 _ {X Z} & =𝔼\left[X Z^{\prime}\right] \cr
    𝑸 _ {Z Z} & =𝔼\left[Z Z^{\prime}\right] \cr
    𝑸 _ {Z X} & =𝔼\left[Z X^{\prime}\right] .
    \end{aligned}
$$

The WLLN holds under Assumptions 12.1.1 and 12.1.2-4. The continuous mapping theorem applies if the matrices $𝑸 _ {Z Z}$ and $𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}$ are invertible, which hold under Assumptions 12.1.5 and 12.1.6. The final equality uses Assumption 12.1.7.

**Note (addendum).** Mathematical completion: In the first sentence of the printed proof, note that $𝒀$ denotes $𝒀 _ {1} = (Y _ {11}, \dots, Y _ {1n})^{\prime} \in ℝ^{n}$. Complete `Mathlib`-ready justification of every step under `Assumption 12.1`: (1) *Integrability and WLLN*: As verified under `Assumption 12.1` via `Result (Minkowski's Inequality B.34)` and `Result (Cauchy-Schwarz Inequality B.32)`, the i.i.d. summands $Z _ {i}Z _ {i}^{\prime} \in ℝ^{\ell \times \ell}$, $X _ {i}Z _ {i}^{\prime} \in ℝ^{k \times \ell}$, and $Z _ {i}e _ {i} \in ℝ^{\ell}$ all belong to $L^{1}(ℙ)$. By Khinchin's WLLN (`Theorem 6.1`, applied entrywise via `Result (6.2 componentwise convergence in probability)`), $\widehat{𝑸} _ {ZZ} := n^{-1}𝒁^{\prime}𝒁 \xrightarrow{p} 𝑸 _ {ZZ}$, $\widehat{𝑸} _ {XZ} := n^{-1}𝑿^{\prime}𝒁 \xrightarrow{p} 𝑸 _ {XZ}$, and $n^{-1}𝒁^{\prime}𝒆 \xrightarrow{p} 𝔼[Ze] = 0$ (part 7 of `Assumption 12.1`). (2) *Invertibility w.p.a. 1 and CMT*: By part 5 of `Assumption 12.1`, $𝑸 _ {ZZ} \gt 0$, hence $𝑸 _ {ZZ}^{-1} \gt 0$ (`Theorem A.4`, part 2). By part 6 of `Assumption 12.1`, $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$, so for every $v \in ℝ^{k} \setminus \lbrace0\rbrace$, $𝑸 _ {ZX}v \neq 0$ and therefore $v^{\prime}(𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})v = \Vert 𝑸 _ {ZZ}^{-1/2}𝑸 _ {ZX}v\Vert^{2} \gt 0$ (`Theorem A.4`), proving $𝑴 _ {XZ} := 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX} \gt 0$. Since the determinant is continuous and $\mathrm{GL} _ {\ell}(ℝ), \mathrm{GL} _ {k}(ℝ)$ are open, the event $E _ {n} := \lbrace\det(\widehat{𝑸} _ {ZZ}) \gt 0 \text{ and } \det(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX}) \gt 0\rbrace$ satisfies $ℙ(E _ {n}) \to 1$ (determining $\widehat{\beta} _ {2\mathrm{sls}}$ uniquely on $E _ {n}$, with arbitrary measurable assignment on $E _ {n}^{c}$ not affecting convergence in probability). Because $(A, B, c) \mapsto (B A^{-1} B^{\prime})^{-1} B A^{-1} c$ is continuous on $\mathrm{GL} _ {\ell}(ℝ) \times \lbrace B : \det(B A^{-1} B^{\prime}) \neq 0\rbrace \times ℝ^{\ell}$ and $(𝑸 _ {Z Z}, 𝑸 _ {X Z}, 0)$ lies in this open domain, `Theorem 6.6` delivers $\widehat{\beta} _ {2\mathrm{sls}} - \beta \xrightarrow{p} 𝑴 _ {XZ}^{-1}𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}\cdot 0 = 0$. Counterexample if part 6 ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$) is dropped: in the scalar model $Y _ {1i} = X _ {i}\beta + e _ {i}$ with $X _ {i} = u _ {i}$, $Z _ {i} \sim \mathrm{N}(0, 1)$ independent of $(e _ {i}, u _ {i})$, $𝔼[e _ {i}] = 𝔼[u _ {i}] = 0$, $\mathop{\mathrm{var}}\nolimits(e _ {i}) = \mathop{\mathrm{var}}\nolimits(u _ {i}) = 1$, and $\mathop{\mathrm{Cov}}\nolimits(e _ {i}, u _ {i}) = \rho$ with ${0 \lt \vert\rho\vert \lt 1}$, all parts of `Assumption 12.1` except part 6 hold ($𝑸 _ {Z X} = 0$), yet $\widehat{\beta} _ {2\mathrm{sls}} - \beta \xrightarrow{d} \rho + \sqrt{1 - \rho^{2}}\thinspace\mathrm{Cauchy}(0, 1)$ (`Result (12.35 asymptotic distribution of IV and t-statistic under identification failure)`) fails to converge in probability.

**Note.** The proof appears in the running text of Section 12.15 following the brief commentary after the theorem box. Section 12.15 Consistency of 2SLS. Source passage: Ch_12/Ch_12.md, lines 985-985; proof lines 993-1022; manuscript p. 352.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2192-L2436)

---

### Assumption 12.2

**Depends on:** Assumption 12.1

**Statement.**
**Assumption 12.2** In addition to Assumption 12.1,

1. $𝔼\left[Y _ {1}^{4}\right]\lt\infty$.
2. $𝔼\Vert X\Vert^{4}\lt\infty$.
3. $𝔼\Vert Z\Vert^{4}\lt\infty$.
4. $\Omega=𝔼\left[Z Z^{\prime} e^{2}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: Under `Assumption 12.1` together with parts 1–3 of `Assumption 12.2` ($(Y _ {1}, X, Z) \in L^{4}(ℙ){}$), `Result (Minkowski's Inequality B.34)` gives $(𝔼[e^{4}])^{1/4} \le (𝔼[Y _ {1}^{4}])^{1/4} + \Vert\beta\Vert(𝔼\Vert X\Vert^{4})^{1/4} \lt \infty$, and `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\Vert Ze\Vert^{2} \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$, ensuring that the moment score $Z _ {i}e _ {i}$ lies in $L^{2}(ℙ; ℝ^{\ell})$ so $\Omega := 𝔼[ZZ^{\prime}e^{2}]$ is finite and symmetric positive semidefinite. Note that for `Theorem 12.2` alone (asymptotic normality of $\widehat{\beta} _ {2\mathrm{sls}}$), finite fourth moments of $(Y _ {1}, X, Z)$ are sufficient but *stronger* than necessary: `Assumption 12.1` plus direct $L^{2}$ integrability $𝔼[\Vert Z\Vert^{2}e^{2}] \lt \infty$ already suffices for the Lindeberg–Lévy CLT (`Theorem 6.3`), whereas parts 1–3 ($𝔼[Y _ {1}^{4}], 𝔼\Vert X\Vert^{4}, 𝔼\Vert Z\Vert^{4} \lt \infty$) are a convenient sufficient (not a necessary) condition used in `Theorem 12.3` and `Theorem 12.8` so that $Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} \in L^{1}(ℙ)$ and the cross-terms $Z _ {i}Z _ {i}^{\prime}X _ {i}^{\prime}e _ {i}$ and $\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert^{2}$ obey the WLLN! Finally, part 4 (${\Omega \gt 0}$) rules out a.s. vanishing of $(c^{\prime}Z)e$ for $c \neq 0$ (and holds automatically under part 5 of `Assumption 12.1` whenever $𝔼[e^{2} \mid Z] \ge \underline{\sigma}^{2} \gt 0$ $ℙ$-a.s., since $\Omega = 𝔼[ZZ^{\prime}𝔼[e^{2} \mid Z]] \ge \underline{\sigma}^{2}𝑸 _ {ZZ} \gt 0$).

**Note.** Strengthens Assumption 12.1 with finite fourth moments of $Y _ 1$, $X$, and $Z$, and positive definiteness of $\Omega = 𝔼[ZZ'e^2]$. Section 12.16 Asymptotic Distribution of 2SLS. Source passage: Ch_12/Ch_12.md, lines 1028-1033; manuscript p. 353.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2064-L2079)

---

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

---

### Result (12.17 monotonicity of homoskedastic 2SLS asymptotic variance in the instrument set)

**Depends on:** Definition (12.12 two-stage least squares estimator), Assumption 12.2, Theorem 12.2

**Regime.** i.i.d. with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2 and partitioned valid instruments Z = (Z_a, Z_b) with dim(Z_a) >= k; inherited: Assumption 12.2

**Delivers.** matrix-order inequality avar[beta_hat] <= avar[beta_hat_a], strict when E[XZ_b'] != 0 after orthogonalizing Z_b to Z_a

**Statement.**
What we have shown is that the asymptotic variance of the 2SLS estimator is decreasing as the number of instruments increases. From the viewpoint of asymptotic efficiency this means that it is better to use more instruments (when they are available and are all known to be valid instruments).

**Proof.**
It is instructive to examine the asymptotic variance of the 2SLS estimator to understand the factors which determine the precision (or lack thereof) of the estimator. As in the least squares case it is more transparent to examine the variance under the assumption of homoskedasticity. In this case the asymptotic variance takes the form

$$
    \begin{aligned}
    𝑽 _ {\beta}^{0} & =\left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} \sigma^{2} \cr
    & =\left(𝔼\left[X Z^{\prime}\right]\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} 𝔼\left[Z X^{\prime}\right]\right)^{-1} 𝔼\left[e^{2}\right] .
    \end{aligned}
$$

As in the least squares case we can see that the variance of $\widehat{\beta} _ {2 \text { sls }}$ is increasing in the variance of the error $e$ and decreasing in the variance of $X$. What is different is that the variance is decreasing in the (matrixvalued) correlation between $X$ and $Z$.

It is also useful to observe that the variance expression is not affected by the variance structure of $Z$. Indeed, $𝑽 _ {\beta}^{0}$ is invariant to rotations of $Z$ (if you replace $Z$ with $𝑪 Z$ for invertible $𝑪$ the expression does not change). This means that the variance expression is not affected by the scaling of $Z$ and is not directly affected by correlation among the $Z$.

We can also use this expression to examine the impact of increasing the instrument set. Suppose we partition $Z=\left(Z _ {a}, Z _ {b}\right)$ where $\mathop{\mathrm{dim}}\nolimits\left(Z _ {a}\right) \geq k$ so we can construct a 2SLS estimator using $Z _ {a}$ alone. Let $\widehat{\beta} _ {a}$ and $\widehat{\beta}$ denote the 2SLS estimators constructed using the instrument sets $Z _ {a}$ and $\left(Z _ {a}, Z _ {b}\right)$, respectively. Without loss of generality we can assume that $Z _ {a}$ and $Z _ {b}$ are uncorrelated (if not, replace $Z _ {b}$ with the projection error after projecting onto $Z _ {a}$ ). In this case both $𝔼\left[Z Z^{\prime}\right]$ and $\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$ are block diagonal so

$$
    \begin{aligned}
    \mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] & =\left(𝔼\left[X Z^{\prime}\right]\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} 𝔼\left[Z X^{\prime}\right]\right)^{-1} \sigma^{2} \cr
    & =\left(𝔼\left[X Z _ {a}^{\prime}\right]\left(𝔼\left[Z _ {a} Z _ {a}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {a} X^{\prime}\right]+𝔼\left[X Z _ {b}^{\prime}\right]\left(𝔼\left[Z _ {b} Z _ {b}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {b} X^{\prime}\right]\right)^{-1} \sigma^{2} \cr
    & \leq\left(𝔼\left[X Z _ {a}^{\prime}\right]\left(𝔼\left[Z _ {a} Z _ {a}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {a} X^{\prime}\right]\right)^{-1} \sigma^{2} \cr
    & =\mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {a}\right]
    \end{aligned}
$$

with strict inequality if $𝔼\left[X Z _ {b}^{\prime}\right] \neq 0$. Thus the 2SLS estimator with the full instrument set has a smaller asymptotic variance than the estimator with the smaller instrument set.

**Note (addendum).** Mathematical completion: Assume `Assumption 12.2` holds for the full instrument vector $Z = (Z _ {a}^{\prime}, Z _ {b}^{\prime})^{\prime} \in ℝ^{\ell _ {a} + \ell _ {b}}$ together with conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2} \gt 0$ and subset identification $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ (requiring $\ell _ {a} \ge k$, not merely $\ell _ {a} \ge k$ without full rank!). Complete justification of every step and two essential precision clarifications: (1) *Exact orthogonalization and invariance*: For any $𝑪 \in \mathrm{GL} _ {\ell}(ℝ)$, replacing $Z$ with $\widetilde{Z} := 𝑪Z$ replaces $𝑸 _ {X Z}𝑸 _ {Z Z}^{-1}𝑸 _ {Z X}$ with $𝑸 _ {XZ}𝑪^{\prime}(𝑪𝑸 _ {ZZ}𝑪^{\prime})^{-1}𝑪𝑸 _ {ZX} = 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$. Choosing the nonsingular lower-block-triangular matrix $𝑪 := \bigl[\substack{𝑰 _ {\ell _ {a}}\cr -𝑸 _ {Z _ {b}Z _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}}\mkern4mu \substack{0\cr 𝑰 _ {\ell _ {b}}}\bigr]$ transforms $Z$ into $(Z _ {a}^{\prime}, \widetilde{Z} _ {b}^{\prime})^{\prime}$ where $\widetilde{Z} _ {b} := Z _ {b} - 𝑸 _ {Z _ {b}Z _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}Z _ {a}$ satisfies $𝔼[Z _ {a}\widetilde{Z} _ {b}^{\prime}] = 0$ and $𝑸 _ {\widetilde{Z} _ {b}\widetilde{Z} _ {b}} = 𝑸 _ {Z _ {b}Z _ {b}} - 𝑸 _ {Z _ {b}Z _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}𝑸 _ {Z _ {a}Z _ {b}} \gt 0$ (Schur complement of $𝑸 _ {Z _ {a}Z _ {a}} \gt 0$ in $𝑸 _ {ZZ} \gt 0$, `Result (A.6 partitioned matrix inverse)`). (2) *Loewner inverse monotonicity and exact strictness condition*: Define $𝑴 _ {a} := 𝑸 _ {XZ _ {a}}𝑸 _ {Z _ {a}Z _ {a}}^{-1}𝑸 _ {Z _ {a}X} \gt 0$ and $\boldsymbol{\Delta} _ {b} := 𝑸 _ {X\widetilde{Z} _ {b}}𝑸 _ {\widetilde{Z} _ {b}\widetilde{Z} _ {b}}^{-1}𝑸 _ {\widetilde{Z} _ {b}X} \ge 0$, so $𝑴 := 𝑴 _ {a} + \boldsymbol{\Delta} _ {b} \ge 𝑴 _ {a} \gt 0$. By Loewner-order inversion (Horn and Johnson (2012, Corollary 7.7.4)) and `Result (A.6 Woodbury matrix identity)`, $𝑴 _ {a}^{-1} - 𝑴^{-1} = 𝑴 _ {a}^{-1}𝑸 _ {X\widetilde{Z} _ {b}}\big(𝑸 _ {\widetilde{Z} _ {b}\widetilde{Z} _ {b}} + 𝑸 _ {\widetilde{Z} _ {b}X}𝑴 _ {a}^{-1}𝑸 _ {X\widetilde{Z} _ {b}}\big)^{-1}𝑸 _ {\widetilde{Z} _ {b}X}𝑴 _ {a}^{-1} \ge 0$, proving $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] = \sigma^{2}𝑴^{-1} \le \sigma^{2}𝑴 _ {a}^{-1} = \mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {a}]$. Precision note on \"strict inequality if $𝔼[X\widetilde{Z} _ {b}^{\prime}] \neq 0$\": when $𝑸 _ {X\widetilde{Z} _ {b}} \neq 0$, $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] \neq \mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {a}]$ with strictly smaller trace ($\mathop{\mathrm{tr}}\nolimits(𝑴^{-1}) \lt \mathop{\mathrm{tr}}\nolimits(𝑴 _ {a}^{-1}){}$), whereas strict Loewner definiteness $v^{\prime}𝑴^{-1}v \lt v^{\prime}𝑴 _ {a}^{-1}v$ for *every* $v \in ℝ^{k} \setminus \lbrace0\rbrace$ holds if and only if $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {X\widetilde{Z} _ {b}}) = k$ (for instance, on the exogenous block $Z _ {1} \subseteq Z _ {a}$, if $Z _ {1} \perp Y _ {2}$ and $Z _ {1} \perp Z _ {b}$, adding $Z _ {b}$ strictly reduces $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {2}]$ while leaving $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}]$ unchanged!). (3) *Counterexample under conditional heteroskedasticity*: Without $𝔼[e^{2} \mid Z] = \sigma^{2}$, adding a valid, relevant instrument $Z _ {b}$ can *strictly increase* the 2SLS asymptotic variance! Take $k = 1$, $(Z _ {a}, Z _ {b})$ with $𝔼[Z _ {a}^{2}] = 𝔼[Z _ {b}^{2}] = 1$, $𝔼[Z _ {a}Z _ {b}] = 0$, $𝔼[X Z _ {a}] = 𝔼[X Z _ {b}] = 1$, $𝔼[Z _ {a}e] = 𝔼[Z _ {b}e] = 0$, $𝔼[Z _ {a}Z _ {b}e^{2}] = 0$, $𝔼[Z _ {a}^{2}e^{2}] = 1$, and heteroskedastic $𝔼[Z _ {b}^{2}e^{2}] = 4$: then $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {a}] = 1^{-2}(1) = 1$, whereas $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta}] = (1 + 1)^{-2}(1 + 4) = 5/4 \gt 1$!

**Note.** The block-diagonal homoskedastic variance comparison precedes the summary claim in Section 12.17. Section 12.17 Determinants of 2SLS Variance. Source passage: Ch_12/Ch_12.md, lines 1120-1120; proof lines 1094-1118; manuscript p. 355.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2967-L3612)

---

### Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Statement.**
Estimation of the asymptotic covariance matrix $𝑽 _ {\beta}$ is done using similar techniques as for least squares estimation. The estimator is constructed by replacing the population moment matrices by sample counterparts. Thus

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1}\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{\Omega} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1} \qquad (12.40)
$$

where

$$
    \begin{aligned}
    \widehat{𝑸} _ {Z Z} & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}=\frac{1}{n} 𝒁^{\prime} 𝒁 \cr
    \widehat{𝑸} _ {X Z} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Z _ {i}^{\prime}=\frac{1}{n} 𝑿^{\prime} 𝒁 \cr
    \widehat{\Omega} & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \widehat{e} _ {i}^{2} \cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}} .
    \end{aligned}
$$

The homoskedastic covariance matrix can be estimated by

$$
    \begin{aligned}
    \widehat{𝑽} _ {\beta}^{0} & =\left(\widehat{𝑸} _ {X Z} \widehat{𝑸} _ {Z Z}^{-1} \widehat{𝑸} _ {Z X}\right)^{-1} \widehat{\sigma}^{2} \cr
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
    \end{aligned}
$$

Standard errors for the coefficients are obtained as the square roots of the diagonal elements of $n^{-1} \widehat{𝑽} _ {\beta}$. Confidence intervals, t-tests, and Wald tests may all be constructed from the coefficient and covariance matrix estimates exactly as for least squares regression.

**Note (addendum).** Mathematical completion: In (12.40) and the residual definition $\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {2\mathrm{sls}}$, note that $Y _ {i}$ denotes $Y _ {1i}$. Finite-sample positive semidefiniteness and invertibility properties are immediate for Lean 4: whenever $\widehat{𝑸} _ {ZZ} = n^{-1}𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸} _ {ZX}) = k$ (the exact event on which $\widehat{\beta} _ {2\mathrm{sls}}$ exists), $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}Z _ {i}Z _ {i}^{\prime} \ge 0$ is a sum of symmetric rank-at-most-1 positive semidefinite matrices, so $\widehat{𝑽} _ {\beta} \ge 0$ and $\widehat{𝑽} _ {\beta}^{0} \ge 0$ always hold, ensuring all diagonal entries are nonnegative and standard errors $s(\widehat{\beta} _ {2\mathrm{sls},j}) := (n^{-1}[\widehat{𝑽} _ {\beta}] _ {jj})^{1/2} \ge 0$ are real. Strict positive definiteness $\widehat{𝑽} _ {\beta} \gt 0$ (required for Wald inversion in `Definition (12.21 Wald statistic for 2SLS)`) holds if and only if $\mathop{\mathrm{rank}}\nolimits\big(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}𝒁^{\prime}\mathop{\mathrm{diag}}\nolimits(\widehat{e} _ {1}, \dots, \widehat{e} _ {n})\big) = k$ (requiring at least $k$ non-zero residuals $\widehat{e} _ {i} \neq 0$). Note also that under conditional heteroskedasticity ($𝔼[ZZ^{\prime}e^{2}] \neq 𝔼[e^{2}]𝑸 _ {ZZ}$), $𝑽 _ {\beta}^{0} := (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝔼[e^{2}]$ generally differs from the true asymptotic covariance $𝑽 _ {\beta}$ of `Theorem 12.2`, rendering $\widehat{𝑽} _ {\beta}^{0}$ inconsistent for $\mathop{\mathrm{avar}}\nolimits[\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta)]$.

**Note.** Defines the heteroskedasticity-robust 2SLS covariance estimator $\widehat{𝑽} _ \beta$ in (12.40), the homoskedastic estimator $\widehat{𝑽} _ \beta^0$, and 2SLS standard errors using structural residuals $\widehat{e} _ i = Y _ i - X _ i'\widehat{\beta} _ {2\mathrm{sls}}$. Section 12.18 Covariance Matrix Estimation. Source passage: Ch_12/Ch_12.md, lines 1126-1152; manuscript p. 355.

---

### Theorem 12.3

**Depends on:** Assumption 12.2, Theorem 12.1, Theorem 12.2, Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators), Exercise 12.6

**Regime.** i.i.d. with finite fourth moments of (Y_1, X, Z) and Omega > 0 (plus conditional homoskedasticity for the interpretation of V_beta^0); inherited: Assumption 12.2

**Delivers.** consistency V_hat_beta^0 ->\_p V_beta^0 and V_hat_beta ->\_p V_beta

**Statement.**
**Theorem 12.3** Under Assumption 12.2, as $n \rightarrow \infty, \widehat{𝑽} _ {\beta}^{0} \xrightarrow[p]{ } 𝑽 _ {\beta}^{0}$ and $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Proof.** Not proved in source. The book says: "To prove Theorem 12.3 the key is to show $\widehat{\Omega} \xrightarrow[p]{ } \Omega$ as the other convergence results were established in the proof of consistency. We defer this to Exercise 12.6."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 12.3): Under `Assumption 12.2`, we supply the complete step-by-step proof that $\widehat{𝑽} _ {\beta}^{0} \xrightarrow{p} 𝑽 _ {\beta}^{0} := (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝔼[e^{2}]$ and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (White (1982, Theorem 3.5); Newey and McFadden (1994, Theorem 4.2)). Let $\Delta _ {n} := \widehat{\beta} _ {2\mathrm{sls}} - \beta$; by `Theorem 12.1`, $\Vert\Delta _ {n}\Vert \xrightarrow{p} 0$, and from `Theorem 12.1`'s proof $(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})^{-1} \xrightarrow{p} (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}$ and $\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1} \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}$. Step 1 (*Fourth-moment integrability*): As proved in `Theorem 12.2` via `Result (Minkowski's Inequality B.34)`, $𝔼[e^{4}] \lt \infty$ under parts 1–2 of `Assumption 12.2`. By `Result (Cauchy-Schwarz Inequality B.32)` and `Result (Hölder's Inequality B.31)` under parts 2–3 of `Assumption 12.2`, we have $𝔼[\Vert Z\Vert^{2}e^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$, $𝔼[\Vert Z\Vert^{2}\Vert X\Vert^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, and $𝔼[\Vert Z\Vert^{2}\Vert X\Vert\vert e\vert] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[\Vert X\Vert^{2}e^{2}])^{1/2} \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼\Vert X\Vert^{4})^{1/4}(𝔼[e^{4}])^{1/4} \lt \infty$, as well as $𝔼[e^{2}] \lt \infty$, $𝔼[\Vert X\Vert\vert e\vert] \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$, and $𝔼\Vert X\Vert^{2} \lt \infty$. Step 2 (*Consistency of* $\widehat{\Omega}$): Substituting $\widehat{e} _ {i} = Y _ {1i} - X _ {i}^{\prime}\widehat{\beta} _ {2\mathrm{sls}} = e _ {i} - X _ {i}^{\prime}\Delta _ {n}$ yields $\widehat{e} _ {i}^{2} - e _ {i}^{2} = -2e _ {i}X _ {i}^{\prime}\Delta _ {n} + (X _ {i}^{\prime}\Delta _ {n})^{2}$. Using the Frobenius norm $\Vert Z _ {i}Z _ {i}^{\prime}\Vert _ {F} = \Vert Z _ {i}\Vert^{2}$, the triangle inequality, and $\vert X _ {i}^{\prime}\Delta _ {n}\vert \le \Vert X _ {i}\Vert\Vert\Delta _ {n}\Vert$, we bound $\Vert\widehat{\Omega} - n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}\Vert _ {F} \le \frac{1}{n}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\vert\widehat{e} _ {i}^{2} - e _ {i}^{2}\vert \le 2\Vert\Delta _ {n}\Vert\big(\frac{1}{n}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert\vert e _ {i}\vert\big) + \Vert\Delta _ {n}\Vert^{2}\big(\frac{1}{n}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert^{2}\big)$. By Khinchin's WLLN (`Theorem 6.1`) and Step 1, $n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} \xrightarrow{p} 𝔼[ZZ^{\prime}e^{2}] = \Omega$, $n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert\vert e _ {i}\vert \xrightarrow{p} 𝔼[\Vert Z\Vert^{2}\Vert X\Vert\vert e\vert] \lt \infty$, and $n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert^{2} \xrightarrow{p} 𝔼[\Vert Z\Vert^{2}\Vert X\Vert^{2}] \lt \infty$; since $\Vert\Delta _ {n}\Vert = o _ {p}(1)$, `Theorem 6.6` gives $\Vert\widehat{\Omega} - n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}\Vert _ {F} \xrightarrow{p} 0$ and hence $\widehat{\Omega} \xrightarrow{p} \Omega$ by the triangle inequality. Step 3 (*Consistency of* $\widehat{\sigma}^{2}$, $\widehat{𝑽} _ {\beta}^{0}$*, and* $\widehat{𝑽} _ {\beta}$): Identically, $\vert\widehat{\sigma}^{2} - n^{-1}\sum _ {i=1}^{n}e _ {i}^{2}\vert \le 2\Vert\Delta _ {n}\Vert(n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert\vert e _ {i}\vert) + \Vert\Delta _ {n}\Vert^{2}(n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}) \xrightarrow{p} 0$ while $n^{-1}\sum _ {i=1}^{n}e _ {i}^{2} \xrightarrow{p} 𝔼[e^{2}]$ by `Theorem 6.1`, giving $\widehat{\sigma}^{2} \xrightarrow{p} 𝔼[e^{2}]$. Applying `Theorem 6.6` to the continuous matrix products $(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})^{-1}\widehat{\sigma}^{2}$ and $(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})^{-1}(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{\Omega}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})(\widehat{𝑸} _ {XZ}\widehat{𝑸} _ {ZZ}^{-1}\widehat{𝑸} _ {ZX})^{-1}$ establishes $\widehat{𝑽} _ {\beta}^{0} \xrightarrow{p} 𝑽 _ {\beta}^{0}$ and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. Dropping fourth moments falsifies $\widehat{\Omega} \xrightarrow{p} \Omega$: if $X _ {i} = Z _ {i}$ is scalar with symmetric Pareto($\alpha = 3$) tails ($𝔼[Z^{2}] \lt \infty$ but $𝔼[Z^{4}] = \infty$) and $e _ {i} = Z _ {i}\xi _ {i}$ with independent Rademacher $\xi _ {i} \in \lbrace\pm 1\rbrace$, `Assumption 12.1` holds ($𝔼[Z e] = 0$, $𝔼[e^{2}] = 𝔼[Z^{2}] \lt \infty$), yet $𝔼[Z^{2}e^{2}] = 𝔼[Z^{4}] = \infty$ so $\widehat{\Omega}$ diverges in probability to $+\infty$.

**Note.** The book defers the proof to Exercise 12.6, which is marked UNVERIFIED (an exercise posed without a solution). Here $𝑽 _ \beta^0 = (𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX})^{-1}𝔼[e^2]$ is the population counterpart defined in Sections 12.16-12.17. Section 12.18 Covariance Matrix Estimation. Source passage: Ch_12/Ch_12.md, lines 1156-1156; manuscript p. 355.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) White, Halbert (1982): “Instrumental variables regression with independent observations,” *Econometrica*, 50, 483-499. · [DOI 10.2307/1912639](https://doi.org/10.2307/1912639)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L3616-L3917)

---

[Previous part](part_03.md) · [Next part](part_05.md)
