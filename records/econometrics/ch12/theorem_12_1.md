[Econometrics: records](../README.md) / [`ch12`](README.md)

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
