[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.3

**Depends on:** Theorem 13.1, Definition (13.7 linear GMM population matrices), Assumption 12.2

**Regime.** i.i.d. linear IV observations with finite fourth moments, positive definite instrument second moment, full-column-rank instrument-regressor cross-moment, valid instruments, and positive definite weight matrix W (or random weight matrix converging in probability to W > 0), inherited: Assumption 12.2

**Delivers.** Asymptotic normality of the centered, root-n-scaled linear GMM estimator with sandwich covariance matrix (13.7).

**Statement.**
**Theorem 13.3 Asymptotic Distribution of GMM Estimator**. Under Assumption 12.2, as $n \rightarrow \infty, \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} . \qquad (13.7)
$$

**Proof.**
Then

$$
    \left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑾\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right) \underset{p}{\longrightarrow} 𝑸^{\prime} 𝑾 𝑸
$$

and

$$
    \left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑾\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right) \underset{d}{\rightarrow} 𝑸^{\prime} 𝑾 \mathrm{N}(0, \Omega) .
$$

We conclude:

**Note (addendum).** Mathematical completion (complete proof including random weight matrices and w.p.a. 1 invertibility): Under `Assumption 12.2` (inheriting `Assumption 12.1`: i.i.d. $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$, finite fourth moments, $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ with $\ell \ge k$, $𝔼[Z e] = 0$, and $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$), let $\widehat{𝑾}$ be either a fixed symmetric matrix $𝑾 \gt 0$ or a random symmetric $\ell \times \ell$ matrix satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$ for scalars $c _ {n} \gt 0$ (rescaling $\widehat{𝑾}$ by $c _ {n}$ leaves $\widehat{\beta} _ {\mathrm{gmm}}$ in (13.6) algebraically unchanged). (1) *Sample Jacobian limit and w.p.a. 1 invertibility*: Because $𝔼\Vert ZX^{\prime}\Vert _ {F} = 𝔼[\Vert Z\Vert\Vert X\Vert] \le (𝔼\Vert Z\Vert^{2}𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, the i.i.d. WLLN (`Theorem 6.2`) gives $\widehat{𝑸} := n^{-1}𝒁^{\prime}𝑿 \xrightarrow{p} 𝑸$. Since $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$, `Theorem A.4` implies $𝑸^{\prime}𝑾𝑸 \gt 0$, so `Theorem 6.6` (CMT) yields $\widehat{𝑴} _ {n} := \widehat{𝑸}^{\prime}(c _ {n}\widehat{𝑾})\widehat{𝑸} \xrightarrow{p} 𝑸^{\prime}𝑾𝑸 \gt 0$. Because $\lbrace A \in ℝ^{k \times k} : A = A^{\prime} \gt 0\rbrace$ is open, the event $E _ {n} := \lbrace c _ {n}\widehat{𝑾} \gt 0 \text{ and } \widehat{𝑴} _ {n} \gt 0\rbrace$ satisfies $ℙ(E _ {n}) \to 1$ (so $\widehat{\beta} _ {\mathrm{gmm}}$ exists uniquely w.p.a. 1) and $\widehat{𝑴} _ {n}^{-1} \xrightarrow{p} (𝑸^{\prime}𝑾𝑸)^{-1}$. (2) *Moment CLT and Slutsky closure*: Since $Z _ {i}e _ {i}$ are i.i.d. with $𝔼[Z _ {i}e _ {i}] = 0$ and $\mathop{\mathrm{tr}}\nolimits(\Omega) = 𝔼[\Vert Z\Vert^{2}e^{2}] \lt \infty$ (`Theorem 12.2`), the multivariate Lindeberg–Lévy CLT (`Theorem 6.3`) gives $n^{-1/2}𝒁^{\prime}𝒆 \xrightarrow{d} U \sim \mathrm{N}(0, \Omega)$ (for time-series MDS moments, replace `Theorem 6.3` by Hall and Heyde (1980, Theorem 3.2)). Substituting $𝒀 = 𝑿\beta + 𝒆$ on $E _ {n}$ gives $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) = \widehat{𝑴} _ {n}^{-1}\widehat{𝑸}^{\prime}(c _ {n}\widehat{𝑾})(n^{-1/2}𝒁^{\prime}𝒆)$, so `Theorem 6.7` (Slutsky/CMT) and `Theorem 5.2` (with $𝑾^{\prime} = 𝑾$) yield $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} (𝑸^{\prime}𝑾𝑸)^{-1}𝑸^{\prime}𝑾U \sim \mathrm{N}(0, 𝑽 _ {\beta})$ with $𝑽 _ {\beta} \gt 0$ in (13.7) (Hansen (1982, Theorem 3.1); Newey and McFadden (1994, Theorem 3.4); if $\mathop{\mathrm{rank}}\nolimits(𝑸) \lt k$, $𝑸^{\prime}𝑾𝑸$ is singular and Gaussian asymptotics fail).

**Note.** Section 13.7 states the probability limit of the weighted sample cross-product and the asymptotically normal limit of the weighted sample moment vector immediately before the theorem. The same limiting distribution applies when a random weight matrix $\widehat{𝑾}$ (rescaled if needed) converges in probability to a positive definite limit $𝑾$. Section 13.7 Distribution of GMM Estimator. Source passage: Ch_13/Ch_13.md, lines 201-205; proof lines 187-199; manuscript p. 418.

**Note (references).** (1) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (2) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L599-L854). Also: [`theorem_13_3_rescaled`](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L868-L900)
