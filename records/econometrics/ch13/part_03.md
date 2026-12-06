[Econometrics: records](../README.md) / [`ch13`](../ch13.md) / part 3 of 6

### Result (13.15 closed-form linearly constrained GMM estimator)

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Theorem 13.1, Exercise 13.6

**Regime.** Deterministic linear IV GMM criterion minimization subject to full-rank linear constraints R' beta = c with fixed positive definite weight matrix W and invertible weighted cross-products. No moment condition.

**Delivers.** Closed-form linearly constrained GMM estimator (13.16) as a linear adjustment of the unconstrained GMM estimator.

**Statement.**
Suppose the weight matrix $𝑾$ is fixed. Using the methods of Chapter 8 it is straightforward to derive that the constrained GMM estimator is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

**Proof.** Not proved in source. The book says: "(For details, see Exercise 13.6.)"

**Note (addendum).** Mathematical completion (omitted derivation and global-optimality proof): Assume $𝒀 \in ℝ^{n}$, $𝑿 \in ℝ^{n \times k}$, $𝒁 \in ℝ^{n \times \ell}$, symmetric $𝑾 \in ℝ^{\ell \times \ell}$ such that $𝑴 := 𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 \gt 0$ (e.g., $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$), and $𝑹 \in ℝ^{k \times q}$ ($1 \le q \le k$) with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, so $𝑹^{\prime}𝑴^{-1}𝑹 \gt 0$ is invertible (`Theorem A.4`). By the orthogonal decomposition established in `Theorem 13.1`, $J(\beta) = J(\widehat{\beta} _ {\mathrm{gmm}}) + n^{-1}(\beta - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}})$ for all $\beta \in ℝ^{k}$, where $J(\widehat{\beta} _ {\mathrm{gmm}})$ is independent of $\beta$. Forming the Lagrangian $ℒ(\beta, \lambda) = \frac{1}{2}(\beta - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}}) + \lambda^{\prime}(𝑹^{\prime}\beta - 𝒄)$ gives $\nabla _ {\beta}ℒ = 𝑴(\beta - \widehat{\beta} _ {\mathrm{gmm}}) + 𝑹\lambda = 0 \iff \beta = \widehat{\beta} _ {\mathrm{gmm}} - 𝑴^{-1}𝑹\lambda$; premultiplying by $𝑹^{\prime}$ and imposing $𝑹^{\prime}\beta = 𝒄$ yields $(𝑹^{\prime}𝑴^{-1}𝑹)\widehat{\lambda} = 𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄$, whence $\widehat{\lambda} = (𝑹^{\prime}𝑴^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄)$ and substituting $\widehat{\lambda}$ produces $\widehat{\beta} _ {\mathrm{cgmm}}$ in (13.16). To verify *strict global optimality* on $B _ {𝑹, 𝒄} := \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ directly without second-order calculus: for every $\beta \in B _ {𝑹, 𝒄}$, $𝑹^{\prime}(\beta - \widehat{\beta} _ {\mathrm{cgmm}}) = 𝒄 - 𝒄 = 0$ implies $(\beta - \widehat{\beta} _ {\mathrm{cgmm}})^{\prime}𝑴(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}}) = -(\beta - \widehat{\beta} _ {\mathrm{cgmm}})^{\prime}𝑹\widehat{\lambda} = 0$, so $J(\beta) = J(\widehat{\beta} _ {\mathrm{cgmm}}) + n^{-1}(\beta - \widehat{\beta} _ {\mathrm{cgmm}})^{\prime}𝑴(\beta - \widehat{\beta} _ {\mathrm{cgmm}}) \gt J(\widehat{\beta} _ {\mathrm{cgmm}})$ for all $\beta \in B _ {𝑹, 𝒄} \setminus \lbrace\widehat{\beta} _ {\mathrm{cgmm}}\rbrace$.

**Note.** The book defers the derivation to Exercise 13.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 403-407; manuscript p. 424.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2183-L2303)

---

### Theorem 13.9

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.3, Definition (13.7 linear GMM population matrices), Exercise 13.8, Assumption 12.2, Assumption 8.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with true full-rank linear restriction R' beta = c under Assumption 8.3 and positive definite weight matrix W, inherited: Assumption 12.2, Assumption 8.3

**Delivers.** Asymptotic normality and covariance matrix (13.18) of the linearly constrained GMM estimator (13.16).

**Statement.**
**Theorem 13.9** Under Assumptions 12.2 and 8.3, for the constrained GMM estimator (13.16), $\sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\mathrm{cgmm}}\right)$ as $n \rightarrow \infty$, where

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) . \qquad (13.17)
$$

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} . \qquad (13.7)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 13.8."

**Note (addendum).** Mathematical completion (omitted proof of constrained GMM asymptotic normality): Assume `Assumption 12.2`, symmetric $𝑾 \gt 0$ (or random symmetric $\widehat{𝑾}$ with $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$), and `Assumption 8.3` specialized to $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ (so $𝑹^{\prime}\beta = 𝒄$ holds at the true $\beta$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $1 \le q \le k$). Set $\widehat{𝑴} _ {n} := \widehat{𝑸}^{\prime}(c _ {n}\widehat{𝑾})\widehat{𝑸} = c _ {n}n^{-2}𝑿^{\prime}𝒁\widehat{𝑾}𝒁^{\prime}𝑿$ and $𝑴 := 𝑸^{\prime}𝑾𝑸 \gt 0$. By `Theorem 13.3`, $ℙ(\widehat{𝑴} _ {n} \gt 0) \to 1$, $\widehat{𝑴} _ {n} \xrightarrow{p} 𝑴$, and $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$. On $\lbrace\widehat{𝑴} _ {n} \gt 0\rbrace$, substituting $𝒄 = 𝑹^{\prime}\beta$ into (13.16) (`Result (13.15 closed-form linearly constrained GMM estimator)`) cancels the scalar factor $c _ {n}^{-1}n^{2}$ and yields (13.17): $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = \widehat{𝑨} _ {n}\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta)$ where $\widehat{𝑨} _ {n} := 𝑰 _ {k} - \widehat{𝑴} _ {n}^{-1}𝑹(𝑹^{\prime}\widehat{𝑴} _ {n}^{-1}𝑹)^{-1}𝑹^{\prime}$. Because $𝑴 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ imply $𝑹^{\prime}𝑴^{-1}𝑹 \gt 0$ (`Theorem A.4`), `Theorem 6.6` gives $\widehat{𝑨} _ {n} \xrightarrow{p} 𝑨 := 𝑰 _ {k} - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime}$, an oblique projector onto $\ker(𝑹^{\prime})$ of rank $k - q$. By `Theorem 6.7` (Slutsky/CMT) and `Theorem 5.2`, $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑨𝑽 _ {\beta}𝑨^{\prime})$; expanding $(𝑰 _ {k} - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime})𝑽 _ {\beta}(𝑰 _ {k} - 𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime}𝑴^{-1})$ into its four bilinear pieces yields (13.18), a singular Gaussian covariance of rank $k - q$ ($𝑹^{\prime}𝑽 _ {\mathrm{cgmm}}𝑹 = 0$; note that when $𝑾 \ne c\Omega^{-1}$, $𝑽 _ {\beta} - 𝑽 _ {\mathrm{cgmm}}$ need not be positive semidefinite).

**Note.** Under $𝒄 = 𝑹^{\prime}\beta$, substituting into (13.16) gives the centered linear representation (13.17). The book defers the proof to Exercise 13.8, and the estimator formula (13.16) depends on Exercise 13.6; both Exercise 13.6 and Exercise 13.8 are marked UNVERIFIED (exercises posed without solutions). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 419-427; manuscript p. 424.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2314-L2497)

---

### Result (13.15 efficient linearly constrained GMM estimator)

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Result (13.15 closed-form linearly constrained GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.12 GMM covariance matrix estimators and standard errors), Exercise 13.7

**Regime.** Deterministic algebraic specialization of linearly constrained GMM (13.16) when the weight matrix is set to the unconstrained efficient weight matrix estimate W = Omega_hat^{-1}. No moment condition.

**Delivers.** Equivalence of the efficient linearly constrained GMM formula (13.19) with the efficient minimum distance formula (8.25).

**Statement.**
Now suppose that the the weight matrix is set as $𝑾=\widehat{\Omega}^{-1}$, the efficient weight matrix from unconstrained estimation. In this case the constrained GMM estimator can be written as

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

which is the same formula (8.25) as efficient minimum distance. (For details, see Exercise 13.7.)

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.** Not proved in source. The book says: "(For details, see Exercise 13.7.)"

**Note (addendum).** Mathematical completion (omitted finite-sample derivation): Assume $\widehat{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, so the unconstrained efficient covariance estimator $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$ in (13.11) is symmetric positive definite ($\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$) and $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 \gt 0$. Setting $𝑾 = \widehat{\Omega}^{-1}$ in `Result (13.15 closed-form linearly constrained GMM estimator)` gives $𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 = n^{2}\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸} = n^{2}\widehat{𝑽} _ {\beta}^{-1}$, hence $(𝑿^{\prime}𝒁\widehat{\Omega}^{-1}𝒁^{\prime}𝑿)^{-1} = n^{-2}\widehat{𝑽} _ {\beta}$. Substituting this into (13.16) cancels $n^{-2}$ against $(n^{-2})^{-1} = n^{2}$: $(n^{-2}\widehat{𝑽} _ {\beta})𝑹(𝑹^{\prime}(n^{-2}\widehat{𝑽} _ {\beta})𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄) = \widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄)$, yielding (13.19) identically and matching the efficient minimum distance formula (8.25).

**Note.** The book defers the derivation to Exercise 13.7, and (13.16) depends on Exercise 13.6; both Exercise 13.6 and Exercise 13.7 are marked UNVERIFIED (exercises posed without solutions). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 431-437; manuscript p. 424.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2501-L2553)

---

### Theorem 13.10

**Depends on:** Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.4, Theorem 13.9, Exercise 13.9, Assumption 12.2, Assumption 8.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with true full-rank linear restriction R' beta = c under Assumption 8.3 and efficient weight matrix W = Omega_hat^{-1}, inherited: Assumption 12.2, Assumption 8.3

**Delivers.** Asymptotic normality and simplified covariance matrix (13.20) of the efficient linearly constrained GMM estimator (13.19).

**Statement.**
**Theorem 13.10** Under Assumptions 12.2 and 8.3, for the efficient constrained GMM estimator (13.19), $\sqrt{n}\left(\widehat{\beta} _ {\text {cgmm }}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\text {cgmm }}\right)$ as $n \rightarrow \infty$, where

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 13.9."

**Note (addendum).** Mathematical completion (omitted proof of constrained efficient variance and efficiency gain): Assume `Assumption 12.2` (including ${\Omega \gt 0}$), `Assumption 8.3` ($𝑹^{\prime}\beta = 𝒄$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $1 \le q \le k$), and $\widehat{\Omega} \xrightarrow{p} \Omega$ (as holds for two-step or iterated GMM by `Theorem 13.7`). Then $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1} \xrightarrow{p} 𝑽 _ {\beta} = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} \gt 0$, $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$, and $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ by `Theorem 13.7`. Specializing `Theorem 13.9` to $𝑾 = \Omega^{-1}$ replaces $(𝑸^{\prime}𝑾𝑸)^{-1}$ by $𝑽 _ {\beta}$ throughout (13.18), so the second, third, and fourth terms become $-𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} - 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} + 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}(𝑹^{\prime}𝑽 _ {\beta}𝑹)(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} = -𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$, yielding $𝑽 _ {\mathrm{cgmm}} = 𝑽 _ {\beta} - 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ in (13.20) (Newey and McFadden (1994, Section 9.1)). Moreover, $𝑽 _ {\beta} - 𝑽 _ {\mathrm{cgmm}} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} \ge 0$ is positive semidefinite of rank $q$, proving that imposing valid linear restrictions weakly reduces the efficient GMM asymptotic variance in the Loewner order.

**Note.** The book defers the proof to Exercise 13.9, while (13.19) and Theorem 13.9 rely on Exercise 13.6, Exercise 13.7, and Exercise 13.8; Exercise 13.6, Exercise 13.7, Exercise 13.8, and Exercise 13.9 are marked UNVERIFIED (exercises posed without solutions). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 440-444; manuscript p. 425.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2590-L2666)

---

### Definition (13.15 constrained GMM covariance estimator and iterated estimator)

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Definition (13.11 iterated GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Statement.**
The asymptotic covariance matrix (13.20) can be estimated by

$$
    \begin{aligned}
    \widehat{𝑽} _ {\mathrm{cgmm}} & =\widetilde{𝑽} _ {\beta}-\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} .  \qquad (13.21)\cr
    \widetilde{𝑽} _ {\beta} & =\left(\widehat{𝑸}^{\prime} \widetilde{\Omega}^{-1} \widehat{𝑸}\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widetilde{\Omega} & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \widetilde{e} _ {i}^{2}  \qquad (13.22)\cr
    \widetilde{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{cgmm}} .
    \end{aligned}
$$

The covariance matrix (13.18) can be estimated similarly, though using (13.10) to estimate $𝑽 _ {\beta}$. The covariance matrix estimator $\widetilde{\Omega}$ can also be replaced with a centered version.

A constrained iterated GMM estimator can be implemented by setting $𝑾=\widetilde{\Omega}^{-1}$ where $\widetilde{\Omega}$ is defined in (13.22) and then iterating until convergence. This is a natural estimator as it is the appropriate implementation of iterated GMM.

**Referenced equations:**

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{\Omega} \widehat{𝑾} \widehat{𝑸}\right)\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1} \qquad (13.10)
$$

**Note (addendum).** Mathematical completion: Whenever $\widetilde{𝑽} _ {\beta} \gt 0$ ($\widetilde{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸}) = k$) and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, writing $\widehat{𝑽} _ {\mathrm{cgmm}} = \widetilde{𝑽} _ {\beta}^{1/2}(𝑰 _ {k} - 𝑷 _ {\widetilde{𝑽} _ {\beta}^{1/2}𝑹})\widetilde{𝑽} _ {\beta}^{1/2}$ shows $\widehat{𝑽} _ {\mathrm{cgmm}} \ge 0$ is symmetric positive semidefinite of rank $k - q$ with $𝑹^{\prime}\widehat{𝑽} _ {\mathrm{cgmm}}𝑹 = 0$. Under `Assumption 12.2` and `Assumption 8.3` ($𝑹^{\prime}\beta = 𝒄$), $\widehat{\beta} _ {\mathrm{cgmm}} \xrightarrow{p} \beta$ (`Theorem 13.10`), so the residual bound of `Theorem 13.7` gives $\widetilde{\Omega} \xrightarrow{p} \Omega \gt 0$, $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $\widehat{𝑽} _ {\mathrm{cgmm}} \xrightarrow{p} 𝑽 _ {\mathrm{cgmm}}$ (and constrained iterated GMM shares the same `Theorem 13.10` limit). Under *fixed* constraint misspecification $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, however, $\widehat{\beta} _ {\mathrm{cgmm}}$ converges to a pseudo-true vector $\beta^{\ast} \ne \beta$, so $\widetilde{\Omega}$ in (13.22) converges to $𝔼[ZZ^{\prime}(e + X^{\prime}(\beta - \beta^{\ast}))^{2}] \ne \Omega$ (cf. `Result (8.13 asymptotic normality under fixed misspecification)`).

**Note.** Under a true linear constraint, both $\widehat{\Omega}$ and $\widetilde{\Omega}$ converge in probability to $\Omega$, so the constrained iterated GMM estimator shares the asymptotic distribution in Theorem 13.10. Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 448-466; manuscript p. 425.

---

### Definition (13.16 nonlinearly constrained GMM estimator)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
Nonlinear constraints on the parameters can be written as $r(\beta)=0$ for some function $r: ℝ^{k} \rightarrow ℝ^{q}$. The constraint is nonlinear if $r(\beta)$ cannot be written as a linear function of $\beta$. Least squares estimation subject to nonlinear constraints was explored in Section 8.14. In this section we introduce GMM estimation subject to nonlinear constraints.

The constrained GMM estimator minimizes the GMM criterion subject to the constraint. It is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) . \qquad (13.23)
$$

This is the parameter vector which makes the estimating equations as close to zero as possible with respect to the weighted quadratic distance while imposing the restriction on the parameters.

**Note (addendum).** Mathematical completion: When $r : ℝ^{k} \to ℝ^{q}$ is continuous with nonempty feasible set $B _ {r} := \lbrace b \in ℝ^{k} : r(b) = 0\rbrace \ne \emptyset$, $𝑾 \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, the linear IV criterion $J(b)$ is continuous and coercive ($J(b) \to +\infty$ as $\Vert b\Vert \to \infty$), so intersecting the closed set $B _ {r}$ with a sublevel set $\lbrace b \in ℝ^{k} : J(b) \le J(b _ {0})\rbrace$ ($b _ {0} \in B _ {r}$) yields a nonempty compact set; Weierstrass's theorem and the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)) then guarantee Borel-measurable global minimizers without assuming $B _ {r}$ is compact. Because $B _ {r}$ is generally nonconvex (e.g., $\beta _ {1}\beta _ {2} - 1 = 0$), finite-sample global minimizers need not be unique, and Lagrange multiplier first-order conditions $\nabla _ {\beta}J(\widehat{\beta} _ {\mathrm{cgmm}}) + 2\widehat{𝑹}\widehat{\lambda} = 0$ require the linear independence constraint qualification $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\widehat{\beta} _ {\mathrm{cgmm}})^{\prime}) = q$ (Magnus and Neudecker (2019, Theorem 7.10)).

**Note.** Section 13.16 Nonlinear Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 472-480; manuscript p. 425.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem 13.11

**Depends on:** Definition (13.16 nonlinearly constrained GMM estimator), Theorem 13.3, Theorem 13.9, Theorem 13.10, Assumption 12.2, Assumption 8.3, Theorem 8.10

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with true continuously differentiable nonlinear constraint r(beta) = 0 and full-rank Jacobian under Assumption 8.3, for general positive definite W or W = Omega_hat^{-1}, inherited: Assumption 12.2, Assumption 8.3

**Delivers.** Asymptotic normality of the nonlinearly constrained GMM estimator (13.23) with covariance matrix (13.18) in general and (13.20) under the efficient weight matrix.

**Statement.**
**Theorem 13.11** Under Assumptions 12.2 and 8.3, for the constrained GMM estimator (13.23), $\sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\mathrm{cgmm}}\right)$ as $n \rightarrow \infty$, where $𝑽 _ {\mathrm{cgmm}}$ equals (13.18). If $𝑾=\widehat{\Omega}^{-1}$, then $𝑽 _ {\text {cgmm }}$ equals (13.20).

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) . \qquad (13.23)
$$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) . \qquad (13.17)
$$

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

**Proof.**
For the asymptotic distribution assume that the restriction $r(\beta)=0$ is true. Using the same methods as in the proof of Theorem 8.10 we can show that (13.17) approximately holds in the sense that

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right)+o _ {p}(1)
$$

where $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$. Thus the asymptotic distribution of the constrained estimator takes the same form as in the linear case.

**Note (addendum).** Mathematical completion (self-contained proof of consistency and asymptotic normality under nonlinear constraints): Assume `Assumption 12.2`, symmetric weight matrix $\widetilde{𝑾}$ satisfying $c _ {n}\widetilde{𝑾} \xrightarrow{p} 𝑾 \gt 0$ (rescale $c _ {n} = 1$ without loss of generality), and `Assumption 8.3` ($r(\beta) = 0$, $r$ continuous on $ℝ^{k}$ so $B _ {r} := \lbrace b \in ℝ^{k} : r(b) = 0\rbrace$ is closed, $r \in C^{1}(B(\beta, \delta _ {0}))$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $1 \le q \le k$ for $𝑹 = \frac{\partial}{\partial\beta}r(\beta)^{\prime}$). (1) *Consistency and* $\sqrt{n}$*-tightness without compactness*: Let $\widehat{\beta} _ {\ast} := (𝑿^{\prime}𝒁\widetilde{𝑾}𝒁^{\prime}𝑿)^{-1}(𝑿^{\prime}𝒁\widetilde{𝑾}𝒁^{\prime}𝒀)$ be the unconstrained GMM estimator using the same weight $\widetilde{𝑾}$ (so $\widehat{\beta} _ {\ast} - \beta = (𝑸^{\prime}𝑾𝑸)^{-1}𝑸^{\prime}𝑾(n^{-1}𝒁^{\prime}𝒆) + o _ {p}(n^{-1/2}) = O _ {p}(n^{-1/2})$ by `Theorem 13.3`) and set $\widetilde{𝑴} _ {n} := \widehat{𝑸}^{\prime}\widetilde{𝑾}\widehat{𝑸} \xrightarrow{p} 𝑴 := 𝑸^{\prime}𝑾𝑸 \gt 0$. By the orthogonal decomposition of `Theorem 13.1`, $n^{-1}(J(b) - J(\widehat{\beta} _ {\ast})) = (b - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(b - \widehat{\beta} _ {\ast})$, so $\widehat{\beta} _ {\mathrm{cgmm}}$ minimizes $(b - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(b - \widehat{\beta} _ {\ast})$ over $b \in B _ {r}$. With $\lambda _ {0} := \lambda _ {\min}(𝑴) \gt 0$ and $\Lambda _ {0} := \lambda _ {\max}(𝑴) \lt \infty$, on the w.p.a. 1 event $\lbrace\frac{1}{2}\lambda _ {0}𝑰 _ {k} \le \widetilde{𝑴} _ {n} \le 2\Lambda _ {0}𝑰 _ {k}\rbrace$, feasibility of the true $\beta \in B _ {r}$ gives $\frac{1}{2}\lambda _ {0}\Vert\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast}\Vert^{2} \le (\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast}) \le (\beta - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(\beta - \widehat{\beta} _ {\ast}) \le 2\Lambda _ {0}\Vert\widehat{\beta} _ {\ast} - \beta\Vert^{2}$, whence $\Vert\widehat{\beta} _ {\mathrm{cgmm}} - \beta\Vert \le (1 + 2\sqrt{\Lambda _ {0}/\lambda _ {0}})\Vert\widehat{\beta} _ {\ast} - \beta\Vert = O _ {p}(n^{-1/2}) = o _ {p}(1)$! (2) *KKT and coordinatewise MVT expansion*: Choose $\delta _ {1} \in (0, \delta _ {0}]$ so $\mathop{\mathrm{rank}}\nolimits(𝑹(b)) = q$ on $B(\beta, \delta _ {1})$. On $\lbrace\widehat{\beta} _ {\mathrm{cgmm}} \in B(\beta, \delta _ {1}),\thinspace \widetilde{𝑴} _ {n} \gt 0\rbrace$ (probability ${\to 1}$), Lagrange's theorem (Magnus and Neudecker (2019, Theorem 7.10)) yields $\widetilde{𝑴} _ {n}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast}) + \widehat{𝑹}\widetilde{\lambda} = 0$ ($\widehat{𝑹} := 𝑹(\widehat{\beta} _ {\mathrm{cgmm}}) \xrightarrow{p} 𝑹$), while coordinatewise MVT on $0 = r _ {j}(\widehat{\beta} _ {\mathrm{cgmm}}) - r _ {j}(\beta)$ ($j = 1, \dots, q$) gives $𝑹 _ {n}^{\ast\prime}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = 0$ with segment-evaluated $𝑹 _ {n}^{\ast} \xrightarrow{p} 𝑹$. Since $𝑹 _ {n}^{\ast\prime}\widetilde{𝑴} _ {n}^{-1}\widehat{𝑹} \xrightarrow{p} 𝑹^{\prime}𝑴^{-1}𝑹 \gt 0$ is nonsingular w.p.a. 1, solving for $\widetilde{\lambda}$ yields $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = (𝑰 _ {k} - \widetilde{𝑴} _ {n}^{-1}\widehat{𝑹}(𝑹 _ {n}^{\ast\prime}\widetilde{𝑴} _ {n}^{-1}\widehat{𝑹})^{-1}𝑹 _ {n}^{\ast\prime})\sqrt{n}(\widehat{\beta} _ {\ast} - \beta) = (𝑰 _ {k} - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime})\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) + o _ {p}(1)$, reducing the limit to `Theorem 13.9` for general $𝑾$ and `Theorem 13.10` for $𝑾 = \widehat{\Omega}^{-1}$ (compare Newey and McFadden (1994, Result (the asymptotic distribution of the constrained GMM estimator)) for the efficient case; their Theorem 9.1 gives only consistency, under a compact parameter set).

**Note.** Section 13.16 states the first-order asymptotic linear expansion analogous to (13.17) by invoking the proof method of Theorem 8.10 immediately before the theorem. In the nonlinear case the covariance matrix is estimated using (13.21) with $𝑹$ replaced by $\widehat{𝑹} = \frac{\partial}{\partial \beta} r(\widehat{\beta} _ {\mathrm{cgmm}})^{\prime}$, and iterated restricted GMM uses $𝑾 = \widetilde{\Omega}^{-1}$ from (13.22). Because the argument reduces the limiting law to Theorems 13.9 and 13.10, it relies on Exercise 13.6, Exercise 13.7, Exercise 13.8, and Exercise 13.9, which are marked UNVERIFIED (exercises posed without solutions). Section 13.16 Nonlinear Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 492-492; proof lines 484-490; manuscript p. 426.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3677-L3783). Also: [`theorem_13_11`](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3620-L3675)

---

### Result (13.17 equivalence of efficient constrained GMM and EMD in linear regression)

**Depends on:** Definition (13.5 overidentified linear IV moment model), Theorem 13.2, Result (13.15 efficient linearly constrained GMM estimator)

**Regime.** Deterministic sample specialization of linearly constrained efficient GMM to the linear projection model with Z = X and full-rank linear constraints R' beta = c. No moment condition.

**Delivers.** Algebraic equality of the efficient linearly constrained GMM estimator and the efficient minimum distance estimator in linear regression.

**Statement.**
In Chapter 8 we discussed estimation of the projection model subject to linear constraints $𝑹^{\prime} \beta=𝒄$, which includes exclusion restrictions. Since the projection model is a special case of GMM the constrained projection model is also constrained GMM. From the results of Section 13.15 we find that the efficient constrained GMM estimator is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{ols}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right)=\widehat{\beta} _ {\mathrm{emd}},
$$

the efficient minimum distance estimator. Thus for linear constraints on the linear projection model efficient GMM equals efficient minimum distance. Thus one convenient method to implement efficient minimum distance is GMM.

**Referenced equations:**

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.**
Take the conventional projection model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$. This is a special case of GMM as it is model (13.5) with $Z=X$. The just-identified GMM estimator equals least squares $\widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {\mathrm{ols}}$.

**Note (addendum).** Mathematical completion: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($n \gt k$, so $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿 \gt 0$ and unconstrained GMM with $𝒁 = 𝑿$ equals $\widehat{\beta} _ {\mathrm{ols}} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ by `Theorem 13.2`), $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{e} _ {i}^{2} \gt 0$ ($\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{ols}}$; note that OLS normal equations $n^{-1}𝑿^{\prime}\widehat{𝒆} = 0$ make centered $\widehat{\Omega}^{\ast}$ and uncentered $\widehat{\Omega}$ algebraically identical here!), and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$). Then (13.11) simplifies to $\widehat{𝑽} _ {\beta} = (\widehat{𝑸} _ {XX}\widehat{\Omega}^{-1}\widehat{𝑸} _ {XX})^{-1} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1} = \widehat{𝑽} _ {\beta}^{\mathrm{HC}0}$ in (7.19), so substituting into (13.19) (`Result (13.15 efficient linearly constrained GMM estimator)`) yields $\widehat{\beta} _ {\mathrm{cgmm}} = \widehat{\beta} _ {\mathrm{emd}}$ in (8.25) identically (imposing $q \ge 1$ linear constraints reduces free parameters to $k - q \lt k = \ell$, turning the just-identified OLS system into an overidentified system with $q$ overidentifying restrictions).

**Note.** Section 13.17 specializes the linear IV moment condition (13.5) to $Z = X$ so that unconstrained GMM equals OLS immediately before applying (13.19). Applying (13.19) relies on Exercise 13.7 and Exercise 13.6, both marked UNVERIFIED (exercises posed without solutions). Section 13.17 Constrained Regression. Source passage: Ch_13/Ch_13.md, lines 502-508; proof lines 500-500; manuscript p. 426.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3787-L3831)

---

### Definition (13.18 multivariate regression GMM formulation)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
The general multivariate regression (projection) model is

$$
    \begin{aligned}
    Y _ {j} & =X _ {j}^{\prime} \beta _ {j}+e _ {j} \cr
    𝔼\left[X _ {j} e _ {j}\right] & =0
    \end{aligned}
$$

for $j=1, \ldots, m$. Using the notation from Section 11.2 the equations can be written jointly as $Y=\bar{X} \beta+e$ and for the full sample as $𝒀=\overline{𝑿} \beta+𝒆$. The $\bar{k}$ moment conditions are

$$
    𝔼\left[\bar{X}^{\prime}(Y-\bar{X} \beta)\right]=0 . \qquad (13.24)
$$

Given a $\bar{k} \times \bar{k}$ weight matrix $𝑾$ the GMM criterion is

$$
    J(\beta)=n(𝒀-\overline{𝑿} \beta)^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime}(𝒀-\overline{𝑿} \beta) .
$$

**Note (printed slip).** Writing the multivariate GMM criterion in terms of the full-sample stacked matrices multiplies $(𝒀 - \overline{𝑿}\beta)^{\prime}\overline{𝑿}𝑾\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta)$ by $n$ rather than $n^{-1}$.

**Note (addendum).** Mathematical completion: For $m \ge 1$ equations where $X _ {ij} \in ℝ^{k _ {j}}$ ($j = 1, \dots, m$) and $\bar{k} = \sum _ {j=1}^{m}k _ {j}$, observation $i$ has $Y _ {i} = (Y _ {i1}, \dots, Y _ {im})^{\prime} \in ℝ^{m}$, block-diagonal regressor matrix $\bar{X} _ {i} = \mathop{\mathrm{diag}}\nolimits(X _ {i1}^{\prime}, \dots, X _ {im}^{\prime}) \in ℝ^{m \times \bar{k}}$, and stacked parameter $\beta = (\beta _ {1}^{\prime}, \dots, \beta _ {m}^{\prime})^{\prime} \in ℝ^{\bar{k}}$; stacking $i = 1, \dots, n$ forms $𝒀 \in ℝ^{nm}$ and $\overline{𝑿} = [\bar{X} _ {1}^{\prime}, \dots, \bar{X} _ {n}^{\prime}]^{\prime} \in ℝ^{nm \times \bar{k}}$. With $\bar{g} _ {n}(\beta) = n^{-1}\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta) \in ℝ^{\bar{k}}$ and symmetric $𝑾 \gt 0$, $J(\beta) = n\bar{g} _ {n}(\beta)^{\prime}𝑾\bar{g} _ {n}(\beta) = n^{-1}(𝒀 - \overline{𝑿}\beta)^{\prime}\overline{𝑿}𝑾\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta)$ (matching the printed-slip note).

**Note.** Section 13.18 Multivariate Regression. Source passage: Ch_13/Ch_13.md, lines 514-533; manuscript p. 426.

---

[Previous part](part_02.md) · [Next part](part_04.md)
