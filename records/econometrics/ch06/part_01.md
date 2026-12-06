[Econometrics: records](../README.md) / [`ch06`](../ch06.md) / part 1 of 2

### Definition (6.1 large sample asymptotics)

**Depends on:** none

**Statement.**
The most widely-used tool in sampling theory is large sample asymptotics. By “asymptotics” we mean approximating a finite-sample sampling distribution by taking its limit as the sample size diverges to infinity.

**Note.** Section 6.1 Introduction. Source passage: Ch_06/Ch_06.md, lines 7-7; manuscript p. 156.

---

### Definition 6.1

**Depends on:** none

**Statement.**
**Definition 6.1** A sequence of random vectors $Z _ {n} \in ℝ^{k}$ **converges in probability** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[p]{ } Z$ or alternatively $\mathop{\mathrm{plim}}\nolimits _ {n \rightarrow \infty} Z _ {n}=Z$, if for all ${\delta\gt0}$,

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\Vert Z _ {n}-Z\right\Vert \leq \delta\right]=1 . \qquad (6.1)
$$

We call $Z$ the **probability limit** (or **plim**) of $Z _ {n}$.

**Note (addendum).** Mathematical completion: When the limit $Z \in ℝ^{k}$ ($k \ge 1$) is non-degenerate, well-posedness of the event $\lbrace\Vert Z _ {n} - Z\Vert \le \delta\rbrace$ requires $Z _ {n}$ and $Z$ to be Borel-measurable random vectors defined on a common probability space $(\Omega, ℱ, ℙ)$ for each $n$ (`MeasureTheory.TendstoInMeasure` in `Mathlib`), whereas when $Z = c \in ℝ^{k}$ is deterministic (`hansen_2022_probabilitystatistics :: Definition 7.2`), $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ may live on sample-size-indexed probability spaces. Here $\Vert x\Vert = (\sum _ {j=1}^{k} x _ {j}^{2})^{1/2}$ is the Euclidean norm on $ℝ^{k}$ (for fixed $k$, all norms on $ℝ^{k}$ are equivalent and induce the same convergence in probability), and quantifying over all ${\delta \gt 0}$ makes (6.1) equivalent to $\lim _ {n \to \infty} ℙ[\Vert Z _ {n} - Z\Vert \gt \delta] = 0$ (or $\ge \delta$). The probability limit is unique $ℙ$-almost surely: if $Z _ {n} \xrightarrow{p} Z _ {1}$ and $Z _ {n} \xrightarrow{p} Z _ {2}$ on $(\Omega, ℱ, ℙ)$, then $\Vert Z _ {1} - Z _ {2}\Vert \le \Vert Z _ {1} - Z _ {n}\Vert + \Vert Z _ {n} - Z _ {2}\Vert$ gives $ℙ[\Vert Z _ {1} - Z _ {2}\Vert \gt \delta] \le ℙ[\Vert Z _ {n} - Z _ {1}\Vert \gt \delta/2] + ℙ[\Vert Z _ {n} - Z _ {2}\Vert \gt \delta/2] \to 0$ for every ${\delta \gt 0}$, whence $ℙ[Z _ {1} = Z _ {2}] = 1$ (and $c _ {1} = c _ {2}$ for deterministic limits).

**Note.** Section 6.2 Modes of Convergence. Source passage: Ch_06/Ch_06.md, lines 12-18; manuscript p. 156.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (6.2 componentwise convergence in probability)

**Depends on:** Definition 6.1

**Regime.** Random vectors of fixed dimension in Definition 6.1. No moment condition.

**Delivers.** Equivalence of vector convergence in probability and convergence in probability of every coordinate.

**Statement.**
The above definition treats random variables and random vectors simultaneously using the vector norm. It is useful to know that for a random vector, (6.1) holds if and only if each element in the vector converges in probability to its limit.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\Vert Z _ {n}-Z\right\Vert \leq \delta\right]=1 . \qquad (6.1)
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of componentwise equivalence): Fix a finite dimension $k \ge 1$ and let $Z _ {n} = (Z _ {n,1}, \dots, Z _ {n,k})^{\prime}$ and $Z = (Z _ {1}, \dots, Z _ {k})^{\prime}$ be Borel-measurable $ℝ^{k}$-valued random vectors on a common probability space $(\Omega, ℱ, ℙ)$ (or on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ when $Z \in ℝ^{k}$ is deterministic), equipped with $\Vert x\Vert = (\sum _ {j=1}^{k} x _ {j}^{2})^{1/2}$ (cf. `hansen_2022_probabilitystatistics :: Definition (7.9 vector convergence in probability)`). ($\implies$) Suppose (6.1) holds, and fix $j \in \lbrace1, \dots, k\rbrace$ and ${\delta \gt 0}$. Since $\vert Z _ {n,j} - Z _ {j}\vert \le \Vert Z _ {n} - Z\Vert$ pointwise, $\lbrace\Vert Z _ {n} - Z\Vert \le \delta\rbrace \subseteq \lbrace\vert Z _ {n,j} - Z _ {j}\vert \le \delta\rbrace$, so $1 \ge ℙ[\vert Z _ {n,j} - Z _ {j}\vert \le \delta] \ge ℙ[\Vert Z _ {n} - Z\Vert \le \delta] \to 1$, giving $Z _ {n,j} \xrightarrow{p} Z _ {j}$. ($\Longleftarrow$) Conversely, suppose $Z _ {n,j} \xrightarrow{p} Z _ {j}$ for every $j = 1, \dots, k$, and fix ${\delta \gt 0}$. If $\vert Z _ {n,j} - Z _ {j}\vert \le \delta / \sqrt{k}$ for all $j = 1, \dots, k$, then $\Vert Z _ {n} - Z\Vert = (\sum _ {j=1}^{k} \vert Z _ {n,j} - Z _ {j}\vert^{2})^{1/2} \le \delta$; taking complements and applying finite subadditivity yields $0 \le 1 - ℙ[\Vert Z _ {n} - Z\Vert \le \delta] = ℙ[\Vert Z _ {n} - Z\Vert \gt \delta] \le \sum _ {j=1}^{k} ℙ[\vert Z _ {n,j} - Z _ {j}\vert \gt \delta / \sqrt{k}] = \sum _ {j=1}^{k}(1 - ℙ[\vert Z _ {n,j} - Z _ {j}\vert \le \delta / \sqrt{k}]) \to 0$, establishing (6.1). Fixed dimension $k$ is essential: for growing dimension $k _ {n} = n$, deterministic $Z _ {n} = n^{-1/2}(1, \dots, 1)^{\prime} \in ℝ^{n}$ satisfies $\vert Z _ {n,j}\vert = n^{-1/2} \to 0$ in every coordinate while $\Vert Z _ {n}\Vert = 1 \not\to 0$.

**Note.** Section 6.2 Modes of Convergence. Source passage: Ch_06/Ch_06.md, lines 20-20; manuscript p. 156.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L48-L62)

---

### Definition 6.2

**Depends on:** none

**Statement.**
**Definition 6.2** Let $Z _ {n}$ be a sequence of random vectors with distributions $F _ {n}(u)=ℙ\left[Z _ {n} \leq u\right]$. We say that $Z _ {n}$ **converges in distribution** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[d]{ } Z$, if for all $u$ at which $F(u)=ℙ[Z \leq u]$ is continuous, $F _ {n}(u) \rightarrow$ $F(u)$ as $n \rightarrow \infty$. We refer to $Z$ and its distribution $F(u)$ as the **asymptotic distribution**, **large sample distribution**, or **limit distribution** of $Z _ {n}$.

**Note (addendum).** Mathematical completion: Unlike `Definition 6.1`, $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ ($n \ge 1$) and $Z : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) need not share a common probability space: $Z _ {n} \le u$ denotes the coordinatewise inequality $Z _ {n,j} \le u _ {j}$ for all $j = 1, \dots, k$, and $Z _ {n} \xrightarrow{d} Z$ depends solely on the pushforward Borel probability laws $\mu _ {n} = ℙ _ {n} \circ Z _ {n}^{-1}$ and $\mu = ℙ \circ Z^{-1}$ on $(ℝ^{k}, ℬ(ℝ^{k}))$ (so $Z$ is determined only up to equality in distribution; cf. `hansen_2022_probabilitystatistics :: Definition 8.1`). Restricting pointwise CDF convergence $F _ {n}(u) \to F(u)$ to the continuity set $C(F) := \lbrace u \in ℝ^{k} : F \text{ is continuous at } u\rbrace$ is indispensable: for deterministic $Z _ {n} = 1/n \to 0 = Z$, $Z _ {n} \xrightarrow{d} 0$ yet $F _ {n}(0) = 0 \not\to 1 = F(0)$ at the jump point $u = 0 \notin C(F)$. By the Portmanteau Theorem (van der Vaart (1998, Lemma 2.2); Billingsley (1999, Theorem 2.1)), $Z _ {n} \xrightarrow{d} Z$ is equivalent to weak convergence of probability measures in `Mathlib` ($𝔼[f(Z _ {n})] \to 𝔼[f(Z)]$ for every bounded continuous $f : ℝ^{k} \to ℝ$), to $\limsup _ {n \to \infty} ℙ[Z _ {n} \in K] \le ℙ[Z \in K]$ for every closed $K \subseteq ℝ^{k}$, and to $\liminf _ {n \to \infty} ℙ[Z _ {n} \in U] \ge ℙ[Z \in U]$ for every open $U \subseteq ℝ^{k}$; when $Z = c \in ℝ^{k}$ is deterministic, $Z _ {n} \xrightarrow{d} c$ holds if and only if $Z _ {n} \xrightarrow{p} c$ (`hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`).

**Note.** Section 6.2 Modes of Convergence. Source passage: Ch_06/Ch_06.md, lines 22-22; manuscript p. 156.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 6.1

**Depends on:** Definition 6.1

**Regime.** i.i.d. random vectors with finite expected norm.

**Delivers.** Convergence in probability of the sample mean to the population expectation.

**Statement.**
**Theorem 6.1 Weak Law of Large Numbers (WLLN)**  
If $Y _ {i} \in ℝ^{k}$ are i.i.d. and $𝔼\Vert Y\Vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    \bar{Y}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i} \underset{p}{\longrightarrow} 𝔼[Y] .
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of vector WLLN): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. (pairwise independence with identical distribution $Y _ {i} \stackrel{d}{=} Y$ suffices) Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$) with $𝔼\Vert Y\Vert \lt \infty$; since $\vert y _ {j}\vert \le \Vert y\Vert \le \sum _ {\ell=1}^{k} \vert y _ {\ell}\vert$, $𝔼\Vert Y\Vert \lt \infty$ holds iff $𝔼\vert Y _ {j}\vert \lt \infty$ for every $j = 1, \dots, k$, so $\mu := 𝔼[Y] \in ℝ^{k}$ is finite (the first-moment condition cannot be dropped: for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, $\bar{Y} \stackrel{d}{=} Y _ {1}$ for all $n$ and fails to converge in probability). To prove $\bar{Y} \xrightarrow{p} \mu$ directly in $ℝ^{k}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 7.4` and `hansen_2022_probabilitystatistics :: Theorem 7.6`), set $\widetilde{Y} _ {i} := Y _ {i} - \mu$, so $(\widetilde{Y} _ {i}) _ {i \ge 1}$ are i.i.d. with $𝔼[\widetilde{Y} _ {1}] = 0$, $𝔼\Vert\widetilde{Y} _ {1}\Vert \le 2𝔼\Vert Y\Vert \lt \infty$, and $n^{-1}\sum _ {i=1}^{n} \widetilde{Y} _ {i} = \bar{Y} - \mu$. Fix ${\delta \gt 0}$ and ${\eta \gt 0}$, and put $\epsilon := \delta\eta/3 \gt 0$. Because $\Vert\widetilde{Y} _ {1}\Vert\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace \to 0$ pointwise as $C \to \infty$ and is dominated by $\Vert\widetilde{Y} _ {1}\Vert \in L^{1}$, the Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`) provides $C \in (0, \infty)$ such that $𝔼[\Vert\widetilde{Y} _ {1}\Vert\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace] \le \epsilon$. Decompose $\widetilde{Y} _ {i} = W _ {i} + R _ {i}$ with $W _ {i} := \widetilde{Y} _ {i}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {i}\Vert \le C\rbrace - 𝔼[\widetilde{Y} _ {1}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \le C\rbrace]$ and $R _ {i} := \widetilde{Y} _ {i}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {i}\Vert \gt C\rbrace - 𝔼[\widetilde{Y} _ {1}\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace]$ (using $𝔼[\widetilde{Y} _ {1}] = 0$). By the triangle inequality, $𝔼\Vert R _ {i}\Vert \le 2𝔼[\Vert\widetilde{Y} _ {1}\Vert\mathbb{1}\lbrace\Vert\widetilde{Y} _ {1}\Vert \gt C\rbrace] \le 2\epsilon$, whence $𝔼\Vert\bar{R} _ {n}\Vert \le n^{-1}\sum _ {i=1}^{n} 𝔼\Vert R _ {i}\Vert \le 2\epsilon$. Meanwhile, $(W _ {i}) _ {i=1}^{n}$ are pairwise independent with $𝔼[W _ {i}] = 0$ and $\Vert W _ {i}\Vert \le 2C$, so $𝔼[W _ {i}^{\prime}W _ {j}] = 0$ for $i \ne j$ and $(𝔼\Vert\bar{W} _ {n}\Vert)^{2} \le 𝔼\Vert\bar{W} _ {n}\Vert^{2} = n^{-2}\sum _ {i=1}^{n} 𝔼\Vert W _ {i}\Vert^{2} \le 4C^{2}/n \le \epsilon^{2}$ for all $n \ge 4C^{2}/\epsilon^{2}$. For all $n \ge 36C^{2}/(\delta^{2}\eta^{2})$, Markov's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.3`) gives $ℙ[\Vert\bar{Y} - \mu\Vert \gt \delta] \le \delta^{-1}(𝔼\Vert\bar{W} _ {n}\Vert + 𝔼\Vert\bar{R} _ {n}\Vert) \le 3\epsilon/\delta = \eta$, establishing $\bar{Y} \xrightarrow{p} 𝔼[Y]$.

**Note.** Section 6.3 Weak Law of Large Numbers. Source passage: Ch_06/Ch_06.md, lines 26-31; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L64-L75). Also: [`theorem_6_1_pairwise`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L77-L96)

---

### Theorem 6.2

**Depends on:** Definition 6.1, Theorem 6.1

**Regime.** i.i.d. random vectors with finite expected norm after transformation by h.

**Delivers.** Convergence in probability of the sample mean of h(Y) to its expectation.

**Statement.**
**Theorem 6.2** If $Y _ {i} \in ℝ^{k}$ are i.i.d., $h(y): ℝ^{k} \rightarrow ℝ^{q}$, and $𝔼\Vert h(Y)\Vert\lt\infty$, then $\widehat{\mu}=$ $\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}\right) \xrightarrow[p]{ } \mu=𝔼[h(Y)]$ as $n \rightarrow \infty$.

**Proof.**
The WLLN shows that the sample mean $\bar{Y}$ converges in probability to the true population expectation $\mu$. The result applies to any transformation of a random vector with a finite mean.

**Note (addendum).** Mathematical completion: Implicitly requires $h : ℝ^{k} \to ℝ^{q}$ ($k, q \ge 1$) to be $(ℬ(ℝ^{k}), ℬ(ℝ^{q}))$-measurable (Borel measurable): without measurability of $h$, $h(Y _ {i})$ need not be a random vector even when $\Vert h(y)\Vert$ is bounded (for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}[0, 1]$ and a Vitali non-Lebesgue-measurable set $V \subset [0, 1]$, $h(y) = \mathbb{1} _ {V}(y)$ satisfies $\vert h(y)\vert \le 1$, yet $h(Y _ {1})$ is not measurable and $𝔼[h(Y)]$ is undefined). Under Borel measurability of $h$, preimages satisfy $\lbrace h(Y _ {i}) \in B _ {i}\rbrace = \lbrace Y _ {i} \in h^{-1}(B _ {i})\rbrace$ for $B _ {i} \in ℬ(ℝ^{q})$, so $Z _ {i} := h(Y _ {i})$ ($i \ge 1$) are i.i.d. $ℝ^{q}$-valued random vectors with generic copy $Z = h(Y)$ satisfying $𝔼\Vert Z\Vert = 𝔼\Vert h(Y)\Vert \lt \infty$, and `Theorem 6.1` applied to $(Z _ {i}) _ {i \ge 1}$ yields $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} Z _ {i} \xrightarrow{p} 𝔼[Z] = 𝔼[h(Y)] = \mu$.

**Note.** The paragraph between the two boxed statements applies the weak law (Theorem 6.1) to a transformed random vector. In that paragraph Ȳ is the sample mean of Theorem 6.1 and μ is its limit E[Y]; in the statement μ is E[h(Y)]. Section 6.3 Weak Law of Large Numbers. Source passage: Ch_06/Ch_06.md, lines 35-35; proof lines 33-33; manuscript p. 157.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L98-L110)

---

### Definition 6.3

**Depends on:** Definition 6.1

**Statement.**
**Definition 6.3** An estimator $\widehat{\theta}$ of $\theta$ is **consistent** if $\widehat{\theta} \xrightarrow[p]{ } \theta$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Formally, consistency is a property of a sample-size-indexed sequence of Borel-measurable estimators $\widehat{\theta} _ {n} = T _ {n}(Y _ {1}, \dots, Y _ {n}) \in ℝ^{q}$ ($n \ge 1$, $q \ge 1$) relative to a statistical model $𝒫$ and parameter map $\theta : 𝒫 \to ℝ^{q}$: $(\widehat{\theta} _ {n}) _ {n \ge 1}$ is consistent for $\theta$ on $𝒫$ if $\lim _ {n \to \infty} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$ and every fixed $P \in 𝒫$ (cf. `hansen_2022_probabilitystatistics :: Definition 7.3`; pointwise consistency for each $P \in 𝒫$ is strictly weaker than uniform consistency $\sup _ {P \in 𝒫} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] \to 0$, which fails even for $\bar{Y}$ over the class of finite-mean distributions by `hansen_2022_probabilitystatistics :: Theorem 7.9`).

**Note.** Section 6.3 Weak Law of Large Numbers. Source passage: Ch_06/Ch_06.md, lines 39-39; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 6.3

**Depends on:** Definition 6.2

**Regime.** i.i.d. random vectors with finite second moment.

**Delivers.** Multivariate normal limit for the centered sample mean scaled by the square root of the sample size.

**Statement.**
**Theorem 6.3 Multivariate Lindeberg**-**Lévy Central Limit Theorem (CLT)**. If $Y _ {i} \in ℝ^{k}$ are i.i.d. and $𝔼\Vert Y\Vert^{2}\lt\infty$, then as $n \rightarrow \infty$

$$
    \sqrt{n}(\bar{Y}-\mu) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑽)
$$

where $\mu=𝔼[Y]$ and $𝑽=𝔼\left[(Y-\mu)(Y-\mu)^{\prime}\right]$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of Multivariate Lindeberg–Lévy CLT): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$) with $𝔼\Vert Y\Vert^{2} \lt \infty$ (the second-moment hypothesis is sharp at $\sqrt{n}$ scaling: for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, $n^{-1/2}\sum _ {i=1}^{n} Y _ {i} \stackrel{d}{=} \sqrt{n}Y _ {1}$ diverges in probability). By Cauchy–Schwarz, $𝔼\Vert Y\Vert \le (𝔼\Vert Y\Vert^{2})^{1/2} \lt \infty$ and $\vert(Y _ {a} - \mu _ {a})(Y _ {b} - \mu _ {b})\vert \le \Vert Y - \mu\Vert^{2}$ with $𝔼\Vert Y - \mu\Vert^{2} = 𝔼\Vert Y\Vert^{2} - \Vert\mu\Vert^{2} \lt \infty$, so $\mu = 𝔼[Y] \in ℝ^{k}$ and $𝑽 = 𝔼[(Y - \mu)(Y - \mu)^{\prime}] \in ℝ^{k \times k}$ are finite with $𝑽$ symmetric positive semidefinite ($\lambda^{\prime}𝑽\lambda = 𝔼[(\lambda^{\prime}(Y - \mu))^{2}] \ge 0$). Fix any unit vector $\lambda \in ℝ^{k}$ ($\lambda^{\prime}\lambda = 1$) and set $U _ {i} := \lambda^{\prime}(Y _ {i} - \mu)$, which are i.i.d. real random variables with $𝔼[U _ {1}] = 0$ and $𝔼[U _ {1}^{2}] = \sigma _ {\lambda}^{2} := \lambda^{\prime}𝑽\lambda \in [0, \infty)$. Using the integral-by-parts Taylor bound $\vert e^{iu} - 1 - iu + \frac{1}{2}u^{2}\vert = \vert-\int _ {0}^{u}(u - s)(e^{is} - 1)\thinspace ds\vert \le \min(\vert u\vert^{3}/6, u^{2})$ ($u \in ℝ$) on $\varphi _ {U}(s) := 𝔼[e^{isU _ {1}}]$, we obtain $\vert\varphi _ {U}(s) - (1 - \frac{1}{2}\sigma _ {\lambda}^{2}s^{2})\vert \le s^{2}𝔼[U _ {1}^{2}\min(\vert s\vert\thinspace\vert U _ {1}\vert/6, 1)] = o(s^{2})$ as $s \to 0$ by `hansen_2022_probabilitystatistics :: Theorem A.26` since $U _ {1}^{2} \in L^{1}$. For any $t \in ℝ$, independence gives $𝔼[e^{it(n^{-1/2}\sum _ {i=1}^{n} U _ {i})}] = a _ {n}^{n}$ where $a _ {n} := \varphi _ {U}(t/\sqrt{n}) = 1 - \frac{\sigma _ {\lambda}^{2}t^{2}}{2n} + o(n^{-1})$ satisfies $\vert a _ {n}\vert \le 1$; comparing with $b _ {n} := \exp(-\sigma _ {\lambda}^{2}t^{2}/(2n)) \in (0, 1]$ via $\vert a _ {n}^{n} - b _ {n}^{n}\vert \le n\vert a _ {n} - b _ {n}\vert$ yields $\varphi _ {n^{-1/2}\sum _ {i=1}^{n} U _ {i}}(t) \to \exp(-\frac{1}{2}\sigma _ {\lambda}^{2}t^{2})$, so Lévy's Continuity Theorem (Billingsley (1995, Theorem 26.3); equivalently, the scalar CLT `hansen_2022_probabilitystatistics :: Theorem 8.3` applied to the i.i.d. $U _ {i}$) gives $\lambda^{\prime}\sqrt{n}(\bar{Y} - \mu) = n^{-1/2}\sum _ {i=1}^{n} U _ {i} \xrightarrow{d} \mathrm{N}(0, \lambda^{\prime}𝑽\lambda) \stackrel{d}{=} \lambda^{\prime}Z$ where $Z \sim \mathrm{N}(0, 𝑽)$. Since this holds for every unit vector $\lambda \in ℝ^{k}$, the Cramér–Wold device (`hansen_2022_probabilitystatistics :: Theorem 8.4` and `hansen_2022_probabilitystatistics :: Theorem 8.5`; Billingsley (1995, Theorem 29.4)) yields $\sqrt{n}(\bar{Y} - \mu) \xrightarrow{d} \mathrm{N}(0, 𝑽)$.

**Note.** The sample mean is the average displayed in the weak law in Section 6.3. Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 43-49; manuscript p. 157.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L114-L130)

---

### Result (6.4 singular covariance in the CLT)

**Depends on:** Theorem 6.3

**Regime.** i.i.d. random vectors with finite second moment, inherited: Theorem 6.3.

**Delivers.** The multivariate normal limit permits a singular covariance matrix.

**Statement.**
The central limit theorem shows that the distribution of the sample mean is approximately normal in large samples. For some applications it may be useful to notice that Theorem 6.3 does not impose any restrictions on $𝑽$ other than that the elements are finite. Therefore this result allows for the possibility of singular $𝑽$.

**Proof.** Not proved in source. The single-paragraph remark observes that Theorem 6.3 imposes only finite covariance elements and therefore permits singular V.

**Note (addendum).** Mathematical completion (measure-theoretic formulation and proof for singular $𝑽$): Under $𝔼\Vert Y\Vert^{2} \lt \infty$ (equivalently $\mu \in ℝ^{k}$ and finite diagonal variances $𝑽 _ {jj} \lt \infty$, since $𝔼\Vert Y\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(𝑽) + \Vert\mu\Vert^{2}$ and $\vert 𝑽 _ {ab}\vert \le (𝑽 _ {aa}𝑽 _ {bb})^{1/2}$), $𝑽 = 𝔼[(Y - \mu)(Y - \mu)^{\prime}]$ is automatically symmetric and positive semidefinite ($𝑽 \ge 0$), though $\mathop{\mathrm{rank}}\nolimits(𝑽) = r \lt k$ ($\det 𝑽 = 0$) is permitted. When $r \lt k$, $\mathrm{N}(0, 𝑽)$ has no Lebesgue density on $ℝ^{k}$; instead, taking the spectral decomposition $𝑽 = 𝑸\boldsymbol{\Lambda}𝑸^{\prime}$ ($𝑸 \in O(k)$, $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {r}, 0, \dots, 0){}$) and symmetric square root $𝑽^{1/2} = 𝑸\boldsymbol{\Lambda}^{1/2}𝑸^{\prime}$, $Z \sim \mathrm{N}(0, 𝑽)$ is defined as the law of $𝑽^{1/2}\varepsilon$ with $\varepsilon \sim \mathrm{N}(0, 𝑰 _ {k})$—equivalently, the unique Borel probability law on $ℝ^{k}$ with characteristic function $\varphi _ {Z}(s) = \exp(-\frac{1}{2}s^{\prime}𝑽s)$ ($s \in ℝ^{k}$), supported on the $r$-dimensional subspace $\mathop{\mathrm{col}}\nolimits(𝑽) = (\ker 𝑽)^{\perp} \subsetneq ℝ^{k}$ (degenerating to the Dirac mass $\delta _ {0}$ at $0 \in ℝ^{k}$ when $r = 0$). In the proof of `Theorem 6.3`, for every unit vector $\lambda \in ℝ^{k}$, $U _ {i} = \lambda^{\prime}(Y _ {i} - \mu)$ has variance $\sigma _ {\lambda}^{2} = \lambda^{\prime}𝑽\lambda \ge 0$: if $\lambda \notin \ker(𝑽)$, $\sigma _ {\lambda}^{2} \gt 0$ gives $n^{-1/2}\sum _ {i=1}^{n} U _ {i} \xrightarrow{d} \mathrm{N}(0, \sigma _ {\lambda}^{2}) \stackrel{d}{=} \lambda^{\prime}Z$; if $\lambda \in \ker(𝑽)$, $𝔼[U _ {i}^{2}] = 0$ implies $U _ {i} = 0$ a.s., so $n^{-1/2}\sum _ {i=1}^{n} U _ {i} = 0 \xrightarrow{d} \delta _ {0} \stackrel{d}{=} \lambda^{\prime}Z$. Hence `hansen_2022_probabilitystatistics :: Theorem 8.4` yields $\sqrt{n}(\bar{Y} - \mu) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ without nonsingularity of $𝑽$ (whereas standardizing by $𝑽^{-1/2}$ or forming $n(\bar{Y} - \mu)^{\prime}𝑽^{-1}(\bar{Y} - \mu) \xrightarrow{d} \chi _ {k}^{2}$ requires $𝑽 \gt 0$; cf. `hansen_2022_probabilitystatistics :: Theorem 8.5`).

**Note.** The sentence immediately before the conclusion identifies the restriction on the covariance matrix. Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 51-51; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L160-L176)

---

### Theorem 6.4

**Depends on:** Definition 6.2

**Regime.** Rowwise independent centered random vectors, positive minimum eigenvalue of the summed covariance matrix and the Lindeberg condition (6.2).

**Delivers.** Convergence in distribution of the covariance-standardized row sum to the standard multivariate normal.

**Statement.**
**Theorem 6.4 Multivariate Lindeberg CLT**. Suppose that for all $n, Y _ {n i} \in ℝ^{k}, i=$ $1, \ldots, r _ {n}$, are independent but not necessarily identically distributed with expectations $𝔼\left[Y _ {n i}\right]=0$ and variance matrices $𝑽 _ {n i}=𝔼\left[Y _ {n i} Y _ {n i}^{\prime}\right]$. Set $\overline{𝑽} _ {n}=\sum _ {i=1}^{n} 𝑽 _ {n i}$. Suppose $\nu _ {n}^{2}=\lambda _ {\text {min }}\left(\overline{𝑽} _ {n}\right)\gt0$ and for all ${\epsilon\gt0}$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert Y _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (6.2)
$$

Then as $n \rightarrow \infty$

$$
    \overline{𝑽} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} Y _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right) .
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (printed slip).** The statement prints “Set V̄\_n = Σ\_{i=1}^{n} V_ni”, with upper limit n. The row is indexed i = 1, ..., r_n, and both the Lindeberg condition (6.2) and the normalized sum in the conclusion run to r_n; read the upper limit of the covariance sum as r_n, so that V̄\_n is the covariance matrix of the row sum.

**Note (addendum).** Mathematical completion (omitted proof of Multivariate Lindeberg CLT): Assume for each $n \ge 1$ that $r _ {n} \ge 1$ and $Y _ {n1}, \dots, Y _ {nr _ {n}}$ are mutually independent Borel-measurable $ℝ^{k}$-valued random vectors on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ with $𝔼\Vert Y _ {ni}\Vert^{2} \lt \infty$, $𝔼[Y _ {n i}] = 0$, $𝑽 _ {ni} = 𝔼[Y _ {ni}Y _ {ni}^{\prime}]$, and row covariance sum $\overline{𝑽} _ {n} = \sum _ {i=1}^{r _ {n}} 𝑽 _ {ni}$ (reading upper limit $r _ {n}$ in place of the printed $n$), with $\nu _ {n}^{2} = \lambda _ {\min}(\overline{𝑽} _ {n}) \gt 0$ for all sufficiently large $n$, and let $\overline{𝑽} _ {n}^{1/2}$ solve $\overline{𝑽} _ {n}^{1/2}\overline{𝑽} _ {n}^{1/2\prime} = \overline{𝑽} _ {n}$ (`hansen_2022_probabilitystatistics :: Definition (9.11 matrix square root)`). Condition (6.2) cannot be omitted: for $k = 1$, $r _ {n} = n$, $Y _ {n1} \sim \mathrm{Uniform}(-\sqrt{3}, \sqrt{3})$, and $Y _ {n2} = \dots = Y _ {nn} = 0$, $\overline{V} _ {n} = 1 \gt 0$ yet $\overline{V} _ {n}^{-1/2}\sum _ {i=1}^{n} Y _ {ni} = Y _ {n1} \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} \mathrm{N}(0, 1)$. *Proof* (`hansen_2022_probabilitystatistics :: Theorem 9.1` and `hansen_2022_probabilitystatistics :: Theorem 9.3`; Billingsley (1995, Theorem 27.2)): Fix any $\lambda \in ℝ^{k}$ with $\Vert\lambda\Vert = 1$ and set $U _ {ni} := \lambda^{\prime}\overline{𝑽} _ {n}^{-1/2}Y _ {ni}$. Then $U _ {n1}, \dots, U _ {nr _ {n}}$ are mutually independent with $𝔼[U _ {n i}] = 0$, variances $s _ {ni}^{2} := 𝔼[U _ {ni}^{2}] = \lambda^{\prime}\overline{𝑽} _ {n}^{-1/2}𝑽 _ {ni}(\overline{𝑽} _ {n}^{-1/2})^{\prime}\lambda$, and $\sum _ {i=1}^{r _ {n}} s _ {ni}^{2} = \Vert\lambda\Vert^{2} = 1$. Since $\overline{𝑽} _ {n}^{1/2\prime}\overline{𝑽} _ {n}^{1/2}$ is similar to $\overline{𝑽} _ {n}$, Cauchy–Schwarz gives $U _ {ni}^{2} \le \Vert(\overline{𝑽} _ {n}^{-1/2})^{\prime}\lambda\Vert^{2}\Vert Y _ {ni}\Vert^{2} \le \Vert Y _ {ni}\Vert^{2}/\lambda _ {\min}(\overline{𝑽} _ {n}) = \Vert Y _ {ni}\Vert^{2}/\nu _ {n}^{2}$, so $\lbrace U _ {ni}^{2} \ge \epsilon\rbrace \subseteq \lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$ and $L _ {n}(\epsilon) := \sum _ {i=1}^{r _ {n}} 𝔼[U _ {ni}^{2}\mathbb{1}\lbrace U _ {ni}^{2} \ge \epsilon\rbrace] \le \nu _ {n}^{-2}\sum _ {i=1}^{r _ {n}} 𝔼[\Vert Y _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace] \to 0$ for all ${\epsilon \gt 0}$ by (6.2), which also implies $\eta _ {n} := \max _ {1 \le i \le r _ {n}} s _ {ni}^{2} \le \epsilon + L _ {n}(\epsilon) \to 0$ (forcing $r _ {n} \ge \eta _ {n}^{-1} \to \infty$). Fix $t \in ℝ$ and put $\varphi _ {ni}(t) := 𝔼[e^{itU _ {ni}}]$. Using $\vert e^{iu} - (1 + iu - u^{2}/2)\vert \le \min(\vert u\vert^{3}/6, u^{2})$ and $𝔼[U _ {n i}] = 0$ gives $\sum _ {i=1}^{r _ {n}} \vert\varphi _ {ni}(t) - (1 - t^{2}s _ {ni}^{2}/2)\vert \le \frac{\vert t\vert^{3}\sqrt{\epsilon}}{6} + t^{2}L _ {n}(\epsilon) \to 0$ (letting $n \to \infty$ then ${\epsilon \downarrow 0}$), while $0 \le e^{-x} - (1 - x) \le x^{2}/2$ ($x \ge 0$) gives $\sum _ {i=1}^{r _ {n}} \vert e^{-t^{2}s _ {ni}^{2}/2} - (1 - t^{2}s _ {ni}^{2}/2)\vert \le \frac{t^{4}}{8}\eta _ {n} \to 0$. For $t^{2}\eta _ {n} \le 2$, all factors lie in $\lbrace z \in ℂ : \vert z\vert \le 1\rbrace$, so $\vert\prod _ {i=1}^{r _ {n}} \varphi _ {ni}(t) - e^{-t^{2}/2}\vert \le \sum _ {i=1}^{r _ {n}} \vert\varphi _ {ni}(t) - e^{-t^{2}s _ {ni}^{2}/2}\vert \to 0$. By Lévy's Continuity Theorem, $\lambda^{\prime}\overline{𝑽} _ {n}^{-1/2}\sum _ {i=1}^{r _ {n}} Y _ {ni} = \sum _ {i=1}^{r _ {n}} U _ {ni} \xrightarrow{d} \mathrm{N}(0, 1) \stackrel{d}{=} \lambda^{\prime}Z$ ($Z \sim \mathrm{N}(0, 𝑰 _ {k}){}$), and `hansen_2022_probabilitystatistics :: Theorem 8.4` yields $\overline{𝑽} _ {n}^{-1/2}\sum _ {i=1}^{r _ {n}} Y _ {ni} \xrightarrow{d} \mathrm{N}(0, 𝑰 _ {k})$.

**Note.** Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 55-65; manuscript p. 158.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L243-L290). Also: [`theorem_6_4`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L211-L241)

---

### Theorem 6.5

**Depends on:** Definition 6.2

**Regime.** Independent centered random vectors, positive definite limit of the average covariance and uniformly bounded moments of order 2 + δ for some δ > 0.

**Delivers.** Multivariate normal limit for the scaled row mean, with covariance equal to the limiting average covariance.

**Statement.**
**Theorem 6.5** Suppose $Y _ {n i} \in ℝ^{k}$ are independent but not necessarily identically distributed with expectations $𝔼\left[Y _ {n i}\right]=0$ and variance matrices $𝑽 _ {n i}=$ $𝔼\left[Y _ {n i} Y _ {n i}^{\prime}\right]$. Suppose

$$
    \frac{1}{n} \sum _ {i=1}^{n} 𝑽 _ {n i} \rightarrow 𝑽\gt0
$$

and for some ${\delta\gt0}$

$$
    \sup _ {n, i} 𝔼\left\Vert Y _ {n i}\right\Vert^{2+\delta}\lt\infty . \qquad (6.3)
$$

Then as $n \rightarrow \infty$

$$
    \sqrt{n} \bar{Y} \xrightarrow[d]{ } \mathrm{N}(0, 𝑽) \text {. }
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted Lyapunov reduction to `Theorem 6.4`): Assume for each $n \ge 1$ that $Y _ {n1}, \dots, Y _ {nn}$ are mutually independent Borel-measurable $ℝ^{k}$-valued random vectors ($\bar{Y} = n^{-1}\sum _ {i=1}^{n} Y _ {ni}$) with $𝔼[Y _ {n i}] = 0$ and $B := \sup _ {n \ge 1, 1 \le i \le n} 𝔼\Vert Y _ {ni}\Vert^{2+\delta} \lt \infty$ for some ${\delta \gt 0}$ (so $𝔼\Vert Y _ {ni}\Vert^{2} \le B^{2/(2+\delta)} \lt \infty$ and $𝑽 _ {ni} = 𝔼[Y _ {ni}Y _ {ni}^{\prime}]$ is finite). The strict inequality ${\delta \gt 0}$ in (6.3) cannot be weakened to $\delta = 0$: for independent scalar $Y _ {n i}$ with $ℙ[Y _ {ni} = \pm n] = 1/(2n^{2})$ and $ℙ[Y _ {n i} = 0] = 1 - n^{-2}$ ($1 \le i \le n$), $𝔼[Y _ {n i}] = 0$ and $𝔼[Y _ {n i}^{2}] = 1$ for all $n, i$ (so $n^{-1}\sum _ {i=1}^{n} V _ {ni} = 1 \gt 0$), yet $ℙ[\sqrt{n}\bar{Y} = 0] \ge (1 - n^{-2})^{n} \to 1$ so $\sqrt{n}\bar{Y} \xrightarrow{p} 0 \ne \mathrm{N}(0, 1)$. *Proof*: Set $\overline{𝑽} _ {n} := \sum _ {i=1}^{n} 𝑽 _ {ni}$ and $\widetilde{𝑽} _ {n} := n^{-1}\overline{𝑽} _ {n} \to 𝑽 \gt 0$. By Weyl's eigenvalue inequality, $n^{-1}\nu _ {n}^{2} = \lambda _ {\min}(\widetilde{𝑽} _ {n}) \to \lambda _ {\min}(𝑽) =: \lambda _ {0} \gt 0$, so there exists $N \in ℕ$ such that $\lambda _ {\min}(\widetilde{𝑽} _ {n}) \ge \lambda _ {0}/2 \gt 0$ and $\nu _ {n}^{2} \ge \frac{1}{2}n\lambda _ {0} \gt 0$ for all $n \ge N$. Fix ${\epsilon \gt 0}$; on $\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$ we have $\Vert Y _ {ni}\Vert^{\delta} \ge \epsilon^{\delta/2}\nu _ {n}^{\delta} \gt 0$, giving the everywhere pointwise bound $\Vert Y _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace \le \epsilon^{-\delta/2}\nu _ {n}^{-\delta}\Vert Y _ {ni}\Vert^{2+\delta}$. Summing expectations over $i = 1, \dots, n$ for $n \ge N$ gives $0 \le \nu _ {n}^{-2}\sum _ {i=1}^{n} 𝔼[\Vert Y _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace] \le \epsilon^{-\delta/2}\nu _ {n}^{-(2+\delta)}\sum _ {i=1}^{n} 𝔼\Vert Y _ {ni}\Vert^{2+\delta} \le \epsilon^{-\delta/2}(\frac{1}{2}\lambda _ {0})^{-(1+\delta/2)}Bn^{-\delta/2} \to 0$, verifying (6.2). Applying `Theorem 6.4` with unique symmetric positive definite square roots (Horn and Johnson (2012, Theorem 7.2.6)) gives $Z _ {n} := \overline{𝑽} _ {n}^{-1/2}\sum _ {i=1}^{n} Y _ {ni} = \widetilde{𝑽} _ {n}^{-1/2}(\sqrt{n}\bar{Y}) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑰 _ {k})$. From $\widetilde{𝑽} _ {n}^{1/2}(\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2}) + (\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2})𝑽^{1/2} = \widetilde{𝑽} _ {n} - 𝑽$, testing on a unit eigenvector of $\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2}$ gives $\Vert\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2}\Vert _ {\mathrm{op}} \le (2\sqrt{\lambda _ {0}/2})^{-1}\Vert\widetilde{𝑽} _ {n} - 𝑽\Vert _ {\mathrm{op}} \to 0$, so the joint limit $(\widetilde{𝑽} _ {n}^{1/2}, Z _ {n}) \xrightarrow{d} (𝑽^{1/2}, Z)$ (Slutsky, `hansen_2022_probabilitystatistics :: Theorem 8.7`) and `Theorem 6.7` applied to the continuous map $(𝑨, z) \mapsto 𝑨z$ yield $\sqrt{n}\bar{Y} = \widetilde{𝑽} _ {n}^{1/2}Z _ {n} \xrightarrow{d} 𝑽^{1/2}Z \sim \mathrm{N}(0, 𝑽)$ (projecting onto `hansen_2022_probabilitystatistics :: Theorem 9.2` via Cramér–Wold also extends the result to singular $𝑽 \ge 0$; see `hansen_2022_probabilitystatistics :: Theorem 9.4`).

**Note.** The bar denotes the sample mean, as in Section 6.3, here applied to the observations in row n. Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 67-83; manuscript p. 158.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L292-L338)

---

### Theorem 6.6

**Depends on:** Definition 6.1

**Regime.** Convergence in probability to a constant c and continuity of the map at c. No moment condition.

**Delivers.** Convergence in probability of the transformed vector to the transformed constant.

**Statement.**
**Theorem 6.6 Continuous Mapping Theorem (CMT)**. Let $Z _ {n} \in ℝ^{k}$ and $g(u)$ : $ℝ^{k} \rightarrow ℝ^{q}$. If $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ and $g(u)$ is continuous at $c$ then $g\left(Z _ {n}\right) \xrightarrow[p]{ } g(c)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Assume $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ ($n \ge 1$) are Borel measurable, $c \in ℝ^{k}$ is deterministic, and $g : ℝ^{k} \to ℝ^{q}$ ($k, q \ge 1$) is $(ℬ(ℝ^{k}), ℬ(ℝ^{q}))$-measurable as well as continuous at $c$: continuity at $c$ alone without Borel measurability away from $c$ does not make $g(Z _ {n})$ measurable (for $Z _ {n} \sim \mathrm{N}(0, 1/n) \xrightarrow{p} 0$ and a non-Borel set $E \subset [1, 2]$, $g(u) = u\mathbb{1} _ {E}(u)$ vanishes on $(-1, 1)$ and so is smooth at ${0}$, yet $\lbrace g(Z _ {n}) \gt 1/2\rbrace = \lbrace Z _ {n} \in E\rbrace$ is not an event; if $g$ is defined on an open subset $U \subseteq ℝ^{k}$ containing $c$, extending $g$ Borel-measurably outside $U$ makes $g(Z _ {n})$ well-defined at every finite $n$), while dropping continuity at $c$ fails (for $Z _ {n} = 1/n \xrightarrow{p} 0$ and $g(u) = \mathbb{1}\lbrace u \gt 0\rbrace$, $g(Z _ {n}) = 1 \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = g(0){}$). *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 7.7`): Fix any ${\epsilon \gt 0}$. By continuity of $g$ at $c$, there exists ${\delta \gt 0}$ such that $\Vert u - c\Vert \le \delta \implies \Vert g(u) - g(c)\Vert \le \epsilon$ (with $\lbrace u : \Vert u - c\Vert \le \delta\rbrace \subseteq U$ when $g$ is extended from open $U \ni c$). Thus $\lbrace\Vert Z _ {n} - c\Vert \le \delta\rbrace \subseteq \lbrace\Vert g(Z _ {n}) - g(c)\Vert \le \epsilon\rbrace$ for all $n \ge 1$, so monotonicity of probability and `Definition 6.1` give $1 \ge ℙ[\Vert g(Z _ {n}) - g(c)\Vert \le \epsilon] \ge ℙ[\Vert Z _ {n} - c\Vert \le \delta] \to 1$, proving $g(Z _ {n}) \xrightarrow{p} g(c)$. More generally (van der Vaart (1998, Theorem 2.3)), if $Z _ {n} \xrightarrow{p} Z$ on a common probability space and $ℙ[Z \in D _ {g}] = 0$, then $g(Z _ {n}) \xrightarrow{p} g(Z)$.

**Note.** Section 6.5 Continuous Mapping Theorem and Delta Method. Source passage: Ch_06/Ch_06.md, lines 89-89; manuscript p. 158.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L342-L351). Also: [`theorem_6_6_varying`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L353-L371)

---

### Theorem 6.7

**Depends on:** Definition 6.2

**Regime.** Convergence in distribution with zero probability under the limit law for the discontinuity set of g. No moment condition.

**Delivers.** Convergence in distribution to the image of the limiting random vector.

**Statement.**
**Theorem 6.7 Continuous Mapping Theorem.** If $Z _ {n} \xrightarrow[d]{ } Z$ as $n \rightarrow \infty$ and $g$ : $ℝ^{m} \rightarrow ℝ^{k}$ has the set of discontinuity points $D _ {g}$ such that $ℙ\left[Z \in D _ {g}\right]=0$, then $g\left(Z _ {n}\right) \xrightarrow[d]{ } g(Z)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Assume $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{m}$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^{m}$ ($m, k \ge 1$) are Borel measurable and $g : ℝ^{m} \to ℝ^{k}$ is $(ℬ(ℝ^{m}), ℬ(ℝ^{k}))$-measurable so that $g(Z _ {n})$ and $g(Z)$ are random vectors; the discontinuity set $D _ {g} = \bigcup _ {r=1}^{\infty}\lbrace x \in ℝ^{m} : \inf _ {\delta \gt 0}\sup _ {y, z \in B(x, \delta)}\Vert g(y) - g(z)\Vert \ge 1/r\rbrace$ is a countable union of closed sets ($F _ {\sigma}$) and hence automatically Borel measurable. The hypothesis $ℙ[Z \in D _ {g}] = 0$ is sharp: for $Z _ {n} = 1/n \xrightarrow{d} 0 = Z$ and $g(x) = \mathbb{1}\lbrace x \gt 0\rbrace$, $D _ {g} = \lbrace0\rbrace$ has $ℙ[Z \in D _ {g}] = 1$ and $g(Z _ {n}) = 1 \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = g(Z)$. *Proof* (Billingsley (1999, Theorem 2.7); van der Vaart (1998, Theorem 2.3); cf. `hansen_2022_probabilitystatistics :: Theorem 8.6`): By the Portmanteau closed-set criterion (`Definition 6.2`; Billingsley (1999, Theorem 2.1)), it suffices to show $\limsup _ {n \to \infty} ℙ[g(Z _ {n}) \in F] \le ℙ[g(Z) \in F]$ for every closed set $F \subseteq ℝ^{k}$. Fix $F \subseteq ℝ^{k}$ closed and let $x \in \overline{g^{-1}(F)}$, so $x _ {j} \to x$ for some sequence $x _ {j} \in g^{-1}(F)$ ($g(x _ {j}) \in F$). Either $x \in D _ {g}$, or $g$ is continuous at $x$ so $g(x _ {j}) \to g(x) \in F$ (since $F$ is closed), giving $x \in g^{-1}(F)$; hence $\overline{g^{-1}(F)} \subseteq g^{-1}(F) \cup D _ {g}$. Applying Portmanteau to $Z _ {n} \xrightarrow{d} Z$ on the closed set $\overline{g^{-1}(F)}$ and using $ℙ[Z \in D _ {g}] = 0$ yields $\limsup _ {n \to \infty} ℙ[g(Z _ {n}) \in F]$ ${} = \limsup _ {n \to \infty} ℙ[Z _ {n} \in g^{-1}(F)]$ ${} \le \limsup _ {n \to \infty} ℙ[Z _ {n} \in \overline{g^{-1}(F)}]$ ${} \le ℙ[Z \in \overline{g^{-1}(F)}]$ ${} \le ℙ[Z \in g^{-1}(F)] + ℙ[Z \in D _ {g}]$ ${} = ℙ[g(Z) \in F]$, proving $g(Z _ {n}) \xrightarrow{d} g(Z)$. In particular, when $Z _ {n} \xrightarrow{d} Z$ and $c _ {n} \xrightarrow{p} c$ (deterministic $c$) on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$, characteristic functions give joint convergence $(Z _ {n}, c _ {n}) \xrightarrow{d} (Z, c)$ (van der Vaart (1998, Theorem 2.7)), yielding Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) via `Theorem 6.7`.

**Note.** Section 6.5 Continuous Mapping Theorem and Delta Method. Source passage: Ch_06/Ch_06.md, lines 91-91; manuscript p. 158.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L373-L388)

---

[Next part](part_02.md)
