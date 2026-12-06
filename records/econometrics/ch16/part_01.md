[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 1 of 8

### Definition (16.2 partial sum process)

**Depends on:** none

**Statement.**
Take the multivariate random walk

$$
    Y _ {t}=Y _ {t-1}+e _ {t}
$$

where $\left(e _ {t}, ℱ _ {t}\right)$ is a vector MDS with finite covariance matrix $\Sigma$. By back-substitution we find $Y _ {t}=Y _ {0}+S _ {t}$ where

$$
    S _ {t}=\sum _ {i=1}^{t} e _ {i}
$$

is the cumulative sum of the errors up to time $t$. We call $S _ {t}$ a **partial sum process**.

The time index $t$ ranges from 0 to $n$. Write ${ }^{1} t=\lfloor n r\rfloor$ as a fraction $r$ of the sample size $n$. This allows us to write $S _ {\lfloor n r\rfloor}$ as a function of the fraction $r$. Divide by $\sqrt{n}$ so that the variance is stabilized. With these modifications we define the standardized partial sum process.

$$
    S _ {n}(r)=\frac{1}{\sqrt{n}} S _ {\lfloor n r\rfloor}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{\lfloor n r\rfloor} e _ {t} .
$$

**Note (addendum).** Mathematical completion: On a filtered probability space $(\Omega, ℱ, (ℱ _ {t}) _ {t \ge 0}, ℙ)$, assuming $(e _ {t}, ℱ _ {t}) _ {t \ge 1}$ is an $ℝ^{m}$-valued martingale difference sequence ($𝔼\Vert e _ {t}\Vert^{2} \lt \infty$, $e _ {t}$ is $ℱ _ {t}$-measurable, and $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$ a.s.) with constant conditional or unconditional covariance $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \in ℝ^{m \times m}$ (${\Sigma \ge 0}$), the convention $\sum _ {i=1}^{0} e _ {i} := 0$ makes $S _ {0} = 0$ and $S _ {n}(r) = 0$ for all $r \in [0, 1/n)$. Each sample path $r \mapsto S _ {n}(r)$ is right-continuous with left limits (càdlàg) on $[0, 1]$ with jump $n^{-1/2}e _ {t}$ at $r = t/n$ ($t = 1, \dots, n$), so $S _ {n}$ takes values in the Skorokhod space $D([0, 1]; ℝ^{m}) \subset \ell^{\infty}([0, 1]; ℝ^{m})$. By the martingale-difference orthogonality $𝔼[e _ {i}e _ {j}^{\prime}] = 𝔼[𝔼[e _ {i} \mid ℱ _ {i-1}]e _ {j}^{\prime}] = 0$ for $i \gt j$, $𝔼[S _ {n}(r)] = 0$ and $\mathop{\mathrm{cov}}\nolimits(S _ {n}(r _ {1}), S _ {n}(r _ {2})) = \frac{\lfloor n \min(r _ {1}, r _ {2}) \rfloor}{n}\Sigma \to \min(r _ {1}, r _ {2})\Sigma$ as $n \to \infty$.

**Note.** Defines the multivariate random walk $Y _ t = Y _ {t-1} + e _ t$, the cumulative partial sum process $S _ t = \sum _ {i=1}^t e _ i$, and the standardized partial sum step-function process $S _ n(r) = n^{-1/2} S _ {\lfloor nr \rfloor}$ on $r \in [0, 1]$. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 11-29; manuscript p. 549.

---

### Definition (16.2 uniform metric)

**Depends on:** none

**Statement.**
To do so we need to define the asymptotic distribution of a random function. The primary tool is the functional central limit theorem (FCLT) which is a component of empirical process theory (Chapter 18 of *Probability and Statistics for Economists*). It turns out that the FCLT depends on how we measure the difference between two functions. The most commonly used measure is the **uniform metric**. On the space of functions from $[0,1]$ to $ℝ^{m}$ it is

$$
    \rho\left(\nu _ {1}, \nu _ {2}\right)=\sup _ {0 \leq r \leq 1}\left\Vert\nu _ {1}(r)-\nu _ {2}(r)\right\Vert .
$$

**Note (addendum).** Mathematical completion: On the Banach space $\ell^{\infty}([0, 1]; ℝ^{m}) := \lbrace\nu : [0, 1] \to ℝ^{m} \mid \sup _ {0 \le r \le 1}\Vert\nu(r)\Vert \lt \infty\rbrace$ (where $\Vert\cdot\Vert$ is the Euclidean norm on $ℝ^{m}$), $\rho(\nu _ {1}, \nu _ {2}) = \sup _ {0 \le r \le 1}\Vert\nu _ {1}(r) - \nu _ {2}(r)\Vert$ is a complete metric, and $C([0, 1]; ℝ^{m})$ is a closed separable Banach subspace. However, the càdlàg space $D([0, 1]; ℝ^{m})$ is non-separable under $\rho$ ($\rho(\mathbb{1} _ {[u, 1]}, \mathbb{1} _ {[v, 1]}) = 1$ for $u \ne v$ in $(0, 1){}$), so the uniform Borel $\sigma$-algebra on $D([0, 1]; ℝ^{m})$ is too large for $S _ {n}$ to be Borel measurable (Billingsley (1999, Section 15)). Formalization in Lean 4 therefore equips $\ell^{\infty}([0, 1]; ℝ^{m})$ with Hoffmann–Jørgensen outer-expectation weak convergence (`hansen_2022_probabilitystatistics :: Definition 18.6`)—or equivalently equips $D([0, 1]; ℝ^{m})$ with Skorokhod's separable $J _ {1}$ metric, which coincides with $\rho$-weak convergence whenever the limit process lies in $C([0, 1]; ℝ^{m})$ a.s. (cf. Billingsley (1999, Theorem 13.4) and Davidson (1994, Theorem 28.4)).

**Note.** Defines the supremum (uniform) metric $\rho(\nu _ 1, \nu _ 2) = \sup _ {0 \leq r \leq 1} \Vert\nu _ 1(r) - \nu _ 2(r)\Vert$ on the space of functions from $[0, 1]$ to $ℝ^m$, with respect to which functional weak convergence and continuity in the continuous mapping theorem are defined. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 35-39; manuscript p. 550.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (16.2 Functional Central Limit Theorem)

**Depends on:** Definition (16.2 partial sum process), Definition (16.2 uniform metric), hansen_2022_probabilitystatistics :: Definition 18.6, hansen_2022_probabilitystatistics :: Definition 18.7, hansen_2022_probabilitystatistics :: Theorem 18.3

**Regime.** Sequence of random functions $S _ n(r)$ on $r \in [0, 1]$ equipped with the uniform metric.

**Delivers.** Sufficient conditions (convergence of finite-dimensional distributions and asymptotic equicontinuity) for functional weak convergence $S _ n(r) \xrightarrow{d} S(r)$ over $r \in [0, 1]$.

**Statement.**
The **Functional Central Limit Theorem** (Theorem 18.9 of *Probability and Statistics for Economists*) states that $S _ {n}(r) \xrightarrow[d]{ } S(r)$ as a function over $r \in[0,1]$ if two conditions hold:

1. The limit distributions of $S _ {n}(r)$ coincide with those of $S(r)$.
2. $S _ {n}(r)$ is asymptotically equicontinuous.

The first condition means that for any fixed $r _ {1}, \ldots, r _ {m},\left(S _ {n}\left(r _ {1}\right), \ldots, S _ {n}\left(r _ {m}\right)\right) \xrightarrow[d]{ }\left(S\left(r _ {1}\right), \ldots, S\left(r _ {m}\right)\right)$. The second condition is technical but essentially requires that $S _ {n}(r)$ is approximately continuous with respect to the uniform metric in large samples.

**Proof.** Not proved in source. The book cites Theorem 18.9 of Probability and Statistics for Economists.

**Note (printed slip).** The citation prints 'Theorem 18.9 of Probability and Statistics for Economists'; in that companion volume the Functional Central Limit Theorem is Theorem 18.3 (as cited in the proof of Theorem 16.1), whereas Theorem 18.9 is the Kolmogorov-Smirnov limit corollary.

**Note (addendum).** Mathematical completion (omitted proof of FCLT criterion): Let $S _ {n}$ be a sequence of maps from $(\Omega, ℱ, ℙ)$ into $\ell^{\infty}([0, 1]; ℝ^{m})$ under the uniform metric $\rho$, and let $S$ be a tight Borel-measurable process taking values in $C([0, 1]; ℝ^{m})$ almost surely (note that condition 1 requires joint convergence $(S _ {n}(r _ {1}), \dots, S _ {n}(r _ {k})) \xrightarrow{d} (S(r _ {1}), \dots, S(r _ {k}))$ for every finite $k \ge 1$ and $r _ {1}, \dots, r _ {k} \in [0, 1]$, where $k$ need not equal the state dimension $m$). By `hansen_2022_probabilitystatistics :: Theorem 18.3` (van der Vaart and Wellner (1996, Theorem 1.5.4 and Theorem 1.5.7)), total boundedness of $([0, 1], \vert\cdot\vert)$ plus stochastic asymptotic equicontinuity—for every ${\eta, \epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that $\limsup _ {n \to \infty} ℙ^{\ast}(\sup _ {\vert r _ {1} - r _ {2}\vert \le \delta}\Vert S _ {n}(r _ {1}) - S _ {n}(r _ {2})\Vert \gt \eta) \le \epsilon$ (`hansen_2022_probabilitystatistics :: Definition 18.7`)—makes the laws of $S _ {n}$ asymptotically tight in $\ell^{\infty}([0, 1]; ℝ^{m})$ via finite $\delta$-net approximation $S _ {n}^{(\delta)}(r) := S _ {n}(\lfloor r/\delta \rfloor \delta)$. Every subsequence has a further subsequence converging weakly to a tight Borel limit concentrated on $C([0, 1]; ℝ^{m})$, and since finite-dimensional projections separate laws on $C([0, 1]; ℝ^{m})$ by a $\pi\text{-}\lambda$ argument, condition 1 uniquely pins down the limit law as that of $S$, yielding $S _ {n} \xrightarrow{d} S$ in $(\ell^{\infty}([0, 1]; ℝ^{m}), \rho)$. Finite-dimensional convergence alone is insufficient: deterministic spikes $S _ {n}(r) = \max(0, 1 - n\vert r - 1/(2n)\vert \cdot 2n)$ on $[1/(4n), 3/(4n)]$ satisfy $S _ {n}(r) \to 0$ pointwise for every $r \in [0, 1]$, yet $\sup _ {0 \le r \le 1}\vert S _ {n}(r)\vert = 1 \not\to 0$ because asymptotic equicontinuity fails.

**Note.** Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 43-48; manuscript p. 550.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/FunctionalConvergence.lean#L18-L90)

---

### Result (16.2 finite-dimensional limit distributions of partial sum process)

**Depends on:** Definition (16.2 partial sum process), Theorem 14.11

**Regime.** Strictly stationary and ergodic vector martingale difference sequence $(e _ t, ℱ _ t)$ with finite covariance matrix $\Sigma = 𝔼[e _ t e _ t'] \lt \infty$.

**Delivers.** Finite-dimensional Gaussian limit properties of $S _ n(r)$: $S _ n(0) = 0$, $S _ n(r) \xrightarrow{d} \mathrm{N}(0, r\Sigma)$, and asymptotic independence of increments.

**Statement.**
We now characterize the limit distributions of $S _ {n}(r)$. There are three important properties.

1. $S _ {n}(0)=0$.
2. For any $r, S _ {n}(r) \xrightarrow[d]{ } \mathrm{N}(0, r \Sigma)$.
3. For $r _ {1}\lt r _ {2}, S _ {n}\left(r _ {1}\right)$ and $S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)$ are asymptotically independent.

**Proof.**
The first property follows from the definition of $S _ {n}(r)$. For the second, set $N=\lfloor n r\rfloor$. For $r\gt0, N \rightarrow \infty$ as $n \rightarrow \infty$. The MDS CLT (Theorem 14.11) implies that

$$
    S _ {n}(r)=\sqrt{\frac{\lfloor n r\rfloor}{n}} \frac{1}{\sqrt{N}} \sum _ {t=1}^{N} e _ {t} \underset{d}{\longrightarrow} \sqrt{r} \mathrm{\nobreakspace N}(0, \Sigma)=\mathrm{N}(0, r \Sigma)
$$

as claimed. For the third property the assumption that $e _ {t}$ is a MDS implies that $S _ {n}\left(r _ {1}\right)$ and $S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)$ are uncorrelated. An extension of the above previous asymptotic argument shows that they are jointly asymptotically normal with a zero covariance and hence are asymptotically independent.

**Note (addendum).** Mathematical completion: Assume $(e _ {t}, ℱ _ {t}) _ {t \in ℤ}$ is a strictly stationary and ergodic $ℝ^{m}$-valued martingale difference sequence with $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}]$ finite ($𝔼\Vert e _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$). In Property 2, at $r = 0$ we have $S _ {n}(0) = 0 = \mathrm{N}(0, 0 \cdot \Sigma)$ trivially, while for $r \in (0, 1]$, $\lfloor nr \rfloor / n \to r$ and `Theorem 14.11` paired with Slutsky's theorem (`Theorem 6.7`) give $S _ {n}(r) \xrightarrow{d} \mathrm{N}(0, r\Sigma)$ (including possibly singular ${\Sigma \ge 0}$ via Cramér–Wold). To prove Property 3 and full finite-dimensional convergence rigorously—since zero finite-sample covariance alone does not imply joint asymptotic normality without a joint CLT—fix $0 = r _ {0} \lt r _ {1} \lt \dots \lt r _ {k} \le 1$ and arbitrary vectors $\lambda _ {1}, \dots, \lambda _ {k} \in ℝ^{m}$, and form the triangular-array MDS $\xi _ {n,t} := \sum _ {j=1}^{k} \mathbb{1}\lbrace\lfloor nr _ {j-1}\rfloor \lt t \le \lfloor nr _ {j}\rfloor\rbrace \lambda _ {j}^{\prime} e _ {t}$ ($1 \le t \le n$) adapted to $ℱ _ {t}$. First replace $ℱ _ {t}$ by the natural filtration $\sigma(e _ {s} : s \le t)$; the MDS property passes to it by the tower property, and the partial sums do not change. Then $𝔼[e _ {t}e _ {t}^{\prime} \mid ℱ _ {t-1}]$ is one fixed measurable function of the shifted past of the strictly stationary and ergodic sequence (for a general filtration this sequence need not even be stationary), so with $𝔼\Vert e _ {t}\Vert^{2} \lt \infty$ the ergodic theorem (`Theorem 14.9`) gives $\frac{1}{n}\sum _ {t=1}^{n} 𝔼[\xi _ {n,t}^{2} \mid ℱ _ {t-1}] = \sum _ {j=1}^{k} \frac{1}{n}\sum _ {t=\lfloor nr _ {j-1}\rfloor + 1}^{\lfloor nr _ {j}\rfloor} \lambda _ {j}^{\prime}𝔼[e _ {t}e _ {t}^{\prime} \mid ℱ _ {t-1}]\lambda _ {j} \xrightarrow{p} \sum _ {j=1}^{k} (r _ {j} - r _ {j-1})\lambda _ {j}^{\prime}\Sigma\lambda _ {j}$, and identical distribution of $e _ {t}$ yields the conditional Lindeberg condition $\frac{1}{n}\sum _ {t=1}^{n}𝔼[\xi _ {n,t}^{2}\mathbb{1}\lbrace\vert\xi _ {n,t}\vert \gt \varepsilon\sqrt{n}\rbrace] \le (\max _ {j}\Vert\lambda _ {j}\Vert^{2})𝔼[\Vert e _ {1}\Vert^{2}\mathbb{1}\lbrace\Vert e _ {1}\Vert \gt \varepsilon\sqrt{n}/(\max _ {j}\Vert\lambda _ {j}\Vert + 1)\rbrace] \to 0$. By the Martingale Array CLT (Hall and Heyde (1980, Corollary 3.1); Davidson (1994, Theorem 24.3)) and Cramér–Wold, $(S _ {n}(r _ {1}), S _ {n}(r _ {2}) - S _ {n}(r _ {1}), \dots, S _ {n}(r _ {k}) - S _ {n}(r _ {k-1})) \xrightarrow{d} (G _ {1}, \dots, G _ {k})$ with independent $G _ {j} \sim \mathrm{N}(0, (r _ {j} - r _ {j-1})\Sigma)$.

**Note.** Derived immediately following the three listed properties in Section 16.2 using the MDS central limit theorem. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 50-54; proof lines 56-62; manuscript p. 550.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/FiniteDimensionalLimits.lean#L96-L212)

---

### Definition 16.1

**Depends on:** none

**Statement.**
**Definition 16.1** A vector **Brownian motion** $B(r)$ for $r \geq 0$ is defined by the properties:

1. $B(0)=0$.
2. For any $r, B(r) \sim \mathrm{N}(0, r \Sigma)$.
3. For any $r _ {1} \leq r _ {2}, B\left(r _ {1}\right)$ and $B\left(r _ {2}\right)-B\left(r _ {1}\right)$ are independent.

We call $\Sigma$ the covariance matrix of $B(r)$. If $\Sigma=𝑰 _ {m}$ we say that $B(r)$ is a **standard Brownian motion** and denote it as $W(r)$. It satisfies $B(r)=\Sigma^{1 / 2} W(r)$.

**Note (addendum).** Mathematical completion: Well-posedness requires $\Sigma \in ℝ^{m \times m}$ to be symmetric positive semidefinite ($\Sigma^{\prime} = \Sigma \ge 0$), with $\Sigma^{1/2}$ denoting its unique symmetric positive-semidefinite square root (`Theorem A.4`). Note that Properties 1–3 alone fix only the finite-dimensional Gaussian distributions ($\mathop{\mathrm{cov}}\nolimits(B(r _ {1}), B(r _ {2})) = \min(r _ {1}, r _ {2})\Sigma$); modifying a continuous Brownian motion $B$ at a single independent $\mathrm{Uniform}[0, 1]$ random time $U$ to $B(U) + 1$ preserves Properties 1–3 for every fixed grid $(r _ {1}, \dots, r _ {k})$ while destroying path continuity! A bona fide Brownian motion (Wiener process) additionally requires almost surely continuous sample paths $r \mapsto B(r)$. Existence of a continuous modification follows from Kolmogorov's continuity criterion because for $W(r) \sim \mathrm{N}(0, r𝑰 _ {m})$ and any $r _ {1}, r _ {2} \ge 0$, $𝔼\Vert W(r _ {2}) - W(r _ {1})\Vert^{4} = m(m + 2)\vert r _ {2} - r _ {1}\vert^{2}$, where the exponent ${2 \gt 1}$ guarantees a modification with locally $\gamma$-Hölder continuous paths for every $\gamma \in (0, 1/2)$, and setting $B(r) := \Sigma^{1/2}W(r)$ preserves continuity and Properties 1–3.

**Note.** Defines vector Brownian motion $B(r)$ with covariance matrix $\Sigma$ and standard Brownian motion $W(r)$ with $\Sigma = 𝑰 _ m$ satisfying $B(r) = \Sigma^{1/2} W(r)$. The following paragraph notes that $B(r)$ is almost surely continuous, nowhere differentiable, and also called a Wiener process. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 66-72; manuscript p. 551.

---

### Theorem 16.1

**Depends on:** Definition (16.2 partial sum process), Definition (16.2 uniform metric), Result (16.2 Functional Central Limit Theorem), Result (16.2 finite-dimensional limit distributions of partial sum process), Definition 16.1, Theorem 14.11, Result (Billingsley's Inequality B.52), hansen_2022_probabilitystatistics :: Definition 18.7, hansen_2022_probabilitystatistics :: Theorem 18.3

**Regime.** Strictly stationary and ergodic vector martingale difference sequence $(e _ t, ℱ _ t)$ with finite covariance matrix $\Sigma = 𝔼[e _ t e _ t'] \lt \infty$.

**Delivers.** Functional weak convergence $S _ n(r) \xrightarrow{d} B(r)$ over $r \in [0, 1]$ to a vector Brownian motion with covariance matrix $\Sigma$.

**Statement.**
**Theorem 16.1 Weak Convergence of Partial Sum Process** If $\left(e _ {t}, ℱ _ {t}\right)$ is a strictly stationary and ergodic MDS and $\Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right]\lt\infty$ then as a function over $r \in[0,1], S _ {n}(r) \xrightarrow[d]{ } B(r)$, a Brownian motion with covariance matrix $\Sigma$.

**Referenced equations:**

$$
    ℙ\left[\max _ {1 \leq i \leq n}\left\vert S _ {i}\right\vert\gt\sigma _ {n} \lambda\right] \leq 2 ℙ\left[\left\vert S _ {n}\right\vert\gt\frac{\sigma _ {n} \lambda}{2}\right] . \qquad (\text{B.52})
$$

**Proof.**
In the text we showed that the limit distributions of $S _ {n}$ coincide with those of $B$. To appeal to the Functional Central Limit Theorem (Theorem 18.3 of *Probability and Statistics for Economists*) we need to verify that $S _ {n}$ is asymptotically equicontinuous (see Definition 18.7 of *Probability and Statistics for Economists*). For simplicity we focus on the scalar case $e _ {t} \in ℝ$.

Assume without loss of generality that $\sigma^{2}=1$. Take any ${0\lt\eta\lt1}$ and ${0\lt\epsilon\lt1}$. Set $\delta \leq \epsilon \eta^{4} / 48^{2}$. Note that

$$
    \sup _ {\left\vert r _ {2}-r _ {1}\right\vert \leq \delta}\left\vert S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)\right\vert \leq 2 \sup _ {0 \leq j \leq\lfloor 1 / \delta\rfloor} \sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(j \delta+r)-S _ {n}(j \delta)\right\vert .
$$

Then

$$
    \begin{aligned}
    ℙ\left[\sup _ {\left\vert r _ {2}-r _ {1}\right\vert \leq \delta}\left\vert S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)\right\vert\gt\eta\right] & \leq ℙ\left[\bigcup _ {j=0}^{\lfloor 1 / \delta\rfloor} \sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(j \delta+r)-S _ {n}(j \delta)\right\vert\gt\frac{\eta}{2}\right] \cr
    & \leq \sum _ {j=0}^{\lfloor 1 / \delta\rfloor} ℙ\left[\sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(j \delta+r)-S _ {n}(j \delta)\right\vert\gt\frac{\eta}{2}\right] \cr
    & \leq\left(\frac{1}{\delta}+1\right) ℙ\left[\sup _ {0 \leq r \leq \delta}\left\vert S _ {n}(r)\right\vert\gt\frac{\eta}{2}\right] \cr
    & =\left(\frac{1}{\delta}+1\right) ℙ\left[\max _ {i \leq\lfloor n \delta\rfloor}\left\vert\frac{1}{\sqrt{n}} \sum _ {t=1}^{i} e _ {t}\right\vert\gt\frac{\eta}{2}\right] \cr
    & \leq 2\left(\frac{1}{\delta}+1\right) ℙ\left[\left\vert\frac{1}{\sqrt{n}} \sum _ {t=1}^{\lfloor n \delta\rfloor} e _ {t}\right\vert\gt\frac{\eta}{4}\right] .
    \end{aligned}
$$

The final inequality is Billingsley's (B.52) which holds because $\delta\lt\eta / 4 \sqrt{2}$ under the assumptions. Our statement (B.52) of Billingsley's inequality assumes that $e _ {t}$ is an i.i.d. sequence; the result can be extended to a MDS sequence.

The CLT implies that $n^{-1 / 2} \sum _ {t=1}^{\lfloor n \delta\rfloor} e _ {t} \xrightarrow[d]{ } Z _ {\delta} \sim \mathrm{N}(0, \delta)$. For $n$ sufficiently large the final line is bounded by

$$
    \frac{3}{\delta} ℙ\left[\left\vert Z _ {\delta}\right\vert\gt\frac{\eta}{4}\right]=\frac{3}{\delta} ℙ\left[Z _ {\delta}^{4}\gt\frac{\eta^{4}}{16^{2}}\right] \leq \frac{3}{\delta} \frac{16^{2}}{\eta^{4}} 𝔼\left[Z^{4}\right]=\frac{48^{2}}{\eta^{4}} \delta=\epsilon . \qquad (16.25)
$$

The first inequality is Markov's, the following equality $𝔼\left[Z _ {\delta}^{4}\right]=3 \delta^{2}$, and the final equality is the assumption $\delta=\epsilon \eta^{4} / 48^{2}$. This shows that $S _ {n}$ satisfies the definition of asymptotic equicontinuity.

**Note (printed slip).** In the proof's Markov inequality display (16.25), the fourth moment prints $𝔼[Z^4]$ without the subscript $\delta$; read $𝔼[Z _ \delta^4]$, matching the sentence immediately following (16.25).

**Note (addendum).** Mathematical completion: The printed proof invokes `Result (Billingsley's Inequality B.52)` (which relies on independence of increments and can fail for general MDS without conditional-variance control) and treats only $m = 1$, while also shifting $\sup _ {0 \le r \le \delta}\vert S _ {n}(j\delta + r) - S _ {n}(j\delta)\vert \stackrel{d}{=} \sup _ {0 \le r \le \delta}\vert S _ {n}(r)\vert$ slightly across non-integer $nj\delta$. For a self-contained Lean-4 proof valid for any strictly stationary, ergodic MDS $(e _ {t}, ℱ _ {t})$ in $ℝ^{m}$ with $𝔼\Vert e _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$: (1) *Measurability of discrete maxima*: Because $S _ {n}$ is constant on $[k/n, (k+1)/n)$, $\sup _ {\vert r _ {2} - r _ {1}\vert \le \delta}\Vert S _ {n}(r _ {2}) - S _ {n}(r _ {1})\Vert$ is a maximum over finitely many pairs $(k _ {1}, k _ {2}) \in \lbrace0, \dots, n\rbrace^{2}$ and hence $ℱ _ {n}$-measurable. (2) *Reduction to* $m = 1$: Fix $c \in ℝ^{m}$ with $\Vert c\Vert = 1$ and put $\widetilde{e} _ {t} := c^{\prime}e _ {t}$. By Brown (1971, Theorem 3) (see also Hall and Heyde (1980, Theorem 4.1)), strict stationarity and ergodicity of $(\widetilde{e} _ {t}, ℱ _ {t})$ imply both the ergodic conditional variance law $\frac{1}{n}\sum _ {t=1}^{\lfloor nr \rfloor}𝔼[\widetilde{e} _ {t}^{2} \mid ℱ _ {t-1}] \xrightarrow{p} r\sigma _ {c}^{2}$ ($\sigma _ {c}^{2} = c^{\prime}\Sigma c$) uniformly on $r \in [0, 1]$ and the Lindeberg condition $\frac{1}{n}\sum _ {t=1}^{n}𝔼[\widetilde{e} _ {t}^{2}\mathbb{1}\lbrace\vert\widetilde{e} _ {t}\vert \gt \varepsilon\sqrt{n}\rbrace] = 𝔼[\widetilde{e} _ {1}^{2}\mathbb{1}\lbrace\vert\widetilde{e} _ {1}\vert \gt \varepsilon\sqrt{n}\rbrace] \to 0$; stopping the martingale at the first time the cumulative conditional variance exceeds $j\delta\sigma _ {c}^{2} + \delta\sigma _ {c}^{2}$ and applying Doob's $L^{2}$/fourth-moment martingale maximal inequality on truncated summands (Hall and Heyde (1980, Theorem 2.11)) yields asymptotic equicontinuity of $c^{\prime}S _ {n}$ without assuming i.i.d. increments. (3) *Vector lift*: Choosing $c$ to be each standard basis vector $u _ {1}, \dots, u _ {m}$ of $ℝ^{m}$, $\sup _ {\vert r _ {2}-r _ {1}\vert \le \delta}\Vert S _ {n}(r _ {2}) - S _ {n}(r _ {1})\Vert \le \sum _ {\ell=1}^{m}\sup _ {\vert r _ {2}-r _ {1}\vert \le \delta}\vert u _ {\ell}^{\prime}(S _ {n}(r _ {2}) - S _ {n}(r _ {1}))\vert$ proves vector asymptotic equicontinuity; combining with `Result (16.2 finite-dimensional limit distributions of partial sum process)` and `Result (16.2 Functional Central Limit Theorem)` gives $S _ {n} \xrightarrow{d} B$ (cf. the martingale-difference FCLT of Davidson (1994, Theorem 27.14)). Note ergodicity is indispensable: if $\sigma \sim \mathrm{Rademacher}\pm 1$ is drawn once at $t = 0$ and $e _ {t} = (1 + \sigma)\varepsilon _ {t}$ with $\varepsilon _ {t} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $(e _ {t}, ℱ _ {t})$ is a strictly stationary MDS, yet $S _ {n}$ converges to a non-Gaussian scale mixture $(1 + \sigma)W$ rather than Brownian motion.

**Note.** The proof in Section 16.22 verifies asymptotic equicontinuity for the scalar case (noting that Billingsley's inequality (B.52) is stated in Appendix B for i.i.d. summands and extends to martingale differences) and combines it with the finite-dimensional limit distributions established in Result (16.2 finite-dimensional limit distributions of partial sum process). For a random walk $Y _ t = Y _ 0 + S _ t$ with $Y _ 0$ finite almost surely, $n^{-1/2} Y _ {\lfloor nr \rfloor} = S _ n(r) + o _ p(1) \xrightarrow{d} B(r)$. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 78-78; proof lines 1369-1397; manuscript p. 551.

**Note (references).** (1) Brown, B. M. (1971). "Martingale central limit theorems." The Annals of Mathematical Statistics, 42(1), 59-66. https://doi.org/10.1214/aoms/1177693494 — full paper (Sections 1-7). (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/MartingaleFunctionalLimit.lean#L12-L24). Also: [`theorem_16_1_forall`](../../../lean/Hansen_METRICS/Ch16/MartingaleFunctionalLimit.lean#L26-L37)

---

### Assumption 16.1

**Depends on:** none

**Regime.** Strictly stationary mean-zero difference process $\Delta Y _ t$ with no deterministic component, finite innovation covariance $\Sigma$, and Wold representation $\Delta Y _ t = \Theta(\mathrm{L}) e _ t$.

**Statement.**
**Assumption 16.1** $\Delta Y _ {t}$ is strictly stationary with no deterministic component, mean zero, and finite covariance matrix $\Sigma$. The coefficients of its Wold representation $\Delta Y _ {t}=\Theta(\mathrm{L}) e _ {t}$ satisfy

$$
    \sum _ {j=0}^{\infty}\left\Vert\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell}\right\Vert\lt\infty . \qquad (16.1)
$$

**Note (addendum).** Mathematical completion: Here $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \lt \infty$ denotes the finite positive-semidefinite covariance matrix of the white-noise Wold innovation $e _ {t} \in ℝ^{m}$ (`Theorem 15.2`, $\Theta _ {0} = 𝑰 _ {m}$, $\sum _ {\ell=0}^{\infty}\mathop{\mathrm{tr}}\nolimits(\Theta _ {\ell}\Sigma\Theta _ {\ell}^{\prime}) \lt \infty$), and $\Vert\cdot\Vert$ is any matrix norm on $ℝ^{m \times m}$. Notice that well-posedness of the inner tail sum $\sum _ {\ell=j+1}^{\infty}\Theta _ {\ell}$ and of $\Theta(1) = \sum _ {\ell=0}^{\infty}\Theta _ {\ell}$ (used in `Theorem 16.2`) requires convergence of $\sum _ {\ell=0}^{\infty}\Theta _ {\ell}$: a clean sufficient condition standard in Lean-4 / econometrics formalizations (Phillips and Solo (1992, Lemma 2.1)) is *1-summability* $\sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$, which simultaneously guarantees absolute summability $\sum _ {\ell=0}^{\infty}\Vert\Theta _ {\ell}\Vert \le \Vert\Theta _ {0}\Vert + \sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$ and (by Tonelli's theorem) $\sum _ {j=0}^{\infty}\Vert\sum _ {\ell=j+1}^{\infty}\Theta _ {\ell}\Vert \le \sum _ {j=0}^{\infty}\sum _ {\ell=j+1}^{\infty}\Vert\Theta _ {\ell}\Vert = \sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$, hence (16.1) (with exact equality when $m = 1$ and $\Theta _ {\ell} \ge 0$ for all ${\ell \ge 1}$). Note that 0-summability $\sum _ {\ell=0}^{\infty}\Vert\Theta _ {\ell}\Vert \lt \infty$ alone does *not* imply (16.1): for $\Theta _ {\ell} = \ell^{-3/2}$ (${\ell \ge 1}$), $\sum _ {\ell=1}^{\infty}\vert\Theta _ {\ell}\vert \lt \infty$, yet $\vert\sum _ {\ell=j+1}^{\infty}\Theta _ {\ell}\vert \sim 2j^{-1/2}$ is not even square-summable, violating (16.1).

**Note.** Imposes the 1-summability condition $\sum _ {j=0}^\infty \Vert\sum _ {\ell=j+1}^\infty \Theta _ \ell\Vert \lt \infty$ (16.1) on the Wold moving-average coefficient matrices of $\Delta Y _ t$, ensuring that the Beveridge-Nelson transitory lag polynomial $\Theta^\ast(z)$ has absolutely summable coefficients. Section 16.3 Beveridge-Nelson Decomposition. Source passage: Ch_16/Ch_16.md, lines 98-102; manuscript p. 552.

**Note (references).** (1) Phillips, Peter C. B. and Victor Solo (1992): “Asymptotics for linear processes,” *The Annals of Statistics*, 20, 971-1001. · [DOI 10.1214/aos/1176348666](https://doi.org/10.1214/aos/1176348666)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/WoldRepresentation.lean#L41-L56)

---

### Theorem 16.2

**Depends on:** Assumption 16.1, Theorem 15.4

**Regime.** Unit root process $Y _ t$ whose first difference $\Delta Y _ t$ satisfies Assumption 16.1.

**Delivers.** Beveridge-Nelson polynomial factorization $\Theta(z) = \Theta(1) + (1 - z)\Theta^\ast(z)$ with $\sum _ {j=0}^\infty \Vert\Theta _ j^\ast\Vert \lt \infty$ and permanent-transitory decomposition $Y _ t = S _ t + U _ t + V _ 0$.

**Statement.**
**Theorem 16.2** Under Assumption 16.1 then (16.2)-(16.4) holds with $\sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty$. The process $\Delta Y _ {t}$ satisfies

$$
    \Delta Y _ {t}=\xi _ {t}+U _ {t}-U _ {t-1}
$$

and

$$
    Y _ {t}=S _ {t}+U _ {t}+V _ {0}
$$

where $S _ {t}=\sum _ {i=1}^{t} \xi _ {t}$ is a random walk, $\xi _ {t}$ is white noise with variance $\Theta(1) \Sigma \Theta(1)^{\prime}$, $U _ {t}$ is strictly stationary, and $V _ {0}$ is an initial condition.

**Referenced equations:**

$$
    \sum _ {j=0}^{\infty}\left\Vert\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell}\right\Vert\lt\infty . \qquad (16.1)
$$

**Proof.**
Consider the following factorization of the lag polynomial

$$
    \Theta(z)=\Theta(1)+(1-z) \Theta^{\ast}(z) \qquad (16.2)
$$

where $\Theta(1)=\sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ and $\Theta^{\ast}(z)$ is the lag polynomial

$$
    \begin{aligned}
    \Theta^{\ast}(z) & =\sum _ {j=0}^{\infty} \Theta _ {j}^{\ast} z^{j}  \qquad (16.3)
    \end{aligned}
$$

$$
    \begin{aligned}
    \Theta _ {j}^{\ast} & =-\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} . \qquad (16.4)
    \end{aligned}
$$

At the end of this section we demonstrate (16.2)-(16.4). Assumption (16.1) is the same as $\sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty$, which implies that $U _ {t}=\Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {t}$ is convergent, strictly stationary, and ergodic (by Theorem 15.4).

The factorization (16.2) means that we can write

$$
    \Delta Y _ {t}=\xi _ {t}+U _ {t}-U _ {t-1} .
$$

where $\xi _ {t}=\Theta(1) e _ {t}$. This decomposes $\Delta Y _ {t}$ into the innovation $e _ {t}$ plus the first-difference of the stochastic process $U _ {t}$. Summing the differences we find

$$
    Y _ {t}=S _ {t}+U _ {t}+V _ {0}
$$

where $S _ {t}=\sum _ {i=1}^{t} \xi _ {t}$ and $V _ {0}=Y _ {0}-U _ {0}$. This decomposes the unit root process $Y _ {t}$ into the random walk $S _ {t}$, the stationary process $U _ {t}$, and an initial condition $V _ {0}$.

We close this section by verifying (16.2)-(16.4). Observe that the right-side of (16.2) is

$$
    \begin{aligned}
    \sum _ {j=0}^{\infty} \Theta _ {j}-\sum _ {j=0}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j}(1-z) & =\sum _ {j=0}^{\infty} \Theta _ {j}-\sum _ {j=0}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j}+\sum _ {j=0}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j+1} \cr
    & =\Theta _ {0}-\sum _ {j=1}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j}+\sum _ {j=1}^{\infty} \sum _ {\ell=j}^{\infty} \Theta _ {\ell} z^{j} \cr
    & =\Theta _ {0}+\sum _ {j=1}^{\infty} \Theta _ {j} z^{j}
    \end{aligned}
$$

which is $\Theta(z)$ as claimed.

**Note (printed slip).** Both the statement and the preceding derivation print $S _ t = \sum _ {i=1}^t \xi _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t \xi _ i$.

**Note (addendum).** Mathematical completion: Assume in addition to (16.1) that $\sum _ {\ell=0}^{\infty}\Theta _ {\ell}$ converges (which holds automatically under 1-summability $\sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$, or follows from $\Theta _ {0} + \sum _ {\ell=1}^{\infty}\Theta _ {\ell} = \Theta _ {0} - \Theta _ {0}^{\ast}$ once the telescoping tail $\Theta _ {0}^{\ast} = -\sum _ {\ell=1}^{\infty}\Theta _ {\ell}$ converges!). To justify the formal lag-operator algebra (16.2)–(16.4) rigorously in $L^{2}(\Omega; ℝ^{m})$ (and $ℙ$-a.s.): because $\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert \lt \infty$ and $𝔼\Vert e _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$, Minkowski's inequality gives $\sum _ {j=0}^{\infty}(𝔼\Vert\Theta _ {j}^{\ast}e _ {t-j}\Vert^{2})^{1/2} \le \mathop{\mathrm{tr}}\nolimits(\Sigma)^{1/2}\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert _ {\mathrm{op}} \lt \infty$ and $𝔼\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}e _ {t-j}\Vert \le (\mathop{\mathrm{tr}}\nolimits\Sigma)^{1/2}\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert _ {\mathrm{op}} \lt \infty$, so $U _ {t} := \sum _ {j=0}^{\infty}\Theta _ {j}^{\ast}e _ {t-j}$ converges both in $L^{2}$ and $ℙ$-a.s., and is strictly stationary with finite covariance (and ergodic when $(e _ {t})$ is ergodic, by `Theorem 15.4`). For any $N \ge 1$, the finite partial sum satisfies $\Theta(1)e _ {t} + \sum _ {j=0}^{N}\Theta _ {j}^{\ast}(e _ {t-j} - e _ {t-j-1}) = (\Theta(1) + \Theta _ {0}^{\ast})e _ {t} + \sum _ {j=1}^{N}(\Theta _ {j}^{\ast} - \Theta _ {j-1}^{\ast})e _ {t-j} - \Theta _ {N}^{\ast}e _ {t-N-1} = \sum _ {j=0}^{N}\Theta _ {j}e _ {t-j} - \Theta _ {N}^{\ast}e _ {t-N-1}$; since $\Vert\Theta _ {N}^{\ast}\Vert \to 0$ (from $\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert \lt \infty$) implies $𝔼\Vert\Theta _ {N}^{\ast}e _ {t-N-1}\Vert^{2} \le \Vert\Theta _ {N}^{\ast}\Vert _ {\mathrm{op}}^{2}\mathop{\mathrm{tr}}\nolimits(\Sigma) \to 0$ and $\sum _ {j=0}^{N}\Theta _ {j}e _ {t-j} \to \Delta Y _ {t}$ in $L^{2}$ by the Wold representation (`Theorem 15.2`), taking $L^{2}$ limits yields $\Delta Y _ {t} = \xi _ {t} + U _ {t} - U _ {t-1}$ a.s. with $\xi _ {t} = \Theta(1)e _ {t}$ and $S _ {t} = \sum _ {i=1}^{t}\xi _ {i}$ (Phillips and Solo (1992, Theorem 3.1)). Note that in the Beveridge–Nelson decomposition the permanent shock $\xi _ {t} = \Theta(1)e _ {t}$ and transitory component $U _ {t} = \Theta^{\ast}(\mathrm{L})e _ {t}$ are driven by the *same* innovation $e _ {t}$ (perfectly correlated when $m = 1$), whereas unobserved-components models with orthogonal trend/cycle shocks impose a different identification restriction (Morley, Nelson, and Zivot (2003)).

**Note.** Derived in the text immediately preceding the theorem box, with the polynomial factorization identity (16.2)-(16.4) verified algebraically at the close of Section 16.3. Beveridge and Nelson (1981) call the random walk $S _ t$ the permanent (trend) component of $Y _ t$ and the stationary linear process $U _ t = \Theta^\ast(\mathrm{L}) e _ t$ the transitory component. Section 16.3 Beveridge-Nelson Decomposition. Source passage: Ch_16/Ch_16.md, lines 144-156; proof lines 106-140, 164-174; manuscript p. 552.

**Note (references).** (1) Beveridge, Stephen, and Charles R. Nelson (1981): “A new approach to the decomposition of economic time series into permanent and transitory components with particular attention to measurement of the business cycle,” *Journal of Monetary Economics*, 7, 151-174. · [DOI 10.1016/0304-3932(81)90040-4](https://doi.org/10.1016/0304-3932%2881%2990040-4) (2) Morley, James C., Charles R. Nelson, and Eric Zivot (2003): “Why are the Beveridge-Nelson and unobserved-components decompositions of GDP so different?” *Review of Economics and Statistics*, 85, 235-243. · [DOI 10.1162/003465303765299765](https://doi.org/10.1162/003465303765299765) (3) Phillips, Peter C. B. and Victor Solo (1992): “Asymptotics for linear processes,” *The Annals of Statistics*, 20, 971-1001. · [DOI 10.1214/aos/1176348666](https://doi.org/10.1214/aos/1176348666)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/BeveridgeNelsonDecomposition.lean#L144-L182)

---

### Theorem 16.3

**Depends on:** Theorem 16.1, Assumption 16.1, Theorem 16.2, Theorem 6.15

**Regime.** Unit root process $Y _ t$ satisfying Assumption 16.1 whose Wold innovations $(e _ t, ℱ _ t)$ form a martingale difference sequence with covariance matrix $\Sigma$.

**Delivers.** Functional weak convergence $Z _ n(r) = n^{-1/2} Y _ {\lfloor nr \rfloor} \xrightarrow{d} B(r)$ over $r \in [0, 1]$ to a vector Brownian motion with long-run covariance matrix $\Omega = \Theta(1)\Sigma\Theta(1)'$.

**Statement.**
**Theorem 16.3** Under Assumption 16.1 and in addition $\left(e _ {t}, ℱ _ {t}\right)$ is a MDS with covariance matrix $\Sigma$, then as a function over $r \in[0,1], Z _ {n}(r) \xrightarrow[d]{ } B(r)$ a vector Brownian motion with covariance matrix $\Omega$.

**Proof.**
Under Assumption 16.1 a unit root process can be written as $Y _ {t}=S _ {t}+U _ {t}+V _ {0}$ where $S _ {t}=\sum _ {i=1}^{t} \xi _ {t}$. Define the scaled processes $Z _ {n}(r)=n^{-1 / 2} Y _ {\lfloor n r\rfloor}$ and $S _ {n}(r)=n^{-1 / 2} S _ {\lfloor n r\rfloor}$. We find

$$
    Z _ {n}(r)=S _ {n}(r)+\frac{1}{\sqrt{n}} V _ {0}+\frac{1}{\sqrt{n}} U _ {\lfloor n r\rfloor} .
$$

If the errors $e _ {t}$ are a MDS with covariance matrix $\Sigma$ then by Theorem 16.1, $S _ {n}(r) \xrightarrow[d]{ } B(r)$, a vector Brownian motion with covariance matrix $\Omega=\Theta(1) \Sigma \Theta(1)^{\prime}$. The initial condition $n^{-1 / 2} V _ {0}$ is $o _ {p}(1)$. The third term $n^{-1 / 2} U _ {\lfloor n r\rfloor}$ is $o _ {p}(1)$ if $\sup _ {1 \leq t \leq n}\left\vert\frac{1}{\sqrt{n}} U _ {t}\right\vert=o _ {p}(1)$, which holds under Theorem 6.15 if $U _ {t}$ has a finite variance. We now show that this holds under Assumption 16.1. The latter implies that $\sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty$, as discussed before Theorem 16.2. This implies

$$
    \left\Vert\mathop{\mathrm{var}}\nolimits\left[U _ {t}\right]\right\Vert=\left\Vert\sum _ {j=0}^{\infty} \mkern0mu \Theta _ {j}^{\ast} \Sigma \Theta _ {j}^{\ast \prime}\right\Vert \leq\Vert\Sigma\Vert \sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert^{2} \leq\Vert\Sigma\Vert \max _ {j}\left\Vert\Theta _ {j}^{\ast}\right\Vert \sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty
$$

as needed.

Together we find that

$$
    Z _ {n}(r)=S _ {n}(r)+o _ {p}(1) \underset{d}{\longrightarrow} B(r) .
$$

The variance of the limiting process is $\Omega=\Theta(1) \Sigma \Theta(1)^{\prime}$. This is the "long-run variance" of $\Delta Y _ {t}$.

**Note (printed slip).** The derivation preceding the theorem prints $S _ t = \sum _ {i=1}^t \xi _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t \xi _ i$.

**Note (addendum).** Mathematical completion: Two hypotheses used in the proof must be stated explicitly for Lean-4 formalization: (1) $(e _ {t}, ℱ _ {t}) _ {t \in ℤ}$ is *strictly stationary and ergodic* (not merely an MDS, because `Theorem 16.1` and `Theorem 15.4` require strict stationarity and ergodicity of $(e _ {t})$ so that $\xi _ {t} = \Theta(1)e _ {t}$ is a strictly stationary, ergodic MDS and $U _ {t} = \Theta^{\ast}(\mathrm{L})e _ {t}$ is strictly stationary with identically distributed $𝔼\Vert U _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[U _ {0}]) \lt \infty$), and (2) the initial condition $Y _ {0}$ (and hence $V _ {0} = Y _ {0} - U _ {0}$) is finite almost surely ($V _ {0} = O _ {p}(1){}$). Under strict stationarity of $U _ {t}$ with $𝔼\Vert U _ {0}\Vert^{2} \lt \infty$, the family $\lbrace\Vert U _ {t}\Vert^{2}\rbrace _ {t \ge 0}$ has identical distribution and is therefore uniformly integrable, so for every ${\varepsilon \gt 0}$, $ℙ(\sup _ {0 \le r \le 1}\Vert n^{-1/2}U _ {\lfloor nr \rfloor}\Vert \gt \varepsilon)$ ${} = ℙ(\max _ {0 \le t \le n}\Vert U _ {t}\Vert \gt \varepsilon\sqrt{n})$ ${} \le \sum _ {t=0}^{n}ℙ(\Vert U _ {t}\Vert^{2} \gt \varepsilon^{2}n)$ ${} = (n + 1)ℙ(\Vert U _ {0}\Vert^{2} \gt \varepsilon^{2}n)$ ${} \le \frac{n+1}{\varepsilon^{2}n}𝔼[\Vert U _ {0}\Vert^{2}\mathbb{1}\lbrace\Vert U _ {0}\Vert^{2} \gt \varepsilon^{2}n\rbrace]$ ${} \to 0$ as $n \to \infty$ (the uniform-metric bound extending `Theorem 6.15` to $t = 0, \dots, n$). Consequently $\rho(Z _ {n}, S _ {n}) \le n^{-1/2}\Vert V _ {0}\Vert + \sup _ {0 \le r \le 1}\Vert n^{-1/2}U _ {\lfloor nr \rfloor}\Vert \xrightarrow{p} 0$, and Slutsky's lemma on $(\ell^{\infty}([0, 1]; ℝ^{m}), \rho)$ (Billingsley (1999, Theorem 3.1)) yields $Z _ {n} \xrightarrow{d} B$ with $\mathop{\mathrm{cov}}\nolimits(B(1)) = \Omega = \Theta(1)\Sigma\Theta(1)^{\prime}$.

**Note.** Derived in the text immediately preceding the theorem box using the Beveridge-Nelson decomposition, Theorem 16.1, and Theorem 6.15. Section 16.4 Functional CLT. Source passage: Ch_16/Ch_16.md, lines 202-202; proof lines 180-200; manuscript p. 554.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L12-L27). Also: [`vectorBrownianPathLaw_map_coordinates_eq`](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L29-L56), [`weakConvergesOuter_vectorBrownian_transfer`](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L58-L73), [`theorem_16_3_forall`](../../../lean/Hansen_METRICS/Ch16/IntegratedWoldLimit.lean#L75-L90)

---

### Theorem 16.4

**Depends on:** Definition 16.1, Definition (16.2 uniform metric), Theorem 14.15

**Regime.** Unit root process $Y _ t$ whose first difference $\Delta Y _ t$ is strictly stationary, mean zero, and $\alpha$-mixing with $𝔼\Vert\Delta Y _ t\Vert^r \lt \infty$ and $\sum _ {\ell=1}^\infty \alpha(\ell)^{1 - 2/r} \lt \infty$ for some $r \gt 2$.

**Delivers.** Functional weak convergence $Z _ n(r) = n^{-1/2} Y _ {\lfloor nr \rfloor} \xrightarrow{d} B(r)$ over $r \in [0, 1]$ to a vector Brownian motion with long-run covariance matrix $\Omega$.

**Statement.**
**Theorem 16.4** If $\Delta Y _ {t}$ is strictly stationary, $𝔼\left[\Delta Y _ {t}\right]=0$, with mixing coefficients $\alpha(\ell)$, and for some $r\gt2, 𝔼\left\Vert\Delta Y _ {t}\right\Vert^{r}\lt\infty$ and $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-2 / r}\lt\infty$, then as a function over $r \in[0,1], Z _ {n}(r) \xrightarrow[d]{ } B(r)$, a vector Brownian motion with covariance matrix

$$
    \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[\Delta Y _ {t} \Delta Y _ {t-\ell}\right] . \qquad (16.5)
$$

**Proof.** Not proved in source. The book says: "For a proof see Davidson (1994, Theorems 31.5 and 31.15)."

**Note (printed slip).** Equation (16.5) prints $\Omega = \sum _ {\ell=-\infty}^\infty 𝔼[\Delta Y _ t \Delta Y _ {t-\ell}]$ without a transpose prime on the second factor; for vector-valued $\Delta Y _ t$ read $\Omega = \sum _ {\ell=-\infty}^\infty 𝔼[\Delta Y _ t \Delta Y _ {t-\ell}']$.

**Note (addendum).** Mathematical completion (omitted proof of $\alpha$-mixing FCLT): Assume $Y _ {0} = O _ {p}(1)$ so $n^{-1/2}Y _ {0} \xrightarrow{p} 0$ (note also that the cited Theorems 31.5 and 31.15 refer to the second edition of Davidson's text; in the first edition Davidson (1994), the corresponding $\alpha$-mixing FCLTs, under their own NED and mixing-size conditions, are Davidson (1994, Theorem 29.6), Davidson (1994, Corollary 29.7), and Davidson (1994, Corollary 29.19)). Set $X _ {t} := \Delta Y _ {t} \in ℝ^{m}$ and $ℱ _ {t} := \sigma(X _ {s} : s \le t)$. First, by Davydov's $\alpha$-mixing covariance inequality (`Theorem 14.13`, $\Vert 𝔼[X _ {t}X _ {t-\ell}^{\prime}]\Vert \le 8\thinspace\alpha(\ell)^{1 - 2/r}(𝔼\Vert X _ {t}\Vert^{r})^{2/r}$), the condition $\sum _ {\ell=1}^{\infty}\alpha(\ell)^{1 - 2/r} \lt \infty$ guarantees absolute summability $\sum _ {\ell=-\infty}^{\infty}\Vert 𝔼[X _ {t}X _ {t-\ell}^{\prime}]\Vert \lt \infty$, so $\Omega = \sum _ {\ell=-\infty}^{\infty}𝔼[X _ {t}X _ {t-\ell}^{\prime}] = \Sigma + \Lambda + \Lambda^{\prime}$ is symmetric and positive semidefinite ($\lim _ {n \to \infty}\mathop{\mathrm{var}}\nolimits(n^{-1/2}\sum _ {t=1}^{n}X _ {t}) = \Omega \ge 0$ by `Result (14.13 convergence of normalized sample mean variance)`). Second, for each coordinate $x _ t$ of $X _ t$, set $g _ \ell=x _ 0\mathop{\mathrm{sgn}}\nolimits(x _ 0𝔼[x _ \ell\mid ℱ _ 0])$, taking the sign at zero to be one. Then $g _ \ell$ is $ℱ _ 0$-measurable with $\vert g _ \ell\vert=\vert x _ 0\vert$. Conditional expectation and centering give $𝔼\vert x _ 0𝔼[x _ \ell\mid ℱ _ 0]\vert=\mathop{\mathrm{cov}}\nolimits(g _ \ell,x _ \ell)\le 8\alpha(\ell)^{1-2/r}\Vert x _ 0\Vert _ {L^r}^2$ by the same covariance inequality. This bound proves the absolute $L^1$ summability of the projective series used by Dedecker and Rio (2000, Theorem 1). Apply that theorem to each coordinate on the canonical stationary path space to obtain tightness of the polygonal interpolants in the uniform topology. Finite products of the coordinate compact sets give vector tightness. The difference between the polygonal and step paths is at most $n^{-1/2}\max _ {1\le t\le n}\Vert X _ t\Vert$, which vanishes in probability by the union bound and the $r$-th moment. The Davidson mixingale route with mixing size $-r/(r-2)$ requires a stronger condition than the stated summability. Finite-dimensional Gaussian convergence follows from the $\alpha$-mixing CLT (`Theorem 14.15`) applied to block linear combinations via Cramér–Wold, since removing gaps of length $m _ {n}\to\infty$ with $m _ {n}/n\to0$ contributes $o _ p(1)$ by the summed covariance bound and gives asymptotic factorization of the joint characteristic function by strong mixing, completing $Z _ {n} \xrightarrow{d} B$ via `Result (16.2 Functional Central Limit Theorem)`. Without short-memory summability, e.g. fractionally integrated increments with $\mathop{\mathrm{cov}}\nolimits(\Delta Y _ {t}, \Delta Y _ {t-\ell}) \sim \ell^{2d-1}$ ($d \in (0, 1/2){}$), $n^{-1/2}Y _ {\lfloor nr \rfloor}$ diverges and requires $n^{-(1/2 + d)}$ scaling to fractional Brownian motion.

**Note.** The commentary decomposes the long-run covariance matrix as $\Omega = \Sigma + \Lambda + \Lambda'$ where $\Sigma = \mathop{\mathrm{var}}\nolimits[\Delta Y _ t]$ and $\Lambda = \sum _ {\ell=1}^\infty 𝔼[\Delta Y _ t \Delta Y _ {t-\ell}']$. Section 16.4 Functional CLT. Source passage: Ch_16/Ch_16.md, lines 206-210; manuscript p. 554.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Dedecker, Jérôme and Emmanuel Rio (2000): “On the functional central limit theorem for stationary processes,” *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*, 36, 1-34. · [DOI 10.1016/s0246-0203(00)00111-4](https://doi.org/10.1016/s0246-0203%2800%2900111-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/MixingFunctionalLimit.lean#L84-L96)

---

### Definition (16.5 over-differenced process)

**Depends on:** none

**Statement.**
Take a univariate series $Y _ {t}$. Theorems 16.3 and 16.4 showed that if $\Delta Y _ {t}$ is stationary and mean zero then the level process $Y _ {t}$, suitably scaled, is asymptotically a Brownian motion with variance $\omega^{2}$. For this theory to be meaningful this variance should be strictly positive definite. To see why this is a potential restriction suppose that $Y _ {t}=a(\mathrm{\nobreakspace L}) e _ {t}$ where the coefficients of $a(z)$ are absolutely convergent and $e _ {t}$ is i.i.d. $\left(0, \sigma^{2}\right)$. Then $\Delta Y _ {t}=b(\mathrm{\nobreakspace L}) e _ {t}$ where $b(z)=(1-z) a(z)$ so $\omega^{2}=b(1)^{2} \sigma^{2}=0$. That is, $\Delta Y _ {t}$ has a long-run variance of 0 . We call the process $\Delta Y _ {t}$ **over-differenced**, since $Y _ {t}$ is strictly stationary and does not require differencing to achieve stationarity.

**Note (addendum).** Mathematical completion: In spectral terms (Chapter 14), if $Y _ {t} = a(\mathrm{L})e _ {t}$ with $\sum _ {j=0}^{\infty}\vert a _ {j}\vert \lt \infty$ and white noise $e _ {t} \sim (0, \sigma^{2})$, then $\Delta Y _ {t} = (1 - \mathrm{L})a(\mathrm{L})e _ {t} = b(\mathrm{L})e _ {t}$ satisfies $\sum _ {j=0}^{\infty}\vert b _ {j}\vert \le 2\sum _ {j=0}^{\infty}\vert a _ {j}\vert \lt \infty$ and has spectral density $f _ {\Delta Y}(\lambda) = \frac{\sigma^{2}}{2\pi}\vert1 - e^{-i\lambda}\vert^{2}\vert a(e^{-i\lambda})\vert^{2} = \frac{2\sigma^{2}}{\pi}\sin^{2}(\lambda/2)\vert a(e^{-i\lambda})\vert^{2}$, which vanishes at frequency zero: $\omega^{2} = 2\pi f _ {\Delta Y}(0) = b(1)^{2}\sigma^{2} = 0$. Consequently, the standardized partial sum $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\Delta Y _ {t} = n^{-1/2}(Y _ {\lfloor nr \rfloor} - Y _ {0}) \xrightarrow{p} 0$ uniformly on $[0, 1]$ (`Theorem 6.15`), degenerating to the zero process rather than a non-trivial Brownian motion.

**Note.** Defines an over-differenced process $\Delta Y _ t$ as the first difference of an already stationary process $Y _ t = a(\mathrm{L}) e _ t$, which consequently has zero long-run variance ($\omega^2 = 0$). Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 224-224; manuscript p. 554.

---

[Next part](part_02.md)
