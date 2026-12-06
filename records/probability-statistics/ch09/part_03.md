[Probability and Statistics: records](../README.md) / [`ch09`](../ch09.md) / part 3 of 4

### Theorem 9.7

**Depends on:** Definition 9.1, Theorem 1.2, Theorem 7.3

**Regime.** Uniform integrability of the rth absolute powers of the observations.

**Delivers.** The sample maximum divided by n to the power 1/r converges to zero in probability.

**Statement.**
**Theorem 9.7** If $\left\vert X _ {i}\right\vert^{r}$ is uniformly integrable then as $n \rightarrow \infty$

$$
    n^{-1 / r} \max _ {1 \leq i \leq n}\left\vert X _ {i}\right\vert \xrightarrow[p]{ } 0 . \qquad (9.10)
$$

**Proof.**
Take any ${\delta\gt0}$. The event $\left\lbrace\max _ {1 \leq i \leq n}\left\vert X _ {i}\right\vert\gt\delta n^{1 / r}\right\rbrace$ means that at least one of the $\left\vert X _ {i}\right\vert$ exceeds $\delta n^{1 / r}$, which is the same as the event $\bigcup _ {i=1}^{n}\left\lbrace\left\vert X _ {i}\right\vert\gt\delta n^{1 / r}\right\rbrace$ or equivalently $\bigcup _ {i=1}^{n}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt\delta^{r} n\right\rbrace$. By Booles' Inequality (Theorem 1.2.6) and Markov's inequality (Theorem 7.3)

$$
    \begin{aligned}
    ℙ\left[n^{-1 / r} \max _ {1 \leq i \leq n}\left\vert X _ {i}\right\vert\gt\delta\right] & =ℙ\left[\bigcup _ {i=1}^{n}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt\delta^{r} n\right\rbrace\right] \cr
    & \leq \sum _ {i=1}^{n} ℙ\left[\left\vert X _ {i}\right\vert^{r}\gt n \delta^{r}\right] \cr
    & \leq \frac{1}{n \delta^{r}} \sum _ {i=1}^{n} 𝔼\left[\left\vert X _ {i}\right\vert^{r} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt n \delta^{r}\right\rbrace\right] \cr
    & =\frac{1}{\delta^{r}} \max _ {i \leq n} 𝔼\left[\left\vert X _ {i}\right\vert^{r} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert^{r}\gt n \delta^{r}\right\rbrace\right] .
    \end{aligned}
$$

Since $\left\vert X _ {i}\right\vert^{r}$ is uniformly integrable, the final expression converges to zero as $n \delta^{r} \rightarrow \infty$. This establishes (9.10).

**Note (printed slip).** The last step replaces an average by its maximum with an equals sign. The argument uses an upper bound and requires $\leq$.

**Note (addendum).** Mathematical completion (hypotheses, inequality fix, zero-dependence generality, and Pareto sharpness): Requires $r \gt 0$ and $𝔼\vert X _ {i}\vert^{r} \lt \infty$ for every $i \ge 1$ so $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt M\rbrace] = 0$ (cf. `hansen_2022_econometrics :: Theorem 6.15`, `hansen_2022_econometrics :: Theorem 7.16`, and `hansen_2022_econometrics :: Theorem 7.17`): for $r = 0$, $n^{-1/r}$ is undefined; for $r \lt 0$, $X _ {i} \equiv 1$ has uniformly integrable $\vert X _ {i}\vert^{r} \equiv 1$ yet $n^{-1/r}\max _ {1 \le i \le n} \vert X _ {i}\vert = n^{1/\vert r\vert} \to \infty$; and under Definition 9.1's $\limsup$ alone without $𝔼\vert X _ {1}\vert^{r} \lt \infty$, line 560's bound $\delta^{-r}\max _ {1 \le i \le n} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ equals $+\infty$ for every $n \ge 1$. In the printed proof, note also that line 560 writes $=$ where $\le$ holds ($\frac{1}{n}\sum _ {i=1}^{n} a _ {i} \le \max _ {1 \le i \le n} a _ {i}$): strict monotonicity of $u \mapsto u^{r}$ on $[0, \infty)$ for $r \gt 0$ gives $\lbrace\vert X _ {i}\vert \gt \delta n^{1/r}\rbrace = \lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace$, part 6 of Theorem 1.2 iterated gives Boole's union bound, and $\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace \le (n\delta^{r})^{-1}\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace$ (refining Theorem 7.3) yields $ℙ[n^{-1/r}\max _ {1 \le i \le n} \vert X _ {i}\vert \gt \delta] \le \delta^{-r}\max _ {1 \le i \le n} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace] \le \delta^{-r}\sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert^{r}\mathbb{1}\lbrace\vert X _ {i}\vert^{r} \gt n\delta^{r}\rbrace] \to 0$ as $n\delta^{r} \to \infty$. Crucially, *no* independence or stationarity assumption on $\lbrace X _ {i}\rbrace$ is needed (extending verbatim to arrays $\lbrace X _ {ni} : 1 \le i \le n\rbrace$ with $\lim _ {M \to \infty} \sup _ {n \ge 1} \max _ {1 \le i \le n} 𝔼[\vert X _ {ni}\vert^{r}\mathbb{1}\lbrace\vert X _ {ni}\vert^{r} \gt M\rbrace] = 0$ and vector norms $\Vert X _ {i}\Vert$), and the $o _ {p}(n^{1/r})$ rate is sharp: for i.i.d. Pareto $X _ {i} \ge 1$ with $ℙ[X _ {i} \gt x] = x^{-\alpha}$ (${\alpha \gt 0}$), $\max _ {1 \le i \le n} X _ {i} = o _ {p}(n^{1/r})$ for all $0 \lt r \lt \alpha$, whereas at $r = \alpha$, $𝔼[X _ {i}^{\alpha}] = \infty$ and $ℙ[n^{-1/\alpha}\max _ {1 \le i \le n} X _ {i} \le x] = (1 - x^{-\alpha}/n)^{n} \to e^{-x^{-\alpha}}$ ($x \gt 0$).

**Note.** Section 9.6 Uniform Stochastic Bounds. Source passage: Ch_09/Ch_09.md, lines 213-217; proof lines 553-564; manuscript p. 183.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L879-L982). Also: [`theorem_9_7_array`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2277-L2379), [`theorem_9_7_normed`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2381-L2415)

---

### Theorem 9.8

**Depends on:** Result (9.11 expectation equality), Definition 8.1, Theorem A.24

**Regime.** Weak convergence and a uniform first absolute moment bound C.

**Delivers.** The first absolute moment of the limit is at most C.

**Statement.**
**Theorem 9.8** If $Z _ {n} \xrightarrow[d]{ } Z$ and $𝔼\left\vert Z _ {n}\right\vert \leq C$ then $𝔼\vert Z\vert \leq C$.

**Proof.**

We first establish the following Expectation Equality.
For any non-negative random variable $X$ with $𝔼[X]\lt\infty$,

$$
    𝔼[X]=\int _ {0}^{\infty} ℙ[X\gt u] d u . \qquad (9.16)
$$

To show this, let $F(u)$ be the distribution function of $X$ and set $F^{\ast}(u)=1-F(u)$. By integration by parts

$$
    𝔼[X]=\int _ {0}^{\infty} u d F(u)=-\int _ {0}^{\infty} u d F^{\ast}(u)=-\left[u F^{\ast}(u)\right] _ {0}^{\infty}+\int _ {0}^{\infty} F^{\ast}(u) d u=\int _ {0}^{\infty} ℙ[X\gt u] d u .
$$

Let $F _ {n}(u)$ and $F(u)$ be the distribution functions of $\left\vert Z _ {n}\right\vert$ and $\vert Z\vert$. Using (9.16), Definition 8.1, Fatou's Lemma (Theorem A.24), again (9.16), and the bound $𝔼\left\vert Z _ {n}\right\vert \leq C$,

$$
    \begin{aligned}
    𝔼\vert Z\vert & =\int _ {0}^{\infty}(1-F(x)) d x \cr
    & =\int _ {0}^{\infty} \lim _ {n \rightarrow \infty}\left(1-F _ {n}(x)\right) d x \cr
    & \leq \liminf _ {n \rightarrow \infty} \int _ {0}^{\infty}\left(1-F _ {n}(x)\right) d x \cr
    & =\liminf _ {n \rightarrow \infty} 𝔼\left\vert Z _ {n}\right\vert \leq C
    \end{aligned}
$$

as required.

**Note (addendum).** Mathematical completion (resolving circularity, discontinuity set of $F$, and vector extension): The conclusion holds under the weaker hypothesis $\liminf _ {n \to \infty} 𝔼\vert Z _ {n}\vert \le C$ and extends immediately to $ℝ^{k}$-valued random vectors with Euclidean norm $\Vert Z _ {n}\Vert$ (Billingsley (1999, Theorem 3.4); cf. `hansen_2022_econometrics :: Theorem 6.12`). Two measure-theoretic steps in the printed proof require completion: (1) *Avoiding circularity in* $𝔼\vert Z\vert = \int _ {0}^{\infty} (1 - F(x))\thinspace dx$: Line 568 states (9.16) under $𝔼[X] \lt \infty$, which cannot be assumed for $\vert Z\vert$ prior to proving $𝔼\vert Z\vert \le C$; instead, Tonelli's theorem (`Result (9.11 expectation equality)` completion, using Davidson (1994, Theorem 4.21)) establishes $𝔼[X] = \int _ {0}^{\infty} ℙ[X \gt x]\thinspace dx \in [0, \infty]$ unconditionally for *every* nonnegative random variable $X$. (2) *Discontinuity points of* $F$ *in line 585*: By Theorem 8.6, $Z _ {n} \xrightarrow{d} Z$ implies $\vert Z _ {n}\vert \xrightarrow{d} \vert Z\vert$, so Definition 8.1 gives $1 - F _ {n}(x) \to 1 - F(x)$ at every *continuity* point of $F$, not necessarily for all $x \gt 0$ (for $Z _ {n} = 1 + (-1)^{n}/n \to 1$, $1 - F _ {n}(1)$ alternates between ${1}$ and ${0}$ so $\lim _ {n \to \infty} (1 - F _ {n}(1))$ does not exist). Because $F$ is nondecreasing (Theorem 2.2), its jump set $D _ {F}$ is at most countable and hence has Lebesgue measure zero; restricting the integral to $(0, \infty) \setminus D _ {F}$ and applying Fatou's Lemma (Theorem A.24) gives $𝔼\vert Z\vert = \int _ {(0, \infty) \setminus D _ {F}} \lim _ {n \to \infty} (1 - F _ {n}(x))\thinspace dx \le \liminf _ {n \to \infty} \int _ {0}^{\infty} (1 - F _ {n}(x))\thinspace dx = \liminf _ {n \to \infty} 𝔼\vert Z _ {n}\vert \le C$ (alternatively, on $ℝ^{k}$, $𝔼[\Vert Z\Vert \wedge M] = \lim _ {n \to \infty} 𝔼[\Vert Z _ {n}\Vert \wedge M] \le \liminf _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert \le C$ by Billingsley (1999, Theorem 2.1), and $M \uparrow \infty$ via Theorem A.25).

**Note.** Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 229-229; proof lines 566-591; manuscript p. 183.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L986-L1022). Also: [`theorem_9_8_liminf`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1024-L1059)

---

### Theorem 9.9

**Depends on:** Definition 9.1, Theorem 9.8

**Regime.** Weak convergence of a uniformly integrable sequence.

**Delivers.** Convergence of expectations to the expectation of the weak limit.

**Statement.**
**Theorem 9.9** If $Z _ {n} \xrightarrow[d]{ } Z$ and $Z _ {n}$ is uniformly integrable then $𝔼\left[Z _ {n}\right] \rightarrow 𝔼[Z]$.

**Proof.**
Without loss of generality assume $Z _ {n}$ is scalar and $Z _ {n} \geq 0$. Let $a \wedge b=\min (a, b)$. Fix ${\epsilon\gt0}$. By Theorem 9.8 $Z$ is integrable, and by assumption $Z _ {n}$ is uniformly integrable. Thus we can find an $M\lt\infty$ such that for all large $n$,

$$
    𝔼[Z-(Z \wedge M)]=𝔼[(Z-M) \mathbb{1}\lbrace Z\gt M\rbrace] \leq 𝔼[Z \mathbb{1}\lbrace Z\gt M\rbrace] \leq \epsilon
$$

and

$$
    𝔼\left[Z _ {n}-\left(Z _ {n} \wedge M\right)\right]=𝔼\left[\left(Z _ {n}-M\right) \mathbb{1}\left\lbrace Z _ {n}\gt M\right\rbrace\right] \leq 𝔼\left[Z _ {n} \mathbb{1}\left\lbrace Z _ {n}\gt M\right\rbrace\right] \leq \epsilon .
$$

The function $\left(Z _ {n} \wedge M\right)$ is continuous and bounded. Since $Z _ {n} \xrightarrow[d]{ } Z$, boundedness implies $𝔼\left[Z _ {n} \wedge M\right] \rightarrow 𝔼[Z \wedge M]$. Thus for $n$ sufficiently large

$$
    \left\vert 𝔼\left[\left(Z _ {n} \wedge M\right)-(Z \wedge M)\right]\right\vert \leq \epsilon .
$$

Applying the triangle inequality and the above three inequalities we find

$$
    \left\vert 𝔼\left[Z _ {n}-Z\right]\right\vert \leq\left\vert 𝔼\left[Z _ {n}-\left(Z _ {n} \wedge M\right)\right]\right\vert+\left\vert 𝔼\left[\left(Z _ {n} \wedge M\right)-(Z \wedge M)\right]\right\vert+\vert 𝔼[Z-(Z \wedge M)]\vert \leq 3 \epsilon .
$$

Since $\epsilon$ is arbitrary we conclude $\left\vert 𝔼\left[Z _ {n}-Z\right]\right\vert \rightarrow 0$ as required.

**Note (addendum).** Mathematical completion (clamping proof on distinct spaces, distributional converse, and Vitali $L^{1}$ equivalence): Assume $𝔼\vert Z _ {n}\vert \lt \infty$ for all sufficiently large $n$ so $𝔼[Z _ {n}]$ is well-defined (cf. Billingsley (1999, Theorem 3.5) and `hansen_2022_econometrics :: Theorem 6.14`). (1) *Completing the printed proof of* $𝔼[Z _ {n}] \to 𝔼[Z]$: First, Definition 9.1 provides $M _ {0} \gt 0$ and $N _ {0}$ with $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {0}\rbrace] \le 1$ for $n \ge N _ {0}$, so $𝔼\vert Z _ {n}\vert \le M _ {0} + 1$ ($n \ge N _ {0}$) and Theorem 9.8 gives $𝔼\vert Z\vert \le M _ {0} + 1 \lt \infty$. Second, without assuming $Z _ {n} \ge 0$ (as $z \mapsto z \wedge M$ is unbounded below on $ℝ$), define for $M \gt 0$ the bounded continuous two-sided clamping map $g _ {M}(z) := \max(-M, \min(z, M))$ (applied coordinatewise if $Z _ {n} \in ℝ^{k}$ via Theorem 8.6). Since $\vert z - g _ {M}(z)\vert = (\vert z\vert - M)\mathbb{1}\lbrace\vert z\vert \gt M\rbrace \le \vert z\vert\mathbb{1}\lbrace\vert z\vert \gt M\rbrace$, choosing $M$ large makes $\vert 𝔼[Z _ {n}] - 𝔼[g _ {M}(Z _ {n})]\vert \le \epsilon$ for large $n$ and $\vert 𝔼[Z] - 𝔼[g _ {M}(Z)]\vert \le \epsilon$. Third, directly from Definition 8.1 (or Billingsley (1999, Theorem 2.1)), writing $g _ {M}(y) = -M + \int _ {-M}^{M} \mathbb{1}\lbrace y \gt u\rbrace\thinspace du$ and applying Fubini's theorem (Theorem A.23; the integrand $\mathbb{1}\lbrace y \gt u\rbrace$ is bounded on the finite measure space $\Omega \times [-M, M]$) gives $𝔼[g _ {M}(Z _ {n})] = -M + \int _ {-M}^{M} (1 - F _ {Z _ {n}}(u))\thinspace du \to -M + \int _ {-M}^{M} (1 - F _ {Z}(u))\thinspace du = 𝔼[g _ {M}(Z)]$ by Theorem A.26 since $1 - F _ {Z _ {n}}(u) \to 1 - F _ {Z}(u)$ outside the countable jump set of $F _ {Z}$. Fourth, writing $\vert 𝔼[Z _ {n}] - 𝔼[Z]\vert \le \vert 𝔼[Z _ {n}] - 𝔼[g _ {M}(Z _ {n})]\vert + \vert 𝔼[g _ {M}(Z _ {n})] - 𝔼[g _ {M}(Z)]\vert + \vert 𝔼[g _ {M}(Z)] - 𝔼[Z]\vert \le 3\epsilon$ avoids subtracting $Z _ {n} - Z$ across distinct probability spaces (and applying the same proof to $\vert Z _ {n}\vert \xrightarrow{d} \vert Z\vert$ gives $𝔼\vert Z _ {n}\vert \to 𝔼\vert Z\vert$). (2) *Distributional converse* (Billingsley (1999, Theorem 3.6)): Conversely, if $Z _ {n} \xrightarrow{d} Z$ with $𝔼\vert Z _ {n}\vert \lt \infty$ ($\forall n \ge 1$), $𝔼\vert Z\vert \lt \infty$, and $𝔼\vert Z _ {n}\vert \to 𝔼\vert Z\vert$, then $\lbrace Z _ {n}\rbrace$ is uniformly integrable: for every $M \gt 0$, $𝔼[\vert Z _ {n}\vert \wedge M] \to 𝔼[\vert Z\vert \wedge M]$, so subtracting from $𝔼\vert Z _ {n}\vert \to 𝔼\vert Z\vert$ gives $𝔼[(\vert Z _ {n}\vert - M) _ {+}] \to 𝔼[(\vert Z\vert - M) _ {+}]$; since $\vert z\vert\mathbb{1}\lbrace\vert z\vert \gt 2M\rbrace \le 2(\vert z\vert - M) _ {+}$, $\limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt 2M\rbrace] \le 2𝔼[(\vert Z\vert - M) _ {+}] \le 2𝔼[\vert Z\vert\mathbb{1}\lbrace\vert Z\vert \gt M\rbrace] \to 0$ as $M \to \infty$. (3) *Vitali* $L^{1}$ *Convergence Theorem on a common probability space* (cf. Davidson (1994, Theorem 12.8) for the almost-sure case; `MeasureTheory.tendstoInMeasure_iff_tendsto_Lp_finite` in `Mathlib`): For $Z _ {n}, Z \in L^{1}(\Omega, ℱ, ℙ)$, $𝔼\vert Z _ {n} - Z\vert \to 0$ holds if and only if $Z _ {n} \xrightarrow{p} Z$ and $\lbrace Z _ {n}\rbrace _ {n \ge 1}$ is $\sup _ {n \ge 1}$-uniformly integrable: if $Z _ {n} \xrightarrow{p} Z$ and $\lbrace Z _ {n}\rbrace$ is uniformly integrable, then $\vert Z _ {n} - Z\vert \xrightarrow{d} 0$ (`Result (8.2 convergence to a constant)`) and $\vert Z _ {n} - Z\vert\mathbb{1}\lbrace\vert Z _ {n} - Z\vert \gt M\rbrace \le 2\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M/2\rbrace + 2\vert Z\vert\mathbb{1}\lbrace\vert Z\vert \gt M/2\rbrace$ makes $\lbrace\vert Z _ {n} - Z\vert\rbrace$ uniformly integrable, so (1) gives $𝔼\vert Z _ {n} - Z\vert \to 0$; conversely, if $𝔼\vert Z _ {n} - Z\vert \to 0$, Theorem 7.3 gives $Z _ {n} \xrightarrow{p} Z$ and $𝔼[\vert Z _ {n}\vert\mathbb{1} _ {A}] \le 𝔼\vert Z _ {n} - Z\vert + 𝔼[\vert Z\vert\mathbb{1} _ {A}]$ yields uniform integrability by Davidson (1994, Theorem 12.9).

**Note.** Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 235-235; proof lines 593-617; manuscript p. 184.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1061-L1262). Also: [`theorem_9_9_abs`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1264-L1283)

---

### Theorem 9.10

**Depends on:** Theorem 9.2, Theorem 9.6, Theorem 9.9, Theorem 8.6, Theorem 2.11, Theorem 4.16, hansen_2022_econometrics :: Result (Rosenthal's Inequality B.50)

**Regime.** Independent heterogeneous array with converging average variance and a uniform absolute moment of order r > 2. Inherited: Theorem 9.2.

**Delivers.** Convergence of absolute moments of each order 0 < s < r to the corresponding normal moment.

**Statement.**
**Theorem 9.10** If $X _ {n i}$ satisfies the conditions of Theorem 9.2, and $\sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{r}\lt\infty$ for some $r\gt2$, then for any $0\lt s\lt r, 𝔼\left\vert Z _ {n}\right\vert^{s} \longrightarrow 𝔼\vert Z\vert^{s}$ where $Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$.

**Proof.**
Theorem 9.2 establishes $Z _ {n} \xrightarrow[d]{ } Z$ and the CMT establishes $Z _ {n}^{s} \xrightarrow[d]{ } Z^{s}$. We now establish that $Z _ {n}^{s}$ is uniformly integrable. By Lyapunov's inequality (Theorem 2.11), Minkowski's inequality (Theorem 4.16), and $\sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{r}=B\lt\infty$,

$$
    \left(𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{2}\right)^{1 / 2} \leq\left(𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{r}\right)^{1 / r} \leq 2\left(𝔼\left\vert X _ {n i}\right\vert^{r}\right)^{1 / r} \leq 2 B^{1 / r} . \qquad (9.17)
$$

The Rosenthal inequality (see *Econometrics*, Appendix B) establishes that there is a constant $R _ {r}\lt\infty$ such that

$$
    𝔼\left\vert\sum _ {i=1}^{n}\left(X _ {n i}-𝔼\left[X _ {n i}\right]\right)\right\vert^{r} \leq R _ {r}\left\lbrace\left(\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{2}\right)^{r / 2}+\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{r}\right\rbrace
$$

Therefore

$$
    \begin{aligned}
    𝔼\left\vert Z _ {n}\right\vert^{r} & =\frac{1}{n^{r / 2}} 𝔼\left(\left\vert\sum _ {i=1}^{n}\left(X _ {n i}-𝔼\left[X _ {n i}\right]\right)\right\vert^{r}\right) \cr
    & \leq \frac{1}{n^{r / 2}} R _ {r}\left\lbrace\left(\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{2}\right)^{r / 2}+\sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}-𝔼\left[X _ {n i}\right]\right\vert^{r}\right\rbrace \cr
    & \leq \frac{1}{n^{r / 2}} R _ {r}\left\lbrace\left(n 4 B^{2 / r}\right)^{r / 2}+n 2^{r} B\right\rbrace \cr
    & \leq 2^{r+1} R _ {r} B .
    \end{aligned}
$$

The second inequality is (9.17). This shows that $𝔼\left\vert Z _ {n}\right\vert^{r}$ is uniformly bounded so $\left\vert Z _ {n}\right\vert^{s}$ is uniformly integrable for any $s\lt r$ by Theorem 9.6. Since $\left\vert Z _ {n}\right\vert^{s} \xrightarrow[d]{ }\left\vert Z _ {n}\right\vert^{s}$ and $\left\vert Z _ {n}\right\vert^{s}$ is uniformly integrable, by Theorem 9.9 we conclude that $𝔼\left\vert Z _ {n}\right\vert^{s} \rightarrow 𝔼\vert Z\vert^{s}$ as stated.

**Note (printed slip).** In the proof, the opening sentences print $Z _ n^s \xrightarrow{d} Z^s$ and $\text{"}Z _ n^s$ is uniformly integrable" without absolute values; since $0 \lt s \lt r$ need not be an integer and $Z _ n, Z$ take negative values, read $\vert Z _ n\vert^s \xrightarrow{d} \vert Z\vert^s$ and $\text{"}\vert Z _ n\vert^s$ is uniformly integrable".

**Note (printed slip).** In the last sentence the weak limit repeats $\vert Z _ n\vert^s$. The limit variable in the conclusion is $\vert Z\vert^s$.

**Note (addendum).** Mathematical completion (derivation of Rosenthal's inequality, proof typos, and moment limit): Here $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - 𝔼[\bar{X} _ {n}])$ for row-wise mutually independent $X _ {n1}, \dots, X _ {nn}$ satisfying (9.5) and $\sup _ {n,i} 𝔼\vert X _ {ni}\vert^{r} =: B \lt \infty$ with $r \gt 2$ (which already implies (9.3) in Theorem 9.2 at $\delta = r - 2 \gt 0$). Note two minor typos in the printed proof: line 619 writes $Z _ {n}^{s} \xrightarrow{d} Z^{s}$ without absolute-value bars (undefined on $\lbrace Z _ {n} \lt 0\rbrace$ for non-integer $s \gt 0$), and line 642 writes $\vert Z _ {n}\vert^{s} \xrightarrow{d} \vert Z _ {n}\vert^{s}$ instead of $\vert Z _ {n}\vert^{s} \xrightarrow{d} \vert Z\vert^{s}$. (1) *Self-contained derivation of Rosenthal's inequality* (Bobkov, Chistyakov, and Götze (2023, Proposition 4.3.1); cf. Boucheron, Lugosi, and Massart (2013, Theorem 15.10), Boucheron, Lugosi, and Massart (2013, Theorem 15.11), `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`, `hansen_2022_econometrics :: Result (Khintchine's Inequality B.45)`, `hansen_2022_econometrics :: Result (Marcinkiewicz-Zygmund Inequality B.47)`, and `hansen_2022_econometrics :: Result (Rosenthal's Inequality B.50)`): Let $U _ {n i} := X _ {n i} - 𝔼[X _ {n i}]$ ($1 \le i \le n$), which are independent and zero-mean with $\Vert U _ {ni}\Vert _ {L^{r}} \le \Vert X _ {ni}\Vert _ {L^{r}} + \vert 𝔼[X _ {ni}]\vert \le 2B^{1/r}$ by Theorem 4.16 and Theorem 2.11 (establishing (9.17)). Introducing an independent copy $(U _ {n1}', \dots, U _ {nn}')$ and independent Rademacher signs $\varepsilon _ {1}, \dots, \varepsilon _ {n} \in \lbrace-1, 1\rbrace$, Jensen's symmetrization inequality (Theorem 2.9; `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`) and Fubini's theorem (Theorem A.23) give $𝔼\vert\sum _ {i=1}^{n} U _ {ni}\vert^{r} \le 𝔼\vert\sum _ {i=1}^{n} \varepsilon _ {i}(U _ {ni} - U _ {ni}')\vert^{r} \le 2^{r}𝔼\vert\sum _ {i=1}^{n} \varepsilon _ {i}U _ {ni}\vert^{r}$, and Khintchine's inequality (`hansen_2022_econometrics :: Result (Khintchine's Inequality B.45)`) yields the Marcinkiewicz-Zygmund bound $𝔼\vert\sum _ {i=1}^{n} U _ {ni}\vert^{r} \le 2^{r}B _ {r}𝔼[(\sum _ {i=1}^{n} U _ {ni}^{2})^{r/2}]$ (`hansen_2022_econometrics :: Result (Marcinkiewicz-Zygmund Inequality B.47)`). Setting $q := r/2 \gt 1$ and centering $V _ {ni} := U _ {ni}^{2} \ge 0$, applying von Bahr-Esseen (Davidson (1994, Theorem 15.17)) when $1 \lt q \le 2$ or dyadic induction via Marcinkiewicz-Zygmund on $V _ {n i} - 𝔼[V _ {n i}]$ when $q \gt 2$ (or the direct recursion of Bobkov, Chistyakov, and Götze (2023, Proposition 4.3.1) giving $R _ {r} \lt r!$) proves $𝔼\vert\sum _ {i=1}^{n} U _ {ni}\vert^{r} \le R _ {r}\lbrace(\sum _ {i=1}^{n} 𝔼[U _ {ni}^{2}])^{r/2} + \sum _ {i=1}^{n} 𝔼\vert U _ {ni}\vert^{r}\rbrace$. (2) *Uniform integrability and limit*: Thus $𝔼\vert Z _ {n}\vert^{r} \le 2^{r}R _ {r}B(1 + n^{1-r/2}) \le 2^{r+1}R _ {r}B \lt \infty$ since $1 - r/2 \lt 0$. For $0 \lt s \lt r$, continuity of $x \mapsto \vert x\vert^{s}$ gives $\vert Z _ {n}\vert^{s} \xrightarrow{d} \vert Z\vert^{s}$ (Theorem 9.2 and Theorem 8.6), and applying Theorem 9.6 to $W _ {n} := \vert Z _ {n}\vert^{s}$ at exponent $p := r/s \gt 1$ ($\sup _ {n} 𝔼\vert W _ {n}\vert^{p} = \sup _ {n} 𝔼\vert Z _ {n}\vert^{r} \le 2^{r+1}R _ {r}B$) yields uniform integrability of $\lbrace\vert Z _ {n}\vert^{s}\rbrace$ and hence $𝔼\vert Z _ {n}\vert^{s} \to 𝔼\vert Z\vert^{s} = \sigma^{s}2^{s/2}\pi^{-1/2}\Gamma(\frac{s+1}{2})$ by Theorem 9.9 and Theorem 5.4 (likewise $𝔼[Z _ {n}^{k}] \to 𝔼[Z^{k}]$ for integers $1 \le k \lt r$).

**Note.** The preceding paragraph in Section 9.7 defines Z_n as the sample mean minus its expectation, scaled by the square root of n. The limiting variance comes from (9.5) in Theorem 9.2. Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 239-239; proof lines 619-642; manuscript p. 184.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1963-L2173). Also: [`theorem_9_10_integer_moments`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2523-L2585)

---

### Definition (9.8 Edgeworth expansion)

**Depends on:** none

**Statement.**
The central limit theorem shows that normalized estimators are approximately normally distributed if the sample size $n$ is sufficiently large. In practice how good is this approximation? One way to measure the discrepancy between the actual distribution and the asymptotic distribution is by **higher-order expansions**. Higher-order expansions of the distribution function are known as **Edgeworth expansions**.

An Edgeworth expansion is a series representation for $G _ {n}(x)$ expressed as powers of $n^{-1 / 2}$.

**Note (addendum).** Mathematical completion: Formally, an Edgeworth 'series representation' is a finite-order *uniform asymptotic expansion* as $n \to \infty$ at fixed $k \ge 1$, $\lim _ {n \to \infty} n^{k/2}\sup _ {x \in ℝ} \vert G _ {n}(x) - \Phi(x) - \sum _ {j=1}^{k} n^{-j/2}p _ {j}(x)\phi(x)\vert = 0$ (Hall (1992, Section 2.2); cf. `hansen_2022_econometrics :: Definition (7.19 Edgeworth expansion)`), rather than a convergent infinite power series as $k \to \infty$ at fixed $n$: as shown by Cramér (1928) and recounted in Hall (1992, Section 2.2), infinite-series convergence requires severe tail decay of the type $𝔼[\exp(\frac{1}{4}Y^{2})] \lt \infty$, failing even for standardized $\mathrm{Exp}(1)$ summands. Furthermore, as proved in Bobkov, Chistyakov, and Götze (2023, Definition 4.7.2) and Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.3), the $k$-term Edgeworth approximant is the distribution function of a smooth *signed* measure of total mass ${1}$ matching the moments of $Z _ {n}$ up to order $k + 1$, whose density can take negative values in the tails at finite $n$ so it need not be nondecreasing or lie everywhere in $[0, 1]$.

**Note.** In Section 9.8, G_n denotes the CDF of the normalized sample mean for a random sample. The expansion uses powers of the inverse square root of the sample size. Section 9.8 Edgeworth Expansion for the Sample Mean. Source passage: Ch_09/Ch_09.md, lines 243-243, 246-246; manuscript p. 184.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Cramér, Harald (1928): “On the composition of elementary errors,” *Skandinavisk Aktuarietidskrift*, 11, 13-74 and 141-180. · [DOI 10.1080/03461238.1928.10416862](https://doi.org/10.1080/03461238.1928.10416862) · [DOI 10.1080/03461238.1928.10416872](https://doi.org/10.1080/03461238.1928.10416872) (3) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (9.8 Edgeworth expansion of the sample mean)

**Depends on:** Definition (9.8 Edgeworth expansion), Definition (9.8 even and odd functions), Result (9.8 Gaussian Hermite transform), Theorem 8.3, Theorem 5.25, Definition (2.24 cumulant generating function), Definition (2.24 cumulants), Definition (5.10 Hermite polynomials)

**Regime.** Random sample, finite fourth moment and the characteristic-function condition stated on folio 184. The derivation sets the mean to zero and the variance to one.

**Delivers.** Second-order distribution expansion for the standardized sample mean, with Hermite-polynomial corrections for skewness and kurtosis.

**Statement.**
Let $G _ {n}(x)$ be the distribution function of the normalized mean $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right) / \sigma$ for a random sample.

It equals

$$
    G _ {n}(x)=\Phi(x)-n^{-1 / 2} \frac{\kappa _ {3}}{6} H e _ {2}(x) \phi(x)-n^{-1}\left(\frac{\kappa _ {4}}{24} H e _ {3}(x)+\frac{\kappa _ {3}^{2}}{72} H e _ {5}(x)\right) \phi(x)+o\left(n^{-1}\right) \qquad (9.11)
$$

where $\Phi(x)$ and $\phi(x)$ are the standard normal distribution and density functions, $\kappa _ {3}$ and $\kappa _ {4}$ are the third and fourth cumulants of $X$, and $H e _ {j}(x)$ is the $j^{t h}$ Hermite polynomial (see Section 5.10).

Sufficient regularity conditions for the validity of the Edgeworth expansion (9.11) are $𝔼\left[X^{4}\right]\lt\infty$ and that the characteristic function of $X$ is bounded below one. This latter – known as Cramer's condition – requires $X$ to have an absolutely continuous distribution.

The expression (9.11) shows that the exact distribution $G _ {n}(x)$ can be written as the sum of the normal distribution, a $n^{-1 / 2}$ correction for the main effect of skewness, and a $n^{-1}$ correction for the main effect of kurtosis and the seconary effect of skewness. The $n^{-1 / 2}$ skewness correction is an even function ${ }^{2}$ of $x$ which means that it changes the distribution function symmetrically about zero. This means that this term captures skewness in the distribution of $Z _ {n}$. The $n^{-1}$ correction is an odd function ${ }^{3}$ of $x$ which means that this term moves probability mass symmetrically either away from, or towards, the center. This term captures kurtosis in the distribution of $Z _ {n}$.

**Proof.**
We now derive (9.11) using the moment generating function $M _ {n}(t)=𝔼\left[\exp \left(t Z _ {n}\right)\right]$ of the normalized mean $Z _ {n}$. For a more rigorous argument the characteristic funtion could be used with minimal change in details. For simplicity assume $\mu=0$ and $\sigma^{2}=1$. In the proof of the central limit theorem (Theorem 8.3) we showed that

$$
    M _ {n}(t)=\exp \left(n K\left(\frac{t}{\sqrt{n}}\right)\right)
$$

where $K(t)=\log (𝔼[\exp (t X)])$ is the cumulant generating function of $X$ (see Section 2.24). By a series expansion about $t=0$, the facts $K(0)=K^{(1)}(0)=0, K^{(2)}(0)=1, K^{(3)}(0)=\kappa _ {3}$ and $K^{(4)}(0)=\kappa _ {4}$, this equals

$$
    \begin{aligned}
    M _ {n}(t) & =\exp \left(\frac{t^{2}}{2}+n^{-1 / 2} \frac{\kappa _ {3}}{6} t^{3}+n^{-1} \frac{\kappa _ {4}}{24} t^{4}+o\left(n^{-1}\right)\right) \cr
    & =\exp \left(t^{2} / 2\right)+n^{-1 / 2} \exp \left(t^{2} / 2\right) \frac{\kappa _ {3}}{6} t^{3}+n^{-1} \exp \left(t^{2} / 2\right)\left(\frac{\kappa _ {4}}{24} t^{4}+\frac{\kappa _ {3}^{2}}{72} t^{6}\right)+o\left(n^{-1}\right) . \qquad (9.12)
    \end{aligned}
$$

The second line holds by a second-order expansion of the exponential function.

By the formula for the normal MGF, the fact $H e _ {0}(x)=1$, and repeated integration by parts applying Theorem 5.25.4, we find

$$
    \begin{aligned}
    \exp \left(t^{2} / 2\right) & =\int _ {-\infty}^{\infty} e^{t x} \phi(x) d x \cr
    & =\int _ {-\infty}^{\infty} e^{t x} H e _ {0}(x) \phi(x) d x \cr
    & =t^{-1} \int _ {-\infty}^{\infty} e^{t x} H e _ {1}(x) \phi(x) d x \cr
    & =t^{-2} \int _ {-\infty}^{\infty} e^{t x} H e _ {2}(x) \phi(x) d x \cr
    & \vdots \cr
    & =t^{-j} \int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
    \end{aligned}
$$

This implies that for any $j \geq 0$,

$$
    \exp \left(t^{2} / 2\right) t^{j}=\int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
$$

Substituting into (9.12) we find

$$
    \begin{aligned}
    M _ {n}(t) & =\int _ {-\infty}^{\infty} e^{t x} \phi(x) d x+n^{-1 / 2} \frac{\kappa _ {3}}{6} \int _ {-\infty}^{\infty} e^{t x} H e _ {3}(x) \phi(x) d x \cr
    & +n^{-1}\left(\frac{\kappa _ {4}}{24} \int _ {-\infty}^{\infty} e^{t x} H e _ {4}(x) \phi(x) d x+\frac{\kappa _ {3}^{2}}{72} \int _ {-\infty}^{\infty} e^{t x} H e _ {6}(x) \phi(x) d x\right)+o\left(n^{-1}\right) \cr
    & =\int _ {-\infty}^{\infty} e^{t x}\left(\phi(x)+n^{-1 / 2} \frac{\kappa _ {3}}{6} H e _ {3}(x) \phi(x)+n^{-1}\left(\frac{\kappa _ {4}}{24} H e _ {4}(x) \phi(x)+\frac{\kappa _ {3}^{2}}{72} H e _ {6}(x) \phi(x)\right)\right) d x \cr
    & =\int _ {-\infty}^{\infty} e^{t x} d\left(\Phi(x)-n^{-1 / 2} \frac{\kappa _ {3}}{6} H e _ {2}(x) \phi(x)-n^{-1}\left(\frac{\kappa _ {4}}{24} H e _ {3}(x)+\frac{\kappa _ {3}^{2}}{72} H e _ {5}(x)\right) \phi(x)\right)
    \end{aligned}
$$

where the third equality uses Theorem 5.25.4. The final line shows that this is the MGF of the distribution in brackets which is (9.11). We have shown that the MGF expansion of $Z _ {n}$ equals that of (9.11), so they are identical as claimed.

**Note (printed slip).** In the final display of the derivation, the $+ o(n^{-1})$ remainder is omitted from the last two lines; both equalities hold up to $+ o(n^{-1})$.

**Note (addendum).** Equation (9.11) describes $\kappa _ 3$ and $\kappa _ 4$ as the third and fourth cumulants of $X$, whereas for general ${\sigma \neq 1}$ the standardized mean $Z _ n = \sqrt{n}(\bar{X} _ n - \mu)/\sigma$ requires the standardized cumulants $\kappa _ 3/\sigma^3$ and $\kappa _ 4/\sigma^4$ (the cumulants of $(X-\mu)/\sigma$), which coincide with $\kappa _ 3$ and $\kappa _ 4$ only under the normalization $\sigma^2 = 1$ used in the derivation.

**Note (addendum).** Cramér's condition is $\limsup _ {\vert t\vert\to\infty}\vert 𝔼[e^{itX}]\vert \lt 1$ (at $t=0$ every characteristic function equals ${1}$), and absolute continuity is sufficient for Cramér's condition rather than necessary: for instance, a ${1}/2\text{–}{1}/2$ mixture of a point mass at ${0}$ and $\mathrm{N}(0,1)$ satisfies $\limsup _ {\vert t\vert\to\infty}\vert 𝔼[e^{itX}]\vert = 1/2 \lt 1$ without being absolutely continuous.

**Note (addendum).** Mathematical completion (standardized cumulants, Cramér's condition with lattice Bernoulli counterexample, and Esseen smoothing proof): Three essential specifications complete (9.11): (1) *Standardized cumulants for general* ${\sigma \ne 1}$: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. with $\mu = 𝔼[X _ {1}]$, $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {1}] \gt 0$, and $𝔼[X _ {1}^{4}] \lt \infty$. Line 253 calls $\kappa _ {3}, \kappa _ {4}$ the cumulants of $X$ (matching line 261 where $\sigma^{2} = 1$), whereas for general ${\sigma \gt 0}$, $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - \mu)/\sigma$ requires the *standardized* cumulants $\kappa _ {3} = 𝔼[(X _ {1} - \mu)^{3}]/\sigma^{3}$ (skewness) and $\kappa _ {4} = 𝔼[(X _ {1} - \mu)^{4}]/\sigma^{4} - 3$ (excess kurtosis) of $Y _ {i} := (X _ {i} - \mu)/\sigma$ (`Definition (2.24 cumulants)` and `Result (6.17 cumulants of the normalized sample mean)`), with $H e _ {2}(x) = x^{2} - 1$, $H e _ {3}(x) = x^{3} - 3x$, and $H e _ {5}(x) = x^{5} - 10x^{3} + 15x$ (`Definition (5.10 Hermite polynomials)`). (2) *Exact Cramér condition and lattice Bernoulli counterexample*: Because $\varphi _ {X}(0) = 1$ always, line 257's 'characteristic function of $X$ is bounded below one' means *Cramér's condition* $\limsup _ {\vert t\vert \to \infty} \vert 𝔼[e^{itX _ {1}}]\vert \lt 1$ (Hall (1992, Section 2.2)), which does *not* require $X _ {1}$ to be purely absolutely continuous — by the Riemann-Lebesgue lemma (Hall (1992, Section 2.4)), it holds whenever the law of $X _ {1}$ is nonsingular (has any nonzero absolutely continuous component, e.g., $\frac{1}{2}\delta _ {0} + \frac{1}{2}\mathrm{N}(0, 1){}$). Why does the printed MGF argument fail without Cramér's condition? First, $𝔼[X _ {1}^{4}] \lt \infty$ does not ensure $M _ {X}(t) \lt \infty$ for $t \ne 0$, so one must use $\varphi _ {Z _ {n}}(t) = [\varphi _ {Y _ {1}}(t/\sqrt{n})]^{n}$; second, even when $M _ {X}(t)$ is entire, $\text{pointwise-in-}t$ MGF/CF agreement up to $o(n^{-1})$ does *not* imply CDF agreement up to $o(n^{-1})$! Take i.i.d. symmetric Bernoulli / Rademacher $X _ {i} \in \lbrace-1, 1\rbrace$ with $ℙ[X _ {i} = \pm 1] = 1/2$ ($\mu = 0$, $\sigma = 1$, $\kappa _ {3} = 0$, $\kappa _ {4} = -2$, $M _ {X}(t) = \cosh t$ entire satisfying (9.12) for every $t \in ℝ$, but $\vert\varphi _ {X}(\pi k)\vert = \vert\cos(\pi k)\vert = 1$): for even $n = 2m$, Stirling's formula gives a jump at $x = 0$ of size $G _ {2m}(0) - G _ {2m}(0-) = ℙ[Z _ {2m} = 0] = \binom{2m}{m}2^{-2m} = \sqrt{\frac{2}{\pi n}}(1 + O(n^{-1}))$, so for *every* continuous function $H : ℝ \to ℝ$ (in particular the right-hand side $P _ {2}$ of (9.11)), $2\sup _ {x \in ℝ} \vert G _ {2m}(x) - H(x)\vert \ge \vert G _ {2m}(0) - H(0)\vert + \lim _ {\eta \downarrow 0} \vert G _ {2m}(-\eta) - H(-\eta)\vert \ge G _ {2m}(0) - G _ {2m}(0-) = \sqrt{\frac{2}{\pi n}}(1 + O(n^{-1}))$, forcing $\sup _ {x \in ℝ} \vert G _ {2m}(x) - P _ {2}(x)\vert \ge (2\pi n)^{-1/2} - O(n^{-3/2})$, an $\Omega(n^{-1/2})$ barrier that prevents even $o(n^{-1/2})$ approximation unless the oscillatory lattice sawtooth term $n^{-1/2}bR((n^{1/2}x - na)/b)\phi(x)$ ($R(u) = \lfloor u\rfloor - u + \frac{1}{2}$) of Hall (1992, Section 2.2) is added! (3) *Rigorous Esseen smoothing proof* (Bobkov, Chistyakov, and Götze (2023, Proposition 3.2.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.8.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.8.2), and Bobkov, Chistyakov, and Götze (2023, Proposition 20.2.1)): Let $P _ {2}(x) := \Phi(x) - [n^{-1/2}\frac{\kappa _ {3}}{6}He _ {2}(x) + n^{-1}(\frac{\kappa _ {4}}{24}He _ {3}(x) + \frac{\kappa _ {3}^{2}}{72}He _ {5}(x))]\phi(x)$. By part 4 of Theorem 5.25 and `Result (9.8 Gaussian Hermite transform)` at $z = i t$, $P _ {2}$ has Fourier-Stieltjes transform $g _ {4}(t) = e^{-t^{2}/2}[1 + n^{-1/2}\frac{\kappa _ {3}}{6}(it)^{3} + n^{-1}\lbrace\frac{\kappa _ {4}}{24}(it)^{4} + \frac{\kappa _ {3}^{2}}{72}(it)^{6}\rbrace]$ and $\sup _ {x} \vert P _ {2}'(x)\vert \le A \lt \infty$. Applying Esseen's smoothing inequality (Bobkov, Chistyakov, and Götze (2023, Proposition 3.2.1)) at $T _ {n} = \epsilon^{-1}n$ (${\epsilon \gt 0}$ arbitrary) gives $\sup _ {x \in ℝ} \vert G _ {n}(x) - P _ {2}(x)\vert \le \int _ {-T _ {n}}^{T _ {n}} \vert\frac{\varphi _ {Z _ {n}}(t) - g _ {4}(t)}{t}\vert\thinspace dt + \frac{2\pi^{2}A\epsilon}{n}$. On $\vert t\vert \le \delta _ {0}\sqrt{n}$ ($\delta _ {0} \gt 0$ small), the fourth-order Peano Taylor expansion $\log\varphi _ {Y _ {1}}(u) = -\frac{u^{2}}{2} + \frac{\kappa _ {3}}{6}(iu)^{3} + \frac{\kappa _ {4}}{24}(iu)^{4} + o(\vert u\vert^{4})$ under $𝔼[Y _ {1}^{4}] \lt \infty$ (sharpened to $O(\vert u\vert^{5})$ on $\vert t\vert \le c _ {0}\sqrt{n}$ when $𝔼\vert Y _ {1}\vert^{5} \lt \infty$ by Bobkov, Chistyakov, and Götze (2023, Proposition 4.8.2)) gives $\vert\varphi _ {Z _ {n}}(t) - g _ {4}(t)\vert \le \eta _ {n}(t/\sqrt{n})n^{-1}(\vert t\vert^{4} + \vert t\vert^{6})e^{-t^{2}/4}$ with Bounded Convergence yielding $\int _ {\vert t\vert \le \delta _ {0}\sqrt{n}} \vert\frac{\varphi _ {Z _ {n}}(t) - g _ {4}(t)}{t}\vert\thinspace dt = o(n^{-1})$ (and $O(n^{-3/2})$ under $𝔼\vert Y _ {1}\vert^{5} \lt \infty$ at $T _ {n} = n^{3/2}$). On $\delta _ {0}\sqrt{n} \lt \vert t\vert \le \epsilon^{-1}n$, Cramér's condition implies $\rho := \sup _ {\vert u\vert \ge \delta _ {0}} \vert\varphi _ {Y _ {1}}(u)\vert \lt 1$, so $\vert\varphi _ {Z _ {n}}(t)\vert = \vert\varphi _ {Y _ {1}}(t/\sqrt{n})\vert^{n} \le \rho^{n}$ and $\int _ {\delta _ {0}\sqrt{n} \lt \vert t\vert \le \epsilon^{-1}n} \frac{\vert\varphi _ {Z _ {n}}(t)\vert + \vert g _ {4}(t)\vert}{\vert t\vert}\thinspace dt \le 2\rho^{n}\log(\frac{\sqrt{n}}{\epsilon\delta _ {0}}) + O(e^{-\delta _ {0}^{2}n/4}) = o(n^{-1})$; letting ${\epsilon \downarrow 0}$ proves $\sup _ {x \in ℝ} \vert G _ {n}(x) - P _ {2}(x)\vert = o(n^{-1})$.

**Note.** The MGF derivation starts on folio 184, continues on folio 185 and ends immediately before Section 9.9. Section 2.24 supplies the cumulant generating function and Section 5.10 supplies the Hermite polynomials. Footnotes 2 and 3 on folio 184 define even and odd functions. Section 9.8 Edgeworth Expansion for the Sample Mean. Source passage: Ch_09/Ch_09.md, lines 245-245, 247-253, 257-259; proof lines 261-303; manuscript p. 184.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/EdgeworthSampleMean.lean#L1944-L2111). Also: [`result_9_8_edgeworth_expansion_sample_mean_centralMoment`](../../../lean/Hansen_PSE/Ch09/EdgeworthSampleMean.lean#L2113-L2142), [`result_9_8_edgeworth_expansion_sample_mean_cgf`](../../../lean/Hansen_PSE/Ch09/EdgeworthSampleMean.lean#L2144-L2175)

---

### Definition (9.8 even and odd functions)

**Depends on:** none

**Statement.**
${ }^{2}$ A function $f(x)$ is **even** if $f(-x)=f(x)$.

${ }^{3}$ A function $f(x)$ is **odd** if $f(-x)=-f(x)$.

**Note.** These are footnotes 2 and 3 to Section 9.8 on folio 184. Section 9.9 uses both identities in the two-sided t-ratio calculation. Section 9.11 Technical Proofs. Source passage: Ch_09/Ch_09.md, lines 649-649, 651-651; manuscript p. 184.

---

### Result (9.8 Gaussian Hermite transform)

**Depends on:** Theorem 5.25, Definition (5.10 Hermite polynomials)

**Regime.** Standard normal density and the Hermite polynomials of nonnegative integer order.

**Delivers.** Integral identity relating the Gaussian MGF times a power of its argument to a Hermite-weighted integral.

**Statement.**
This implies that for any $j \geq 0$,

$$
    \exp \left(t^{2} / 2\right) t^{j}=\int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
$$

**Proof.**
By the formula for the normal MGF, the fact $H e _ {0}(x)=1$, and repeated integration by parts applying Theorem 5.25.4, we find

$$
    \begin{aligned}
    \exp \left(t^{2} / 2\right) & =\int _ {-\infty}^{\infty} e^{t x} \phi(x) d x \cr
    & =\int _ {-\infty}^{\infty} e^{t x} H e _ {0}(x) \phi(x) d x \cr
    & =t^{-1} \int _ {-\infty}^{\infty} e^{t x} H e _ {1}(x) \phi(x) d x \cr
    & =t^{-2} \int _ {-\infty}^{\infty} e^{t x} H e _ {2}(x) \phi(x) d x \cr
    & \vdots \cr
    & =t^{-j} \int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Note that lines 276 and 303 write '5.25.4' for part 4 of Theorem 5.25, and dividing by $t^{-1}, \dots, t^{-j}$ in lines 281-284 requires $t \ne 0$ when $j \ge 1$ (using $0^{0} = 1$ at $j = 0$). A division-free proof valid for *every* complex $z \in ℂ$ (including $z = 0$ and pure-imaginary $z = i s$ needed for characteristic-function Edgeworth inversion in Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1) and Hall (1992, Section 2.2)) proceeds by induction on $j \ge 0$: for $j = 0$, completing the square gives $\int _ {-\infty}^{\infty} e^{zx}\phi(x)\thinspace dx = e^{z^{2}/2}$ (Theorem 5.1, Theorem 5.3, and analytic continuation); assuming the identity for $j$, part 4 of Theorem 5.25 gives $He _ {j+1}(x)\phi(x) = -\frac{d}{dx}(He _ {j}(x)\phi(x))$, and integration by parts (Theorem A.21) on $[-M, M]$ yields $\int _ {-M}^{M} e^{zx}He _ {j+1}(x)\phi(x)\thinspace dx = -[e^{zx}He _ {j}(x)\phi(x)] _ {-M}^{M} + z\int _ {-M}^{M} e^{zx}He _ {j}(x)\phi(x)\thinspace dx$. Because $\vert e^{zx}He _ {j}(x)\phi(x)\vert \le C _ {j,z}(1 + \vert x\vert^{j})e^{\vert z\vert\thinspace\vert x\vert - x^{2}/2}$ is integrable on $ℝ$ and vanishes as $\vert x\vert \to \infty$, letting $M \to \infty$ via Theorem A.26 eliminates the boundary terms and gives $\int _ {-\infty}^{\infty} e^{zx}He _ {j+1}(x)\phi(x)\thinspace dx = z(z^{j}e^{z^{2}/2}) = z^{j+1}e^{z^{2}/2}$ — and at $z = i s$ ($s \in ℝ$), $\int _ {-\infty}^{\infty} e^{isx}\thinspace d[-He _ {j}(x)\phi(x)] = (is)^{j+1}e^{-s^{2}/2}$.

**Note.** The chain of integrations by parts directly precedes the identity. The proof uses the standard normal MGF and the Hermite polynomials of Section 5.10. Section 9.8 Edgeworth Expansion for the Sample Mean. Source passage: Ch_09/Ch_09.md, lines 287-290; proof lines 276-286; manuscript p. 185.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L75-L135). Also: [`result_9_8_gaussian_hermite_transform_integrable`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L137-L179), [`result_9_8_gaussian_hermite_transform_complex`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L181-L241)

---

[Previous part](part_02.md) · [Next part](part_04.md)
