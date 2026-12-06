[Probability and Statistics: records](../README.md) / [`ch07`](../ch07.md) / part 2 of 2

### Theorem 7.8

**Depends on:** Theorem 7.6, Theorem 7.7

**Regime.** i.i.d. observations, integrable norm of the moment function, transformation continuous at its expectation.

**Delivers.** Consistency of the plug-in estimator for a continuous function of population moments.

**Statement.**
**Theorem 7.8** If $X _ {i}$ are i.i.d., $𝔼\Vert g(X)\Vert\lt\infty$, and $h(u)$ is continuous at $u=\theta=𝔼[g(X)]$. Then for $\widehat{\theta}=$ $\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right), \widehat{\beta}=h(\widehat{\theta}) \xrightarrow[p]{ } \beta=h(\theta)$ as $n \rightarrow \infty$.

**Proof.**
Consider the plug-in estimator $\widehat{\beta}=h(\widehat{\theta})$ of the parameter $\beta=h(\theta)$ when $h(\cdot)$ is continuous. Under the conditions of Theorem 7.6, $\widehat{\theta} \xrightarrow[p]{ } \theta$. Applying the CMT, $\widehat{\beta}=h(\widehat{\theta}) \xrightarrow[p]{ } h(\theta)=\beta$.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. random elements in a measurable space $(𝒳, 𝒜)$ with generic copy $X \stackrel{d}{=} X _ {1}$, $g : 𝒳 \to ℝ^{m}$ ($m \ge 1$) is $(𝒜, ℬ(ℝ^{m}))$-measurable with $𝔼\Vert g(X)\Vert \lt \infty$, and $h : D \to ℝ^{\ell}$ (${\ell \ge 1}$, $D \subseteq ℝ^{m}$ Borel, extended Borel-measurably to $ℝ^{m}$ if $ℙ[\widehat{\theta} \notin D] \gt 0$ at finite $n$) is Borel-measurable and continuous at $\theta = 𝔼[g(X)] \in D$ (with $\theta \in \mathop{\mathrm{int}}\nolimits(D)$ unless $ℙ[\widehat{\theta} \in D] = 1$ for all $n$). Measurability of $g$ ensures $(g(X _ {i})) _ {i \ge 1}$ are i.i.d. in $ℝ^{m}$, so `Theorem 7.6` yields $\widehat{\theta} \xrightarrow{p} \theta$ and `Theorem 7.7` yields $\widehat{\beta} = h(\widehat{\theta}) \xrightarrow{p} h(\theta) = \beta$ (companion smooth-function plug-in theorem `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)` and `hansen_2022_econometrics :: Theorem 6.9`, whose canonical application with matrix inversion is OLS consistency `hansen_2022_econometrics :: Theorem 7.1`; Davidson (1994, Example 18.11)).

**Note.** The paragraph immediately before the theorem applies the vector WLLN and then the CMT. Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 312-312; proof lines 310-310; manuscript p. 157.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L528-L544)

---

### Theorem 7.9

**Depends on:** Definition 6.7

**Regime.** Random sample of fixed size, class of distributions with a finite first absolute moment, positive threshold.

**Delivers.** Supremum of the deviation probability equals one at every fixed sample size.

**Statement.**
**Theorem 7.9** Let $ℱ$ denote the set of distributions for which $𝔼\vert X\vert\lt\infty$. Then for any sample size $n$ and any ${\epsilon\gt0}$

$$
    \sup _ {F \in \Im} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right]=1 . \qquad (7.2)
$$

**Proof.**
For any $p \in(0,1)$ define the two-point distribution

$$
    X=\left\lbrace\begin{array}{ccc}
    1 & \text { with probability } & 1-p \cr
    \frac{p-1}{p} & \text { with probability } & p .
    \end{array}\right.
$$

This random variable satisfies $𝔼\vert X\vert=2(1-p)\lt\infty$ so $F \in \Im$. It also satisfies $𝔼[X]=0$.

The probability that the entire sample consists of all 1's is $(1-p)^{n}$. When this occurs $\bar{X} _ {n}=1$. This means that for ${\epsilon\lt1}$

$$
    ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\epsilon\right] \geq ℙ\left[\bar{X} _ {n}=1\right]=(1-p)^{n} .
$$

Thus

$$
    \sup _ {F \in \Im} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \geq \sup _ {0\lt p\lt1} ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\epsilon\right] \geq \sup _ {0\lt p\lt1}(1-p)^{n}=1 .
$$

The first inequality is the statement that $\Im$ is larger than the class of two-point distriubtions. This demonstrates (7.2).

**Note (printed slip).** The statement introduces the class of distributions as a script F; the supremum and the proof print it as ℑ. Both denote the same class.

**Note (addendum).** Mathematical completion (valid proof of Theorem 7.9 for all ${\epsilon \gt 0}$): Under each $F \in ℱ = \lbrace F \text{ on } ℝ : 𝔼 _ {F}\vert X\vert \lt \infty\rbrace$, let $(X _ {1}, \dots, X _ {n}) \stackrel{\text{i.i.d.}}{\sim} F$ ($n \ge 1$; cf. `hansen_2022_econometrics :: Definition 6.3`). The printed proof only establishes (7.2) for ${0 \lt \epsilon \lt 1}$, because for ${\epsilon \ge 1}$ the event $\lbrace\bar{X} _ {n} = 1\rbrace$ does not imply $\lbrace\vert\bar{X} _ {n}\vert \gt \epsilon\rbrace$ (indeed, for the unscaled family in the text, $ℙ[\vert\bar{X} _ {n}\vert \gt 2] \le 1 - (1 - p)^{n} \to 0$ as $p \downarrow 0$). To cover every ${\epsilon \gt 0}$ and $n \ge 1$, rescale the two-point family by ${2\epsilon}$: for each $p \in (0, 1)$, let $F _ {p, \epsilon}$ assign probability ${1} - p$ to ${2\epsilon}$ and probability $p$ to $-2\epsilon(1 - p) / p$. Then $𝔼 _ {F _ {p,\epsilon}}[X] = 0$ and $𝔼 _ {F _ {p,\epsilon}}\vert X\vert = 4\epsilon(1 - p) \lt \infty$, so $F _ {p,\epsilon} \in ℱ$; since $\lbrace\forall i \le n,\thinspace X _ {i} = 2\epsilon\rbrace \subseteq \lbrace\bar{X} _ {n} = 2\epsilon\rbrace \subseteq \lbrace\vert\bar{X} _ {n} - 𝔼 _ {F _ {p,\epsilon}}[X]\vert \gt \epsilon\rbrace$ (${2\epsilon \gt \epsilon \gt 0}$), $1 \ge \sup _ {F \in ℱ} ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon] \ge \sup _ {0 \lt p \lt 1} (1 - p)^{n} = \lim _ {p \downarrow 0} (1 - p)^{n} = 1$. In fact, the supremum ${1}$ is *attained* (substantiating the prose claim preceding the proof): choosing any fixed $p \in (0, \frac{1}{2n})$, if $k = 0$ draws equal $-2\epsilon(1 - p) / p$ then $\bar{X} _ {n} = 2\epsilon \gt \epsilon$, while if $1 \le k \le n$ draws equal $-2\epsilon(1 - p) / p$ then $n\bar{X} _ {n} \le 2(n - 1)\epsilon - 2\epsilon(1 - p) / p = 2\epsilon(n - p^{-1}) \lt -2n\epsilon$, so $\bar{X} _ {n} \lt -2\epsilon \lt -\epsilon$ and hence $ℙ _ {F _ {p,\epsilon}}[\vert\bar{X} _ {n} - 𝔼 _ {F _ {p,\epsilon}}[X]\vert \gt \epsilon] = 1$ identically.

**Note.** Section 7.12 Uniformity Over Distributions. Source passage: Ch_07/Ch_07.md, lines 338-342; proof lines 348-371; manuscript p. 158.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L20-L108). Also: [`theorem_7_9_finiteVariance`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L355-L441), [`theorem_7_9_iSup`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L110-L122)

---

### Theorem 7.10

**Depends on:** Theorem 7.1, Theorem 6.3

**Regime.** Random sample, common finite variance bound across the class, positive threshold.

**Delivers.** Uniform convergence in probability of the sample mean over the bounded-variance class.

**Statement.**
**Theorem 7.10** Let $ℱ _ {2}$ denote the set of distributions which satisfy $\mathop{\mathrm{var}}\nolimits[X] \leq B$ for some $B\lt\infty$. Then for all ${\epsilon\gt0}$, as $n \rightarrow \infty$

$$
    \sup _ {F \in \Im _ {2}} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \rightarrow 0.
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.**
The restriction $\mathop{\mathrm{var}}\nolimits[X] \leq B$ means that for all $F \in \Im _ {2}$,

$$
    \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\frac{1}{n} \mathop{\mathrm{var}}\nolimits[X] \leq \frac{1}{n} B . \qquad (7.3)
$$

By an application of Chebyshev's inequality (7.1) and then (7.3)

$$
    ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \leq \frac{\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]}{\epsilon^{2}} \leq \frac{B}{\epsilon^{2} n} .
$$

The right-hand-side does not depend on the distribution, only on the bound $B$. Thus

$$
    \sup _ {F \in \Im _ {2}} ℙ\left[\left\vert\bar{X} _ {n}-𝔼[X]\right\vert\gt\epsilon\right] \leq \frac{B}{\epsilon^{2} n} \rightarrow 0
$$

as $n \rightarrow \infty$.

**Note (printed slip).** The statement introduces the bounded-variance class as a script F with subscript 2; the supremum and the proof print it as ℑ with subscript 2. Both denote the same class.

**Note (printed slip).** The proof cites “Chebyshev's inequality (7.1)”. Chebyshev's inequality is Theorem 7.1; equation (7.1) is the definition of convergence in probability.

**Note (addendum).** Mathematical completion: The bound $B \in [0, \infty)$ must be fixed prior to forming the class $ℱ _ {2} = ℱ _ {2}(B) = \lbrace F \text{ on } ℝ : 𝔼 _ {F}[X^{2}] \lt \infty \text{ and } \mathop{\mathrm{var}}\nolimits _ {F}[X] \le B\rbrace$ (if 'for some $B \lt \infty$' were existential inside the set comprehension, $\bigcup _ {B \lt \infty} ℱ _ {2}(B)$ would equal the class of all finite-variance laws, over which the supremum is still ${1}$ since $F _ {p,\epsilon}$ in `Theorem 7.9` has finite variance). For fixed $B \ge 0$, $ℱ _ {2}(B)$ is non-empty (containing point masses), and for each $F \in ℱ _ {2}(B)$ with $(X _ {1}, \dots, X _ {n}) \stackrel{\text{i.i.d.}}{\sim} F$ and ${\epsilon \gt 0}$, $\lbrace\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon\rbrace \subseteq \lbrace\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \ge \epsilon\rbrace$ together with `Theorem 6.3` and `Theorem 7.1` yields $0 \le \sup _ {F \in ℱ _ {2}(B)} ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon] \le B / (\epsilon^{2} n) \to 0$ as $n \to \infty$. More generally, for any fixed $r \in (1, 2]$ and $B \ge 0$, uniform WLLN holds over $\lbrace F : 𝔼 _ {F}\vert X - 𝔼 _ {F}[X]\vert^{r} \le B\rbrace$ because the von Bahr–Esseen inequality (`hansen_2022_econometrics :: Result (Bahr-Esseen Inequality B.42)`; Davidson (1994, Theorem 15.17)) and `Theorem 7.3` give $ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon] \le \epsilon^{-r}𝔼 _ {F}\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert^{r} \le 2 B \epsilon^{-r} n^{1 - r} \to 0$.

**Note.** Section 7.12 Uniformity Over Distributions. Source passage: Ch_07/Ch_07.md, lines 377-381; proof lines 383-401; manuscript p. 158.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L228-L241). Also: [`theorem_7_10_finiteVarianceClass_iSup_eq_one`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L443-L455), [`theorem_7_10_bound`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L196-L206), [`theorem_7_10_tendsto`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L208-L226)

---

### Theorem 7.11

**Depends on:** Definition 7.1

**Regime.** Random sample, finite population variance, observations rescaled by the population standard deviation.

**Delivers.** Uniform convergence in probability of the rescaled sample mean to its expectation.

**Statement.**
**Theorem 7.11** Let $ℱ _ {\ast}$ denote the set of distributions for which $\sigma^{2}\lt\infty$. Define $X _ {i}^{\ast}=X _ {i} / \sigma$ and $\bar{X} _ {n}^{\ast}=$ $n^{-1} \sum _ {i=1}^{n} X _ {i}^{\ast}$. Then for all ${\epsilon\gt0}$, as $n \rightarrow \infty$

$$
    \sup _ {F \in \Im _ {\ast}} ℙ\left[\left\vert\bar{X} _ {n}^{\ast}-𝔼\left[X^{\ast}\right]\right\vert\gt\epsilon\right] \rightarrow 0 .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The statement introduces the class as a script F with subscript ∗; the supremum prints it as ℑ with subscript ∗. Both denote the same class.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 7.11): To prevent division by zero in $X _ {i}^{\ast} = X _ {i} / \sigma$ at degenerate point-mass distributions ($\sigma = 0$), restrict the class to non-degenerate finite-variance laws $ℱ _ {\ast} = \lbrace F \text{ on } ℝ : 0 \lt \sigma _ {F}^{2} := \mathop{\mathrm{var}}\nolimits _ {F}[X] \lt \infty\rbrace$ (which is non-empty, e.g. $\mathrm{N}(0, 1) \in ℱ _ {\ast}$, and under which $𝔼 _ {F}[X^{2}] \lt \infty$, $𝔼 _ {F}\vert X\vert \lt \infty$, and $\sigma = \sigma _ {F} = \sqrt{\sigma _ {F}^{2}} \gt 0$). Under each $F \in ℱ _ {\ast}$ and i.i.d. sampling $(X _ {1}, \dots, X _ {n}) \sim F^{\otimes n}$, the rescaled variables $X _ {i}^{\ast} = X _ {i} / \sigma _ {F}$ are i.i.d. with expectation $𝔼 _ {F}[X^{\ast}] = 𝔼 _ {F}[X] / \sigma _ {F}$ and unit variance $\mathop{\mathrm{var}}\nolimits _ {F}[X^{\ast}] = \sigma _ {F}^{-2}\mathop{\mathrm{var}}\nolimits _ {F}[X] = 1$, so the law of $X _ {i}^{\ast}$ belongs to $ℱ _ {2}(1)$ in `Theorem 7.10` with $B = 1$. Hence for every ${\epsilon \gt 0}$ and $n \ge 1$, `Theorem 6.3` and `Theorem 7.1` give $0 \le ℙ _ {F}[\vert\bar{X} _ {n}^{\ast} - 𝔼 _ {F}[X^{\ast}]\vert \gt \epsilon] \le ℙ _ {F}[\vert\bar{X} _ {n}^{\ast} - 𝔼 _ {F}[X^{\ast}]\vert \ge \epsilon] \le \mathop{\mathrm{var}}\nolimits _ {F}[\bar{X} _ {n}^{\ast}] / \epsilon^{2} = (\epsilon^{2} n)^{-1}$; taking the supremum over $F \in ℱ _ {\ast}$ yields $0 \le \sup _ {F \in ℱ _ {\ast}} ℙ _ {F}[\vert\bar{X} _ {n}^{\ast} - 𝔼 _ {F}[X^{\ast}]\vert \gt \epsilon] \le (\epsilon^{2} n)^{-1} \to 0$ as $n \to \infty$ (written without division as $ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon\sigma _ {F}] \le (\epsilon^{2} n)^{-1}$, the uniform bound also holds at $\sigma _ {F} = 0$).

**Note.** Section 7.12 Uniformity Over Distributions. Source passage: Ch_07/Ch_07.md, lines 407-411; manuscript p. 159.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L316-L329). Also: [`theorem_7_11_bound`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L256-L294), [`theorem_7_11_tendsto`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L296-L314), [`theorem_7_11_rescaled`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L331-L353)

---

### Definition (7.13 almost sure event)

**Depends on:** none

**Statement.**
(In probability theory the term "almost sure" means "with probability equal to one". An event which is random but occurs with probability equal to one is said to be **almost sure**.)

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 416-416; manuscript p. 159.

---

### Definition 7.5

**Depends on:** Definition 7.1, Definition (7.13 almost sure event)

**Statement.**
**Definition 7.5** A sequence of random variables $Z _ {n} \in ℝ$ **converges almost surely** to $c$ as $n \rightarrow \infty$, denoted $Z _ {n} \underset{\rule{0pt}{1.6ex}a.s.}{\longrightarrow} c$, if

$$
    ℙ\left[\lim _ {n \rightarrow \infty} Z _ {n}=c\right]=1 . \qquad (7.4)
$$

**Note (addendum).** Mathematical completion: Unlike `Definition 7.2`, almost sure convergence requires all $(Z _ {n}) _ {n \ge 1}$ to be Borel-measurable real random variables defined on a single common probability space $(\Omega, ℱ, ℙ)$ (`∀ᵐ ω ∂ℙ, Filter.Tendsto (fun n => Z n ω) Filter.atTop (nhds c)` under `MeasureTheory.ae` in `Mathlib`; Bass (2024, Definition 10.1)). The convergence set in (7.4) is guaranteed to belong to $ℱ$ because rational/reciprocal thresholds $\delta = 1 / k$ ($k \in ℕ _ {\gt0}$) represent it as a countable intersection-union-intersection of measurable events: $\lbrace\omega \in \Omega : \lim _ {n \to \infty} Z _ {n}(\omega) = c\rbrace = \bigcap _ {k=1}^{\infty} \bigcup _ {m=1}^{\infty} \bigcap _ {n=m}^{\infty} \lbrace\omega \in \Omega : \vert Z _ {n}(\omega) - c\vert \le 1 / k\rbrace \in ℱ$. By continuity of probability from above, (7.4) is equivalent to the tail-supremum condition $\lim _ {m \to \infty} ℙ[\sup _ {n \ge m} \vert Z _ {n} - c\vert \gt \epsilon] = 0$ for every ${\epsilon \gt 0}$ (Davidson (1994, Theorem 18.3)), and extends to random or vector limits via $ℙ[\lim _ {n \to \infty} \Vert Z _ {n} - Z\Vert = 0] = 1$ (Davidson (1994, Lemma 18.7)).

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 418-422; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Result (7.13 almost sure convergence implies convergence in probability)

**Depends on:** Definition 7.2, Definition 7.5

**Regime.** Sequence converging almost surely to a constant, no moment condition.

**Delivers.** Convergence in probability to the same constant.

**Statement.**
Almost sure convergence is stronger than convergence in probability in the sense that $Z _ {n} \underset{\rule{0pt}{1.6ex}a . s .}{\longrightarrow} c$ implies $Z _ {n} \xrightarrow[p]{ } c$.

**Referenced equations:**

$$
    ℙ\left[\lim _ {n \rightarrow \infty} Z _ {n}=c\right]=1 . \qquad (7.4)
$$

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.**
The convergence (7.4) is stronger than (7.1) because it computes the probability of a limit rather than the limit of a probability.

**Note (addendum).** Mathematical completion (omitted proof and Riesz subsequence converse): Let $(Z _ {n}) _ {n \ge 1}$ and $Z$ ($Z \equiv c$ in the stated constant case) be Borel-measurable real random variables on $(\Omega, ℱ, ℙ)$ (Bass (2024, Proposition 10.2); Davidson (1994, Theorem 18.5); van der Vaart (1998, Theorem 2.7)). (1) $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z \implies Z _ {n} \xrightarrow{p} Z$: Suppose $ℙ(E) = 1$ where $E = \lbrace\omega \in \Omega : \lim _ {n \to \infty} Z _ {n}(\omega) = Z(\omega)\rbrace \in ℱ$. Fix ${\delta \gt 0}$ and set $A _ {m,\delta} = \bigcup _ {n=m}^{\infty} \lbrace\vert Z _ {n} - Z\vert \gt \delta\rbrace \in ℱ$ ($m \ge 1$). Then $A _ {m+1,\delta} \subseteq A _ {m,\delta}$ and $\bigcap _ {m=1}^{\infty} A _ {m,\delta} = \lbrace\vert Z _ {n} - Z\vert \gt \delta \text{ i.o.}\rbrace \subseteq E^{c}$, so $ℙ(\bigcap _ {m=1}^{\infty} A _ {m,\delta}) = 0$; continuity of probability from above (requiring $ℙ(\Omega) = 1 \lt \infty$; cf. Bass (2024, Example 10.3) where $f _ {n} = \mathbb{1} _ {[n, n+1]}$ on $(ℝ, \lambda)$ converges to ${0}$ everywhere while $\lambda(\vert f _ {n}\vert \gt 1/2) = 1$) gives $0 \le ℙ[\vert Z _ {m} - Z\vert \gt \delta] \le ℙ(A _ {m,\delta}) \to 0$, proving $Z _ {n} \xrightarrow{p} Z$ by `Result (7.3 upper-tail criterion for convergence in probability)`. (2) *Failure of full converse*: For mutually independent $Z _ {n} \sim \mathop{\mathrm{Bernoulli}}\nolimits(1 / n)$ (or the typewriter intervals of Bass (2024, Example 10.7)), $Z _ {n} \xrightarrow{p} 0$, whereas $\sum _ {n=1}^{\infty} ℙ[Z _ {n} = 1] = \infty$ implies $ℙ[Z _ {n} = 1 \text{ i.o.}] = 1$ by the second Borel–Cantelli lemma (Bass (2024, Lemma 21.9); Davidson (1994, Lemma 18.2)), so $Z _ {n}$ diverges a.s. (3) *Riesz subsequence characterization* (Bass (2024, Proposition 10.2); Davidson (1994, Theorem 18.6)): $Z _ {n} \xrightarrow{p} Z$ holds *if and only if* every subsequence $(Z _ {n _ {k}}) _ {k \ge 1}$ admits a further subsequence $(Z _ {n _ {k(j)}}) _ {j \ge 1}$ with $Z _ {n _ {k(j)}} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$. Indeed, if $Z _ {n} \xrightarrow{p} Z$ and $(Z _ {n _ {k}})$ is given, pick $k(1) \lt k(2) \lt \cdots$ so $ℙ[\vert Z _ {n _ {k(j)}} - Z\vert \gt 1/j] \lt 2^{-j}$; since $\sum _ {j=1}^{\infty} 2^{-j} = 1 \lt \infty$, the first Borel–Cantelli lemma (Bass (2024, Lemma 21.9)) gives $ℙ[\vert Z _ {n _ {k(j)}} - Z\vert \gt 1/j \text{ i.o.}] = 0$, hence $Z _ {n _ {k(j)}} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$. Conversely, if $Z _ {n} \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} Z$, there exist ${\delta, \eta \gt 0}$ and $n _ {1} \lt n _ {2} \lt \cdots$ with $ℙ[\vert Z _ {n _ {k}} - Z\vert \gt \delta] \ge \eta$ for all $k$, so no further subsequence of $(Z _ {n _ {k}})$ can converge to $Z$ in probability, nor therefore almost surely by (1).

**Note.** The preceding sentence contrasts the two probability statements. The chapter gives no further derivation. Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 425-425; proof lines 424-424; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L459-L468). Also: [`result_7_13_almost_sure_convergence_implies_random`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L470-L479)

---

### Theorem 7.12

**Depends on:** Definition 7.5, Theorem 7.13, Theorem A.6, Theorem A.2

**Regime.** i.i.d. observations with a finite first absolute moment. The printed proof additionally assumes a finite second moment.

**Delivers.** Almost sure convergence of the sample mean to the population expectation.

**Statement.**
**Theorem 7.12 Strong Law of Large Numbers (SLLN)**. If $X _ {i}$ are independent and identically distributed and $𝔼\vert X\vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \underset{a . s .}{\longrightarrow} 𝔼[X] .
$$

**Proof.**
Without loss of generality assume $𝔼[X]=0$. We will use the algebraic fact

$$
    \sum _ {i=m+1}^{\infty} i^{-2} \leq \frac{1}{m} \qquad (7.12)
$$

which can be deduced by noting that $\sum _ {i=m+1}^{\infty} i^{-2}$ is the sum of the unit width rectangles under the curve $x^{-2}$ from $m$ to infinity whose summed area is less than the integral.

Define $S _ {n}=\sum _ {i=1}^{n} i^{-1} X _ {i}$. By the Kronecker Lemma (Theorem A.6) if $S _ {n}$ converges then $\lim _ {n \rightarrow \infty} \bar{X} _ {n}=0$. The Cauchy criterion (Theorem A.2) states that $S _ {n}$ converges if for all ${\epsilon\gt0}$

$$
    \inf _ {m} \sup _ {j\gt m}\left\vert S _ {j}-S _ {m}\right\vert \leq \epsilon .
$$

Let $A _ {\epsilon}$ be this event. Its complement is

$$
    A _ {\epsilon}^{c}=\bigcap _ {m=1}^{\infty}\left\lbrace\sup _ {j\gt m}\left\vert\sum _ {i=m+1}^{j} \frac{1}{i} X _ {i}\right\vert\gt\epsilon\right\rbrace .
$$

This has probability

$$
    ℙ\left[A _ {\epsilon}^{c}\right] \leq \lim _ {m \rightarrow \infty} ℙ\left[\sup _ {j\gt m}\left\vert\sum _ {i=m+1}^{j} \frac{1}{i} X _ {i}\right\vert\gt\epsilon\right] \leq \lim _ {m \rightarrow \infty} \frac{1}{\epsilon^{2}} \sum _ {i=m+1}^{\infty} \frac{1}{i^{2}} 𝔼\left[X^{2}\right] \leq \lim _ {m \rightarrow \infty} \frac{𝔼\left[X^{2}\right]}{\epsilon^{2}} \frac{1}{m}=0 .
$$

The second inequality is Kolmogorov's (Theorem 7.13) and the following is (7.12). Hence for all ${\epsilon\gt0}$, $ℙ\left[A _ {\epsilon}^{c}\right]=0$ and $ℙ\left[A _ {\epsilon}\right]=1$. Hence with probability one $S _ {n}$ converges.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 7.12 under $𝔼\vert X\vert \lt \infty$ and converse): In the printed $𝔼[X^{2}] \lt \infty$ proof, two measure-theoretic steps complete lines 563–566: (i) passing from $\max _ {m+1 \le j \le N} \vert\sum _ {i=m+1}^{j} i^{-1}X _ {i}\vert$ in `Theorem 7.13` to $\sup _ {j \gt m} \vert\sum _ {i=m+1}^{j} i^{-1}X _ {i}\vert$ uses continuity of probability from below as $N \to \infty$, and (ii) passing from $ℙ[A _ {\epsilon}] = 1$ (${\epsilon \gt 0}$) to $ℙ[S _ {n} \text{ converges}] = 1$ intersects over $\epsilon _ {k} = 1 / k$ ($k \in ℕ _ {\gt0}$) via `Theorem A.2` (Davidson (1994, Corollary 20.2)), establishing Kolmogorov's criterion that $\sum _ {i=1}^{\infty} Y _ {i}$ converges a.s. for any mutually independent mean-zero $(Y _ {i}) _ {i \ge 1}$ with $\sum _ {i=1}^{\infty} 𝔼[Y _ {i}^{2}] \lt \infty$. *Complete proof under* $𝔼\vert X _ {1}\vert \lt \infty$ (Bass (2024, Theorem 21.16); stationary ergodic extension `hansen_2022_econometrics :: Theorem 14.4` and `hansen_2022_econometrics :: Theorem 14.9`): let $\mu = 𝔼[X _ {1}]$ and truncate $\widetilde{X} _ {i} = X _ {i}\mathbb{1}\lbrace\vert X _ {i}\vert \le i\rbrace$ ($i \ge 1$). First (Bass (2024, Lemma 21.14); Davidson (1994, Theorem 20.3)), Tonelli's theorem gives $\sum _ {i=1}^{\infty} ℙ[X _ {i} \ne \widetilde{X} _ {i}] = \sum _ {i=1}^{\infty} ℙ[\vert X _ {1}\vert \gt i] = \sum _ {k=1}^{\infty} k\thinspace ℙ[k \lt \vert X _ {1}\vert \le k + 1] \le 𝔼\vert X _ {1}\vert \lt \infty$, so the first Borel–Cantelli lemma (Bass (2024, Lemma 21.9)) implies $X _ {i} = \widetilde{X} _ {i}$ eventually a.s. and $n^{-1}\sum _ {i=1}^{n}(X _ {i} - \widetilde{X} _ {i}) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$. Second (Bass (2024, Lemma 21.15)), setting $B _ {1} = \lbrace\vert X _ {1}\vert \le 1\rbrace$ and $B _ {k} = \lbrace k - 1 \lt \vert X _ {1}\vert \le k\rbrace$ ($k \ge 2$), $X _ {1}^{2} \le k\vert X _ {1}\vert$ on $B _ {k}$ and (7.12) gives $\sum _ {i=k}^{\infty} i^{-2} \le 2 / k$ for all $k \ge 1$ ($1 + \sum _ {i=2}^{\infty} i^{-2} \le 2$ at $k = 1$; $\sum _ {i=k}^{\infty} i^{-2} \le (k - 1)^{-1} \le 2 / k$ for $k \ge 2$), so Tonelli's theorem yields $\sum _ {i=1}^{\infty} i^{-2}\mathop{\mathrm{var}}\nolimits[\widetilde{X} _ {i}] \le \sum _ {i=1}^{\infty} i^{-2}\sum _ {k=1}^{i} 𝔼[X _ {1}^{2}\mathbb{1} _ {B _ {k}}] = \sum _ {k=1}^{\infty} 𝔼[X _ {1}^{2}\mathbb{1} _ {B _ {k}}]\sum _ {i=k}^{\infty} i^{-2} \le \sum _ {k=1}^{\infty} k\thinspace 𝔼[\vert X _ {1}\vert\mathbb{1} _ {B _ {k}}] (2 / k) = 2𝔼\vert X _ {1}\vert \lt \infty$. By Kolmogorov's convergence criterion (`Theorem 7.13`; `hansen_2022_econometrics :: Result (Kolmogorov's Inequality B.51)`), $\sum _ {i=1}^{n} i^{-1}(\widetilde{X} _ {i} - 𝔼[\widetilde{X} _ {i}])$ converges a.s., and Kronecker's Lemma (`Theorem A.6`) gives $n^{-1}\sum _ {i=1}^{n}(\widetilde{X} _ {i} - 𝔼[\widetilde{X} _ {i}]) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$. Third, `Theorem A.26` gives $𝔼[\widetilde{X} _ {i}] \to \mu$, so `Theorem A.4` (Davidson (1994, Theorem 2.26)) gives $n^{-1}\sum _ {i=1}^{n} 𝔼[\widetilde{X} _ {i}] \to \mu$, proving $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} \mu$. *Converse*: if i.i.d. $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} c \in ℝ$, then $n^{-1}X _ {n} = \bar{X} _ {n} - \frac{n-1}{n}\bar{X} _ {n-1} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$, so $ℙ[\vert X _ {n}\vert \ge n \text{ i.o.}] = 0$; by mutual independence and Bass (2024, Lemma 21.9) part (2), $\sum _ {n=1}^{\infty} ℙ[\vert X _ {1}\vert \ge n] \lt \infty$, whence $𝔼\vert X _ {1}\vert = \int _ {0}^{\infty} ℙ[\vert X _ {1}\vert \gt x]\thinspace dx \le 1 + \sum _ {n=1}^{\infty} ℙ[\vert X _ {1}\vert \ge n] \lt \infty$ by Bass (2024, Proposition 21.4).

**Note.** Section 7.13 explicitly strengthens the moment condition for this proof and refers to Ash or Billingsley for the complete argument. Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 431-435; proof lines 540-566; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L481-L490)

---

### Theorem 7.13

**Depends on:** none

**Regime.** Independent mean-zero variables with finite second moments and positive threshold.

**Delivers.** Maximal probability bound for partial sums by the sum of second moments.

**Statement.**
**Theorem 7.13 Kolmogorov's Inequality**. If $X _ {i}$ are independent, $𝔼[X]=0$, and $𝔼\left[X^{2}\right]\lt\infty$, then for all ${\epsilon\gt0}$

$$
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\sum _ {i=1}^{j} X _ {i}\right\vert\gt\epsilon\right] \leq \epsilon^{-2} \sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right] .
$$

**Proof.**
Set $S _ {i}=\sum _ {j=1}^{i} X _ {j}$. Let $A _ {i}$ be the indicator of the event that $\left\vert S _ {i}\right\vert$ is the first $\left\vert S _ {j}\right\vert$ which exceeds $\epsilon$. Formally

$$
    A _ {i}=\mathbb{1}\left\lbrace\left\vert S _ {i}\right\vert\gt\epsilon, \max _ {j\lt i}\left\vert S _ {j}\right\vert \leq \epsilon\right\rbrace . \qquad (7.13)
$$

Then

$$
    A=\sum _ {i=1}^{n} A _ {i}=\mathbb{1}\left\lbrace\max _ {i \leq n}\left\vert S _ {i}\right\vert\gt\epsilon\right\rbrace .
$$

By writing $S _ {n}=S _ {i}+\left(S _ {n}-S _ {i}\right)$ we can deduce that

$$
    \begin{aligned}
    𝔼\left[S _ {i}^{2} A _ {i}\right] & =𝔼\left[S _ {n}^{2} A _ {i}\right]-𝔼\left[\left(S _ {n}-S _ {i}\right)^{2} A _ {i}\right]-2 𝔼\left[\left(S _ {n}-S _ {i}\right) S _ {i} A _ {i}\right] \cr
    & =𝔼\left[S _ {n}^{2} A _ {i}\right]-𝔼\left[\left(S _ {n}-S _ {i}\right)^{2} A _ {i}\right] \cr
    & \leq 𝔼\left[S _ {n}^{2} A _ {i}\right] .
    \end{aligned}
$$

The first equality is algebraic. The second equality uses the fact that $\left(S _ {n}-S _ {i}\right)$ and $S _ {i} A _ {i}$ are independent and mean zero. The final inequality is the fact that $\left(S _ {n}-S _ {i}\right)^{2} A _ {i} \geq 0$. It follows that

$$
    \sum _ {i=1}^{n} 𝔼\left[S _ {i}^{2} A _ {i}\right] \leq \sum _ {i=1}^{n} 𝔼\left[S _ {n}^{2} A _ {i}\right]=𝔼\left[S _ {n}^{2} A\right] \leq 𝔼\left[S _ {n}^{2}\right].
$$

Similarly to the proof of Markov's inequality and using the above deduction

$$
    \epsilon^{2} ℙ\left[\max _ {1 \leq j \leq n}\left\vert\sum _ {i=1}^{j} X _ {i}\right\vert\gt\epsilon\right]=\epsilon^{2} 𝔼[A]=\sum _ {i=1}^{n} 𝔼\left[\epsilon^{2} A _ {i}\right] \leq \sum _ {i=1}^{n} 𝔼\left[S _ {i}^{2} A _ {i}\right] \leq 𝔼\left[S _ {n}^{2}\right]=\sum _ {i=1}^{n} 𝔼\left[X _ {i}^{2}\right] .
$$

The final equality uses the fact that $S _ {n}$ is the sum of independent mean zero random variables.

**Note (addendum).** Mathematical completion: Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are *mutually* independent (not necessarily identically distributed) Borel-measurable real random variables satisfying $𝔼[X _ {i}] = 0$ and $𝔼[X _ {i}^{2}] \lt \infty$ for every $i \in \lbrace1, \dots, n\rbrace$ (the statement omits the subscript $i$ on $𝔼[X] = 0$ and $𝔼[X^{2}] \lt \infty$, while the right-hand side sums $𝔼[X _ {i}^{2}]$; companion `hansen_2022_econometrics :: Result (Kolmogorov's Inequality B.51)`). In the proof, three details ensure rigor: (1) at $i = 1$ in (7.13), adopt $S _ {0} = 0$ (empty maximum equal to ${0 \le \epsilon}$) so $A _ {1} = \mathbb{1}\lbrace\vert S _ {1}\vert \gt \epsilon\rbrace$, making the first-passage events $\lbrace A _ {i} = 1\rbrace$ ($i = 1, \dots, n$) pairwise disjoint with $\sum _ {i=1}^{n} A _ {i} = A \in \lbrace0, 1\rbrace$; (2) $X _ {1}, \dots, X _ {n} \in L^{2}(ℙ)$ implies $S _ {i}, S _ {n} \in L^{2}(ℙ)$ and $0 \le A _ {i} \le 1$, so all expectations in the expansion of $𝔼[S _ {n}^{2}A _ {i}]$ are finite; and (3) in the cross-term step $𝔼[(S _ {n} - S _ {i})S _ {i}A _ {i}] = 0$, $S _ {i}A _ {i}$ need *not* have mean zero as printed (for $n = 1$, $\epsilon = 1$, and $ℙ[X _ {1} = 2] = 1/3$, $ℙ[X _ {1} = -1] = 2/3$, we have $𝔼[X _ {1}] = 0$ while $𝔼[S _ {1}A _ {1}] = 2/3 \ne 0$); rather, $S _ {i}A _ {i}$ is $\sigma(X _ {1}, \dots, X _ {i})$-measurable and $S _ {n} - S _ {i} = \sum _ {k=i+1}^{n} X _ {k}$ (${0}$ at $i = n$) is $\sigma(X _ {i+1}, \dots, X _ {n})$-measurable, so mutual independence (`Theorem 4.5`; Bass (2024, Theorem 21.10)) gives $𝔼[(S _ {n} - S _ {i})S _ {i}A _ {i}] = 𝔼[S _ {n} - S _ {i}]\thinspace 𝔼[S _ {i}A _ {i}] = 0 \cdot 𝔼[S _ {i}A _ {i}] = 0$ using $𝔼[S _ {n} - S _ {i}] = 0$ alone. More generally, Doob's submartingale maximal inequality (Bass (2024, Theorem 21.26); Davidson (1994, Theorem 15.14); Hall and Heyde (1980, Theorem 2.1)) extends the bound to square-integrable martingales $(S _ {j}, ℱ _ {j}) _ {j=1}^{n}$ via $S _ {j}^{2}$ being a nonnegative submartingale, while Etemadi's inequality (Billingsley (1999, Theorem M19)) controls $\max _ {j \le n}\vert S _ {j}\vert$ for independent summands without moment assumptions.

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 445-449; proof lines 568-602; manuscript p. 160.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5) (5) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L516-L567). Also: [`theorem_7_13_Icc`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L505-L514), [`theorem_7_13`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L492-L503)

---

[Previous part](part_01.md) · End of [`ch07`](../ch07.md)
