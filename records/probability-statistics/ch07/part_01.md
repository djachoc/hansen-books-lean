[Probability and Statistics: records](../README.md) / [`ch07`](../ch07.md) / part 1 of 2

### Definition (7.2 asymptotic analysis)

**Depends on:** none

**Statement.**
"Asymptotic analysis" is a method of approximation obtained by taking a suitable limit. There is more than one method to take limits, but the most common is to take the limit of the sequence of sampling distributions as the sample size tends to positive infinity, written "as $n \rightarrow \infty$." It is not meant to be interpreted literally, but rather as an approximating device.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 15-15; manuscript p. 149.

---

### Definition 7.1

**Depends on:** none

**Statement.**
**Definition 7.1** A sequence $a _ {n}$ has the **limit** $a$, written $a _ {n} \rightarrow a$ as $n \rightarrow \infty$, or alternatively as $\lim _ {n \rightarrow \infty} a _ {n}=$ $a$, if for all ${\delta\gt0}$ there is some $n _ {\delta}\lt\infty$ such that for all $n \geq n _ {\delta},\left\vert a _ {n}-a\right\vert \leq \delta$.

**Note (addendum).** Mathematical completion: Here $(a _ {n}) _ {n \ge 1}$ is a sequence of real numbers ($a _ {n} \in ℝ$, indexed by $n \in ℕ _ {\gt0}$) and the limit $a \in ℝ$ is finite so that $\vert a _ {n} - a\vert$ is well-defined (`Filter.Tendsto` along `Filter.atTop` to `nhds a` in `Mathlib`; compare `Definition A.1`, where infinite limits $\pm\infty$ require separate one-sided definitions). The threshold $n _ {\delta} \in ℝ$ need not be an integer; by the Archimedean property of $ℝ$, there exists an integer $N _ {\delta} = \max(1, \lceil n _ {\delta} \rceil) \in ℕ _ {\gt0}$ such that $\vert a _ {n} - a\vert \le \delta$ for all integers $n \ge N _ {\delta}$. Quantifying over all ${\delta \gt 0}$ also makes the weak inequality $\vert a _ {n} - a\vert \le \delta$ equivalent to the strict inequality $\vert a _ {n} - a\vert \lt \delta$ (applying the weak condition at $\delta / 2 \gt 0$ gives $\vert a _ {n} - a\vert \le \delta / 2 \lt \delta$).

**Note.** The next paragraph uses “converges to” as a synonym for “has the limit.” Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 19-19; manuscript p. 149.

---

### Result (7.2 uniqueness of the limit)

**Depends on:** Definition 7.1

**Regime.** Deterministic sequence with a limit.

**Delivers.** Uniqueness of the limit.

**Statement.**
If a sequence has a limit, that limit is unique (a sequence cannot have two distinct limits).

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of uniqueness of the limit): Suppose a real sequence $(a _ {n}) _ {n \ge 1}$ converges to both $a \in ℝ$ and $b \in ℝ$ under `Definition 7.1` (`tendsto_nhds_unique` in `Mathlib`), and suppose toward a contradiction that $a \ne b$. Set $\delta = \vert a - b\vert / 3 \gt 0$. By `Definition 7.1`, there exist $n _ {1} \lt \infty$ and $n _ {2} \lt \infty$ such that $\vert a _ {n} - a\vert \le \delta$ for all $n \ge n _ {1}$ and $\vert a _ {n} - b\vert \le \delta$ for all $n \ge n _ {2}$. Choosing the integer $n = \max(1, \lceil n _ {1} \rceil, \lceil n _ {2} \rceil) \in ℕ _ {\gt0}$, the triangle inequality yields $\vert a - b\vert \le \vert a - a _ {n}\vert + \vert a _ {n} - b\vert \le 2\delta = \frac{2}{3}\vert a - b\vert \lt \vert a - b\vert$, a contradiction; hence $a = b$.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 22-22; manuscript p. 149.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L21-L26)

---

### Procedure (7.2 showing convergence to zero)

**Depends on:** Definition 7.1

**Statement.**
In general, to show that a sequence $a _ {n}$ converges to 0, the proof technique is as follows: Fix ${\delta\gt0}$. Find $n _ {\delta}$ such that $\left\vert a _ {n}\right\vert \leq \delta$ for $n \geq n _ {\delta}$. If this can be done for any $\delta$ then $a _ {n}$ converges to 0 . Often the solution for $n _ {\delta}$ is found by setting $\left\vert a _ {n}\right\vert=\delta$ and solving for $n$.

**Note (addendum).** Mathematical completion: Solving $\vert a _ {n}\vert = \delta$ directly for $n$ produces a valid threshold $n _ {\delta}$ only when $\vert a _ {n}\vert$ is monotonically non-increasing; for oscillating sequences (such as `Example (7.2 Example 3)`), one first bounds $\vert a _ {n}\vert \le g(n)$ for $n \ge N _ {0}$ by a continuous strictly decreasing upper envelope $g : [N _ {0}, \infty) \to (0, \infty)$ satisfying $\lim _ {x \to \infty} g(x) = 0$, and then sets $n _ {\delta} = g^{-1}(\delta)$ when $0 \lt \delta \lt g(N _ {0})$ and $n _ {\delta} = N _ {0}$ when $\delta \ge g(N _ {0})$ (where $g(x) = \delta$ has no root on $[N _ {0}, \infty)$ but $\vert a _ {n}\vert \le g(N _ {0}) \le \delta$ already holds for all $n \ge N _ {0}$).

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 37-37; manuscript p. 150.

---

### Definition 7.2

**Depends on:** Definition 7.1

**Statement.**
**Definition 7.2** A sequence of random variables $Z _ {n} \in ℝ$ **converges in probability** to $c$ as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[p]{ } c$ or $\mathop{\mathrm{plim}}\nolimits _ {n \rightarrow \infty} Z _ {n}=c$, if for all ${\delta\gt0}$,

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

We call $c$ the **probability limit** (or **plim**) of $Z _ {n}$.

**Note (addendum).** Mathematical completion: For a deterministic finite constant $c \in ℝ$, each $Z _ {n}$ ($n \ge 1$) is a Borel-measurable real random variable on a (possibly sample-size-indexed) probability space $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ so that $\lbrace\vert Z _ {n} - c\vert \le \delta\rbrace \in ℱ _ {n}$, and $Z _ {n} \xrightarrow{p} c$ is equivalent to weak convergence $Z _ {n} \xrightarrow{d} c$ (`Result (8.2 convergence to a constant)`; Bass (2024, Proposition 21.32); van der Vaart (1998, Theorem 2.7)). The probability limit $c$ is unique, justifying $\mathop{\mathrm{plim}}\nolimits _ {n \to \infty} Z _ {n} = c$: if $Z _ {n} \xrightarrow{p} c _ {1}$ and $Z _ {n} \xrightarrow{p} c _ {2}$ with $c _ {1} \ne c _ {2}$, setting $\delta = \vert c _ {1} - c _ {2}\vert / 3 \gt 0$ makes $\lbrace\vert Z _ {n} - c _ {1}\vert \le \delta\rbrace$ and $\lbrace\vert Z _ {n} - c _ {2}\vert \le \delta\rbrace$ disjoint, giving the contradiction $2 = \lim _ {n \to \infty}(ℙ _ {n}[\vert Z _ {n} - c _ {1}\vert \le \delta] + ℙ _ {n}[\vert Z _ {n} - c _ {2}\vert \le \delta]) \le 1$. When $Z _ {n}$ and a target random variable $Z$ live on a common probability space $(\Omega, ℱ, ℙ)$ (as in `Example (7.6 Example 1)` and companion `hansen_2022_econometrics :: Definition 6.1`; `MeasureTheory.TendstoInMeasure` in `Mathlib`), $Z _ {n} \xrightarrow{p} Z$ means $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - Z\vert \le \delta] = 1$ for all ${\delta \gt 0}$, and $Z$ is unique $ℙ$-almost surely since $ℙ[\vert Z _ {1} - Z _ {2}\vert \gt \delta] \le ℙ[\vert Z _ {n} - Z _ {1}\vert \gt \delta / 2] + ℙ[\vert Z _ {n} - Z _ {2}\vert \gt \delta / 2] \to 0$ for every ${\delta \gt 0}$.

**Note.** The immediately following display gives the equivalent vanishing upper-tail probability. Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 55-61; manuscript p. 151.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (7.3 upper-tail criterion for convergence in probability)

**Depends on:** Definition 7.2

**Regime.** Sequence of real random variables, constant limit, every positive threshold, no moment condition.

**Delivers.** Equivalent upper-tail characterization of convergence in probability.

**Statement.**
The condition (7.1) can alternatively be written as

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert\gt\delta\right]=0 .
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of upper-tail characterization): For every $n \ge 1$ and ${\delta \gt 0}$, $\lbrace\vert Z _ {n} - c\vert \gt \delta\rbrace = \Omega _ {n} \setminus \lbrace\vert Z _ {n} - c\vert \le \delta\rbrace \in ℱ _ {n}$ is the measurable complement of $\lbrace\vert Z _ {n} - c\vert \le \delta\rbrace$, so `Theorem 1.2` gives $ℙ[\vert Z _ {n} - c\vert \gt \delta] = 1 - ℙ[\vert Z _ {n} - c\vert \le \delta]$ and $\vert ℙ[\vert Z _ {n} - c\vert \gt \delta] - 0\vert = \vert ℙ[\vert Z _ {n} - c\vert \le \delta] - 1\vert$; hence $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - c\vert \le \delta] = 1$ holds if and only if $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - c\vert \gt \delta] = 0$ (matching Bass (2024, Definition (convergence in probability)) and companion `hansen_2022_econometrics :: Definition 6.1`). Moreover, quantifying over all ${\delta \gt 0}$ makes the strict tail condition equivalent to the closed-tail condition $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - c\vert \ge \delta] = 0$ for all ${\delta \gt 0}$, because $ℙ[\vert Z _ {n} - c\vert \gt \delta] \le ℙ[\vert Z _ {n} - c\vert \ge \delta] \le ℙ[\vert Z _ {n} - c\vert \gt \delta / 2]$.

**Note.** Here c is the proposed probability limit and δ is the positive threshold in Definition 7.2. Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 63-67; manuscript p. 151.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L28-L56). Also: [`result_7_3_upper_tail_criterion_convergence_iff_tendstoInMeasure`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L77-L86)

---

### Theorem 7.1

**Depends on:** none

**Regime.** Single random variable, finite mean and variance in the derivation, positive threshold.

**Delivers.** Two-sided probability bound in terms of variance.

**Statement.**
**Theorem 7.1 Chebyshev's Inequality**. For any random variable $X$ and any ${\delta\gt0}$

$$
    ℙ[\vert X-𝔼[X]\vert \geq \delta] \leq \frac{\mathop{\mathrm{var}}\nolimits[X]}{\delta^{2}} .
$$

**Proof.**
To derive the inequality set $Z=X-\mu$ and write the two-sided probability as

$$
    ℙ[\vert Z\vert \geq \delta]=\int _ {\lbrace\vert x\vert \geq \delta\rbrace} f(x) d x
$$

where $f(x)$ is the density of $Z$. Over the region $\lbrace\vert x\vert \geq \delta\rbrace$ the inequality $1 \leq x^{2} / \delta^{2}$ holds. Thus the above integral is smaller than

$$
    \int _ {\lbrace\vert x\vert \geq \delta\rbrace} \frac{x^{2}}{\delta^{2}} f(x) d x \leq \int _ {-\infty}^{\infty} \frac{x^{2}}{\delta^{2}} f(x) d x=\frac{\mathop{\mathrm{var}}\nolimits[Z]}{\delta^{2}}=\frac{\mathop{\mathrm{var}}\nolimits[X]}{\delta^{2}} .
$$

The inequality expands the region of integration to the real line and the following equality is the definition of the variance of $Z$ (since $Z$ has zero mean). We have established the following result.

**Note (addendum).** Mathematical completion (valid proof of Theorem 7.1 for general distributions): Assume $X : (\Omega, ℱ, ℙ) \to ℝ$ is a Borel-measurable real random variable with $𝔼[X^{2}] \lt \infty$ (which by `Theorem 2.9` implies $(𝔼\vert X\vert)^{2} \le 𝔼[X^{2}] \lt \infty$, so both $\mu = 𝔼[X] \in ℝ$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - \mu)^{2}] \in [0, \infty)$ are finite; if $𝔼\vert X\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[X] = \infty$ the bound holds trivially in $[0, \infty]$, whereas if $𝔼\vert X\vert = \infty$, $𝔼[X]$ need not exist) and ${\delta \gt 0}$ (`ProbabilityTheory.meas_ge_le_variance_div_sq` in `Mathlib`; Bass (2024, Lemma 10.4); Davidson (1994, Theorem 9.9); companion `hansen_2022_econometrics :: Result (Chebyshev's Inequality B.38)`). The printed proof assumes $Z = X - \mu$ admits a Lebesgue density $f(x)$, excluding discrete and singular distributions. For an arbitrary measurable $X \in L^{2}(ℙ)$, set $Z = X - \mu$. For every $\omega \in \Omega$, the pointwise inequality $\mathbb{1}\lbrace\vert Z(\omega)\vert \ge \delta\rbrace \le Z(\omega)^{2} / \delta^{2}$ holds: if $\vert Z(\omega)\vert \lt \delta$ the left-hand side is $0 \le Z(\omega)^{2} / \delta^{2}$, while if $\vert Z(\omega)\vert \ge \delta \gt 0$ squaring gives $Z(\omega)^{2} \ge \delta^{2}$ and hence $1 \le Z(\omega)^{2} / \delta^{2}$. Because $\mathbb{1}\lbrace\vert Z\vert \ge \delta\rbrace$ and $Z^{2} / \delta^{2}$ are measurable, nonnegative, and integrable, monotonicity and linearity of expectation yield $ℙ[\vert X - 𝔼[X]\vert \ge \delta] = 𝔼[\mathbb{1}\lbrace\vert Z\vert \ge \delta\rbrace] \le 𝔼[Z^{2} / \delta^{2}] = \mathop{\mathrm{var}}\nolimits[X] / \delta^{2}$.

**Note.** The density argument immediately precedes the statement. Here μ is the mean of X. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 114-118; proof lines 100-112; manuscript p. 152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L90-L97). Also: [`theorem_7_1_evariance`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L99-L106), [`theorem_7_1_real`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L108-L117)

---

### Theorem 7.2

**Depends on:** Result (7.3 upper-tail criterion for convergence in probability), Theorem 7.1

**Regime.** Sequence of random variables with variance tending to zero.

**Delivers.** Convergence in probability of the centered sequence to zero.

**Statement.**
**Theorem 7.2** For any sequence of random variables $Z _ {n}$ such that $\mathop{\mathrm{var}}\nolimits\left[Z _ {n}\right] \rightarrow 0$ then $Z _ {n}-𝔼\left[Z _ {n}\right] \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.**
Now return to Example 3 from Section 7.3. By Chebyshev's inequality and the assumption $\sigma _ {n}^{2} \rightarrow 0$

$$
    ℙ\left[\left\vert Z _ {n}-𝔼\left[Z _ {n}\right]\right\vert\gt\delta\right] \leq \frac{\sigma _ {n}^{2}}{\delta^{2}} \rightarrow 0 .
$$

This is the same as (7.1). Hence $\sigma _ {n}^{2} \rightarrow 0$ is sufficient for (7.1).

**Note (addendum).** Mathematical completion: Assume $(Z _ {n}) _ {n \ge 1}$ is a sequence of Borel-measurable real random variables with $𝔼[Z _ {n}^{2}] \lt \infty$ for all $n \ge 1$ (so $𝔼[Z _ {n}] \in ℝ$ and $\sigma _ {n}^{2} = \mathop{\mathrm{var}}\nolimits[Z _ {n}] \in [0, \infty)$ are finite; if $𝔼[Z _ {n}^{2}] \lt \infty$ holds only for $n \ge N _ {0}$, the centered variables and tail probabilities are well-defined for $n \ge N _ {0}$). For every ${\delta \gt 0}$, monotonicity of probability on $\lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta\rbrace \subseteq \lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \ge \delta\rbrace$ and `Theorem 7.1` give $0 \le ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta] \le ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \ge \delta] \le \mathop{\mathrm{var}}\nolimits[Z _ {n}] / \delta^{2} \to 0$, so $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta] = 0$ by the squeeze theorem, which gives $Z _ {n} - 𝔼[Z _ {n}] \xrightarrow{p} 0$ by `Result (7.3 upper-tail criterion for convergence in probability)` (an $L^{2}$ instance of $L^{p}$ convergence implying convergence in probability: Bass (2024, Proposition 10.5); Davidson (1994, Theorem 18.13); companion `hansen_2022_econometrics :: Theorem 6.11`).

**Note.** The return to Example 3 immediately before the theorem supplies its Chebyshev bound. There σₙ² denotes the variance of Zₙ. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 128-128; proof lines 120-126; manuscript p. 152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L119-L135). Also: [`theorem_7_2_eventually`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L137-L155)

---

### Theorem 7.3

**Depends on:** none

**Regime.** Single random variable and positive threshold, no moment condition stated.

**Delivers.** Tail bound by a truncated first absolute moment and by the first absolute moment.

**Statement.**
**Theorem 7.3 Markov's Inequality**. For any random variable $X$ and any ${\delta\gt0}$

$$
    ℙ[\vert X\vert \geq \delta] \leq \frac{𝔼[\vert X\vert \mathbb{1}\lbrace\vert X\vert \geq \delta\rbrace]}{\delta} \leq \frac{𝔼\vert X\vert}{\delta} .
$$

**Proof.** Not proved in source. The book says: "Markov's inequality can be shown by an argument similar to that for Chebyshev's."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 7.3): Let $X : (\Omega, ℱ, ℙ) \to ℝ$ be a Borel-measurable random variable with $𝔼\vert X\vert \lt \infty$ (in $[0, \infty]$ both inequalities hold without any moment condition; `MeasureTheory.mul_meas_ge_le_lintegral` in `Mathlib`; Bass (2024, Lemma 10.4); Davidson (1994, Theorem 9.9); Davidson (1994, Corollary 9.10); companion `hansen_2022_econometrics :: Result (Markov's Inequality (standard form) B.36)` and `hansen_2022_econometrics :: Result (Markov's Inequality (strong form) B.37)`) and let ${\delta \gt 0}$. Pointwise on $\Omega$, $\delta\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \vert X\vert\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \vert X\vert$, since on $\lbrace\vert X\vert \lt \delta\rbrace$ the first two expressions equal $0 \le \vert X\vert$, while on $\lbrace\vert X\vert \ge \delta\rbrace$ they satisfy $\delta \le \vert X\vert = \vert X\vert$. Dividing by ${\delta \gt 0}$ gives $\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \delta^{-1}\vert X\vert\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le \delta^{-1}\vert X\vert$, and taking expectations by monotonicity and linearity yields $ℙ[\vert X\vert \ge \delta] = 𝔼[\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace] \le \delta^{-1}𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace] \le \delta^{-1}𝔼\vert X\vert$. More generally, for any nondecreasing nonnegative $g : [0, \infty) \to [0, \infty)$ with $g(\delta) \gt 0$ (Davidson (1994, Corollary 9.11)), $g(\delta)\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le g(\vert X\vert)\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace \le g(\vert X\vert)$ gives $ℙ[\vert X\vert \ge \delta] \le g(\delta)^{-1}𝔼[g(\vert X\vert)\mathbb{1}\lbrace\vert X\vert \ge \delta\rbrace] \le g(\delta)^{-1}𝔼[g(\vert X\vert)]$, recovering $g(u) = u^{r}$ ($r \gt 0$) and `Theorem 7.1` at $g(u) = u^{2}$ applied to $X - 𝔼[X]$.

**Note.** The preceding density argument is in the proof of Theorem 7.1. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 132-136; manuscript p. 152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L157-L194). Also: [`theorem_7_3_real`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L196-L255)

---

### Result (7.5 weak law under finite variance)

**Depends on:** Theorem 7.2, Theorem 6.3

**Regime.** Random sample, common finite mean and variance.

**Delivers.** Convergence in probability of the sample mean to the mean.

**Statement.**
Since the latter limits to 0 as $n \rightarrow \infty$, Theorem 7.2 shows that $\bar{X} _ {n} \xrightarrow[p]{ } \mu$.
This is called the **weak law of large numbers**.

**Proof.**
Consider the sample mean $\bar{X} _ {n}$. We have learned that $\bar{X} _ {n}$ is unbiased for $\mu=𝔼[X]$ and has variance $\sigma^{2} / n$.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. (or, more generally, pairwise uncorrelated) real random variables with common finite mean $\mu = 𝔼[X _ {i}] \in ℝ$ and uniformly bounded variances $\sup _ {i \ge 1} \mathop{\mathrm{var}}\nolimits[X _ {i}] \le \sigma^{2} \lt \infty$ (equivalently $𝔼[X _ {1}^{2}] \lt \infty$ under i.i.d. sampling; Bass (2024, Theorem 21.12); Davidson (1994, Theorem 19.1)). By `Theorem 6.3` (or variance additivity under pairwise uncorrelatedness), $𝔼[\bar{X} _ {n}] = \mu$ and $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = n^{-2}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[X _ {i}] \le \sigma^{2} / n \to 0$ as $n \to \infty$; `Theorem 7.2` gives $\bar{X} _ {n} - \mu \xrightarrow{p} 0$, and since $\lbrace\vert\bar{X} _ {n} - \mu\vert \le \delta\rbrace = \lbrace\vert(\bar{X} _ {n} - \mu) - 0\vert \le \delta\rbrace$ for every ${\delta \gt 0}$, `Definition 7.2` yields $\bar{X} _ {n} \xrightarrow{p} \mu$.

**Note.** The preceding sentences give the mean and variance used in the statement’s application of Theorem 7.2. Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 143-144; proof lines 142-142; manuscript p. 153.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L259-L307). Also: [`result_7_5_weak_law_finite_variance_uncorrelated`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L309-L365)

---

### Theorem 7.4

**Depends on:** Result (7.3 upper-tail criterion for convergence in probability), Theorem 7.3, Theorem 2.10, Theorem 2.9

**Regime.** i.i.d. observations with a finite first absolute moment.

**Delivers.** Convergence in probability of the sample mean to the population expectation.

**Statement.**
**Theorem 7.4 Weak Law of Large Numbers (WLLN)**. If $X _ {i}$ are independent and identically distributed and $𝔼\vert X\vert\lt\infty$, then as $n \rightarrow \infty$

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \underset{p}{\longrightarrow} 𝔼[X] .
$$

**Proof.**
Without loss of generality we can assume $𝔼[X]=0$. We need to show that for all ${\delta\gt0}$ and ${\eta\gt0}$ there is some $N\lt\infty$ so that for all $n \geq N, ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\delta\right] \leq \eta$. Fix $\delta$ and $\eta$. Set $\epsilon=\delta \eta / 3$. Pick $C\lt\infty$ large enough so that

$$
    𝔼[\vert X\vert \mathbb{1}\lbrace\vert X\vert\gt C\rbrace] \leq \epsilon \qquad (7.5)
$$

which is possible since $𝔼\vert X\vert\lt\infty$. Define the random variables

$$
    \begin{aligned}
    W _ {i} & =X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert \leq C\rbrace] \cr
    Z _ {i} & =X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert\gt C\right\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace]
    \end{aligned}
$$

so that

$$
    \bar{X} _ {n}=\bar{W} _ {n}+\bar{Z} _ {n}
$$

and

$$
    𝔼\left\vert\bar{X} _ {n}\right\vert \leq 𝔼\left\vert\bar{W} _ {n}\right\vert+𝔼\left\vert\bar{Z} _ {n}\right\vert . \qquad (7.6)
$$

We now show that sum of the expectations on the right-hand-side can be bounded below ${3 \epsilon}$.

First, by the triangle inequality and the expectation inequality (Theorem 2.10),

$$
    \begin{aligned}
    𝔼\vert Z\vert & =𝔼\vert X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace]\vert \cr
    & \leq 𝔼\vert X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace\vert+\vert 𝔼[X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace]\vert \cr
    & \leq 2 𝔼\vert X \mathbb{1}\lbrace\vert X\vert\gt C\rbrace\vert \cr
    & \leq 2 \epsilon, \qquad (7.7)
    \end{aligned}
$$

and thus by the triangle inequality and (7.7)

$$
    𝔼\left\vert\bar{Z} _ {n}\right\vert=𝔼\left\vert\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\right\vert \leq \frac{1}{n} \sum _ {i=1}^{n} 𝔼\left\vert Z _ {i}\right\vert \leq 2 \epsilon . \qquad (7.8)
$$

Second, by a similar argument

$$
    \begin{aligned}
    \left\vert W _ {i}\right\vert & =\left\vert X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace-𝔼[X \mathbb{1}\lbrace\vert X\vert \leq C\rbrace]\right\vert \cr
    & \leq\left\vert X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace\right\vert+\vert 𝔼[X \mathbb{1}\lbrace\vert X\vert \leq C\rbrace]\vert \cr
    & \leq 2\left\vert X _ {i} \mathbb{1}\left\lbrace\left\vert X _ {i}\right\vert \leq C\right\rbrace\right\vert \cr
    & \leq 2 C \qquad (7.9)
    \end{aligned}
$$

where the final inequality is (7.5). Then by Jensen's inequality (Theorem 2.9), the fact that the $W _ {i}$ are i.i.d. and mean zero, and (7.9),

$$
    \left(𝔼\left\vert\bar{W} _ {n}\right\vert\right)^{2} \leq 𝔼\left[\left\vert\bar{W} _ {n}\right\vert^{2}\right]=\frac{𝔼\left[W^{2}\right]}{n} \leq \frac{4 C^{2}}{n} \leq \epsilon^{2} \qquad (7.10)
$$

the final inequality holding for $n \geq 4 C^{2} / \epsilon^{2}=36 C^{2} / \delta^{2} \eta^{2}$. Equations (7.6), (7.8) and (7.10) together show that

$$
    𝔼\left\vert\bar{X} _ {n}\right\vert \leq 3 \epsilon \qquad (7.11)
$$

as desired.

Finally, by Markov's inequality (Theorem 7.3) and (7.11),

$$
    ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\delta\right] \leq \frac{𝔼\left\vert\bar{X} _ {n}\right\vert}{\delta} \leq \frac{3 \epsilon}{\delta}=\eta,
$$

the final equality by the definition of $\epsilon$. We have shown that for any ${\delta\gt0}$ and ${\eta\gt0}$ then for all $n \geq$ $36 C^{2} / \delta^{2} \eta^{2}, ℙ\left[\left\vert\bar{X} _ {n}\right\vert\gt\delta\right] \leq \eta$, as needed.

**Note (printed slip).** After (7.9) the proof says “where the final inequality is (7.5)”. The last step of (7.9), the bound by 2C, follows from the truncation at C; (7.5) is the choice of C used for the last step of (7.7).

**Note (addendum).** The third line of (7.9) bounds &#124;W_i&#124; by 2&#124;X_i 1{&#124;X_i&#124; ≤ C}&#124;. That intermediate step does not hold in general (the expectation term is not bounded by the realised value); the conclusion &#124;W_i&#124; ≤ 2C does, because each of the two terms in the line above is at most C.

**Note (addendum).** Mathematical completion: Here $(X _ {i}) _ {i \ge 1}$ are i.i.d. real random variables with generic copy $X \stackrel{d}{=} X _ {1}$ satisfying $𝔼\vert X\vert \lt \infty$ (companion `hansen_2022_econometrics :: Theorem 6.1`, `hansen_2022_econometrics :: Theorem 6.2`, and stationary ergodic extension `hansen_2022_econometrics :: Theorem 14.9`). Four details complete the printed $L^{1}$-truncation proof (which requires only *pairwise* independence with identical distribution and actually establishes $L^{1}$ convergence $𝔼\vert\bar{X} _ {n} - 𝔼[X]\vert \to 0$ in (7.11), whence $\bar{X} _ {n} \xrightarrow{p} 𝔼[X]$ by `Theorem 7.3` and Bass (2024, Proposition 10.5)): (1) setting $\mu = 𝔼[X] \in ℝ$ and $\widetilde{X} _ {i} = X _ {i} - \mu$ reduces to $𝔼[\widetilde{X} _ {1}] = 0$ because $(\widetilde{X} _ {i}) _ {i \ge 1}$ are i.i.d. with $𝔼\vert\widetilde{X} _ {1}\vert \le 𝔼\vert X\vert + \vert\mu\vert \lt \infty$ and $n^{-1}\sum _ {i=1}^{n} \widetilde{X} _ {i} = \bar{X} _ {n} - \mu$; (2) existence of $C \lt \infty$ in (7.5) follows from the Dominated Convergence Theorem (`Theorem A.26`), since $\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt m\rbrace \to 0$ pointwise as $m \to \infty$ and $\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt m\rbrace \le \vert X\vert \in L^{1}(ℙ)$; (3) $\bar{X} _ {n} = \bar{W} _ {n} + \bar{Z} _ {n}$ uses $\mathbb{1}\lbrace\vert X _ {i}\vert \le C\rbrace + \mathbb{1}\lbrace\vert X _ {i}\vert \gt C\rbrace = 1$ and $𝔼[X] = 0$, so $W _ {i} + Z _ {i} = X _ {i} - 𝔼[X] = X _ {i}$; and (4) repairing the invalid third line of (7.9) directly via $\vert W _ {i}\vert \le \vert X _ {i}\vert\mathbb{1}\lbrace\vert X _ {i}\vert \le C\rbrace + 𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \le C\rbrace] \le C + C = 2C$, pairwise independence of $W _ {i} = \psi(X _ {i})$ gives $𝔼[\bar{W} _ {n}^{2}] = n^{-1}𝔼[W _ {1}^{2}] \le 4C^{2}/n$ (indeed $\mathop{\mathrm{var}}\nolimits[W _ {1}] = \mathop{\mathrm{var}}\nolimits[X\mathbb{1}\lbrace\vert X\vert \le C\rbrace] \le C^{2}$) and $𝔼\vert\bar{W} _ {n}\vert \le (𝔼[\bar{W} _ {n}^{2}])^{1/2} \le \epsilon$ in (7.10), with $\lbrace\vert\bar{X} _ {n}\vert \gt \delta\rbrace \subseteq \lbrace\vert\bar{X} _ {n}\vert \ge \delta\rbrace$ in `Theorem 7.3`. *Alternative characteristic-function proof without finite variance* (van der Vaart (1998, Proposition 2.16); Bass (2024, Proposition 21.43)): under mutual independence, set $Y _ {i} = X _ {i} - \mu$ ($𝔼\vert Y _ {1}\vert \lt \infty$, $𝔼[Y _ {1}] = 0$). Using $\vert e^{iu} - 1 - iu\vert = \vert\int _ {0}^{u}(e^{is} - 1)\thinspace ds\vert \le \min(2\vert u\vert, u^{2}/2)$ ($u \in ℝ$), $\varphi _ {Y}(s) = 𝔼[e^{isY _ {1}}]$ satisfies $\vert\varphi _ {Y}(s) - 1\vert = \vert 𝔼[e^{isY _ {1}} - 1 - isY _ {1}]\vert \le \vert s\vert\thinspace 𝔼[\vert Y _ {1}\vert\min(2, \vert s\vert\thinspace\vert Y _ {1}\vert/2)] = o(\vert s\vert)$ as $s \to 0$ by `Theorem A.26`. For each $t \in ℝ$, $a _ {n} := \varphi _ {Y}(t/n) = 1 + o(n^{-1})$ satisfies $\vert a _ {n}\vert \le 1$, so $\vert\varphi _ {\bar{X} _ {n} - \mu}(t) - 1\vert = \vert a _ {n}^{n} - 1\vert \le n\vert a _ {n} - 1\vert \to 0$; Lévy's continuity theorem (van der Vaart (1998, Theorem 2.13); `Theorem 8.1`) gives $\bar{X} _ {n} - \mu \xrightarrow{d} 0$, and `Result (8.2 convergence to a constant)` (van der Vaart (1998, Theorem 2.7)) yields $\bar{X} _ {n} \xrightarrow{p} \mu$.

**Note.** Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 147-151; proof lines 453-530; manuscript p. 153.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L367-L388). Also: [`theorem_7_4_pairwise`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L390-L410), [`theorem_7_4_L1`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L412-L440)

---

### Definition 7.3

**Depends on:** Definition 7.2, Definition 6.6

**Statement.**
**Definition 7.3** An estimator $\widehat{\theta}$ of a parameter $\theta$ is **consistent** if $\widehat{\theta} \xrightarrow[p]{ } \theta$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Formally, consistency is a property of a sequence of estimators $(\widehat{\theta} _ {n}) _ {n \ge 1}$ indexed by sample size $n$, where each $\widehat{\theta} _ {n}$ is a Borel-measurable function of $(X _ {1}, \dots, X _ {n})$ taking values in $ℝ^{k}$ ($k \ge 1$, using `Definition (7.9 vector convergence in probability)` when $k \gt 1$), relative to a statistical model $𝒫$ and parameter map $\theta : 𝒫 \to ℝ^{k}$: $(\widehat{\theta} _ {n}) _ {n \ge 1}$ is pointwise consistent for $\theta$ on $𝒫$ if $\lim _ {n \to \infty} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$ and every fixed $P \in 𝒫$ (companion `hansen_2022_econometrics :: Definition 6.3`; strictly weaker than uniform consistency $\sup _ {P \in 𝒫} ℙ _ {P}[\Vert\widehat{\theta} _ {n} - \theta(P)\Vert \gt \delta] \to 0$, as shown in `Theorem 7.9`).

**Note.** Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 157-157; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 7.5

**Depends on:** Theorem 7.4, Definition 7.3

**Regime.** i.i.d. observations with a finite first absolute moment.

**Delivers.** Consistency of the sample mean for the population expectation.

**Statement.**
**Theorem 7.5** If $X _ {i}$ are independent and identically distributed and $𝔼\vert X\vert\lt\infty$, then $\widehat{\mu}=\bar{X} _ {n}$ is consistent for the population expectation $\mu=𝔼[X]$.

**Proof.**
The WLLN states that the sample mean converges in probability to the population expectation. In general, an estimator which converges in probability to the population value is called **consistent**.

**Note (addendum).** Mathematical completion: Over the nonparametric family $𝒫 _ {1} = \lbrace P \text{ on } ℝ : \int \vert x\vert\thinspace dP(x) \lt \infty\rbrace$ under i.i.d. sampling $(X _ {1}, \dots, X _ {n}) \sim P^{\otimes n}$, `Theorem 7.4` gives $\bar{X} _ {n} \xrightarrow{p} \int x\thinspace dP(x) = \mu(P)$ under $ℙ _ {P}$ for each fixed $P \in 𝒫 _ {1}$, satisfying `Definition 7.3` for the estimator sequence $\widehat{\mu} _ {n} = \bar{X} _ {n}$ (companion `hansen_2022_econometrics :: Theorem 6.1` and `hansen_2022_econometrics :: Definition 6.3`).

**Note.** The paragraph before Definition 7.3 identifies the WLLN conclusion with consistency. Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 159-159; proof lines 155-155; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L442-L452). Also: [`theorem_7_5_pi`](../../../lean/Hansen_PSE/Ch07/ProductFormConsistency.lean#L20-L59), [`theorem_7_5_model`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L454-L483)

---

### Definition (7.9 covariance matrix of a random vector)

**Depends on:** none

**Statement.**
Our preceding discussion focused on the case where $X$ is real-valued (a scalar), but nothing important changes if we generalize to the case where $X \in ℝ^{m}$ is a vector.

The $m \times m$ covariance matrix of $X$ is

$$
    \Sigma=\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[(X-\mu)(X-\mu)^{\prime}\right] .
$$

You can show that the elements of $\Sigma$ are finite if $𝔼\Vert X\Vert^{2}\lt\infty$.

**Note (addendum).** Mathematical completion: Here $\Vert x\Vert = (\sum _ {j=1}^{m} x _ {j}^{2})^{1/2}$ is the Euclidean norm on $ℝ^{m}$ ($m \ge 1$). To prove the stated finiteness claim, assume $𝔼\Vert X\Vert^{2} = \sum _ {j=1}^{m} 𝔼[X _ {j}^{2}] \lt \infty$: then for each $j \in \lbrace1, \dots, m\rbrace$, $𝔼[X _ {j}^{2}] \le 𝔼\Vert X\Vert^{2} \lt \infty$, so $𝔼\vert X _ {j}\vert \le (𝔼[X _ {j}^{2}])^{1/2} \lt \infty$ by `Theorem 2.9` (giving finite $\mu = 𝔼[X] \in ℝ^{m}$) and $\mathop{\mathrm{var}}\nolimits[X _ {j}] = 𝔼[(X _ {j} - \mu _ {j})^{2}] \le 𝔼[X _ {j}^{2}] \lt \infty$; for every $(j, k) \in \lbrace1, \dots, m\rbrace^{2}$, the elementary bound $\vert ab\vert \le \frac{1}{2}(a^{2} + b^{2})$ (or Cauchy–Schwarz `Theorem 4.11`) gives $𝔼\vert(X _ {j} - \mu _ {j})(X _ {k} - \mu _ {k})\vert \le \frac{1}{2}(\mathop{\mathrm{var}}\nolimits[X _ {j}] + \mathop{\mathrm{var}}\nolimits[X _ {k}]) \lt \infty$, so every entry $\Sigma _ {jk}$ is finite (and $\Sigma$ is symmetric positive semidefinite since $v^{\prime}\Sigma v = 𝔼[(v^{\prime}(X - \mu))^{2}] \ge 0$ for all $v \in ℝ^{m}$). Conversely, if $\mu \in ℝ^{m}$ and all diagonal entries $\Sigma _ {jj}$ are finite, then $𝔼\Vert X\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) + \Vert\mu\Vert^{2} \lt \infty$.

**Note.** Here μ is the population mean vector. The text also gives a second-moment condition for finite entries. Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 234-242; manuscript p. 155.

---

### Definition (7.9 vector sample mean)

**Depends on:** Definition 6.2

**Statement.**
A random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ consists of $n$ observations of i.i.d. draws from the distribution of $X$. (Each draw is an $m$-vector.) The vector sample mean

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}=\left(\begin{array}{c}
    \bar{X} _ {n, 1} \cr
    \bar{X} _ {n, 2} \cr
    \vdots \cr
    \bar{X} _ {n, m}
    \end{array}\right)
$$

is the vector of sample means of the individual variables.

**Note.** Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 244-255; manuscript p. 155.

---

### Definition (7.9 vector convergence in probability)

**Depends on:** Definition 7.2, Definition (7.9 vector sample mean)

**Statement.**
Convergence in probability of a vector is defined as convergence in probability of all elements in the vector. Thus $\bar{X} _ {n} \xrightarrow[p]{ } \mu$ if and only if $\bar{X} _ {n, j} \xrightarrow[p]{ } \mu _ {j}$ for $j=1, \ldots, m$.

**Note (addendum).** Mathematical completion: For any sequence of Borel-measurable random vectors $Z _ {n} = (Z _ {n,1}, \dots, Z _ {n,m})^{\prime} \in ℝ^{m}$ and $c = (c _ {1}, \dots, c _ {m})^{\prime} \in ℝ^{m}$ (or random limit $Z \in ℝ^{m}$ on a common probability space) with fixed finite dimension $m \ge 1$, componentwise convergence $Z _ {n,j} \xrightarrow{p} c _ {j}$ for all $j = 1, \dots, m$ is equivalent to Euclidean-norm convergence $\lim _ {n \to \infty} ℙ[\Vert Z _ {n} - c\Vert \gt \delta] = 0$ for all ${\delta \gt 0}$ (used in the proof of `Theorem 7.7`; Davidson (1994, Lemma 18.7); van der Vaart (1998, Theorem 2.7); companion `hansen_2022_econometrics :: Definition 6.1` and `hansen_2022_econometrics :: Result (6.2 componentwise convergence in probability)`): since $\vert Z _ {n,j} - c _ {j}\vert \le \Vert Z _ {n} - c\Vert$, we have $ℙ[\vert Z _ {n,j} - c _ {j}\vert \gt \delta] \le ℙ[\Vert Z _ {n} - c\Vert \gt \delta]$, while $\lbrace\Vert Z _ {n} - c\Vert \gt \delta\rbrace \subseteq \bigcup _ {j=1}^{m} \lbrace\vert Z _ {n,j} - c _ {j}\vert \gt \delta / \sqrt{m}\rbrace$ gives $ℙ[\Vert Z _ {n} - c\Vert \gt \delta] \le \sum _ {j=1}^{m} ℙ[\vert Z _ {n,j} - c _ {j}\vert \gt \delta / \sqrt{m}] \to 0$ by finite subadditivity (requiring fixed $m$: for growing $m _ {n} = n$, $Z _ {n} = n^{-1/2}(1, \dots, 1)^{\prime} \in ℝ^{n}$ vanishes coordinatewise while $\Vert Z _ {n}\Vert = 1$).

**Note.** Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 257-257; manuscript p. 155.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 7.6

**Depends on:** Theorem 7.4, Definition (7.9 vector sample mean), Definition (7.9 vector convergence in probability)

**Regime.** i.i.d. finite-dimensional random vectors with integrable norm.

**Delivers.** Convergence in probability of the vector sample mean to its expectation.

**Statement.**
**Theorem 7.6 WLLN for random vectors**. If $X _ {i} \in ℝ^{m}$ are independent and identically distributed and $𝔼\Vert X\Vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \underset{p}{\longrightarrow} 𝔼[X] .
$$

**Proof.**
Convergence in probability of a vector is defined as convergence in probability of all elements in the vector. Thus $\bar{X} _ {n} \xrightarrow[p]{ } \mu$ if and only if $\bar{X} _ {n, j} \xrightarrow[p]{ } \mu _ {j}$ for $j=1, \ldots, m$.
Since the latter holds if $𝔼\left\vert X _ {j}\right\vert\lt\infty$ for $j=1, \ldots, m$, or equivalently $𝔼\Vert X\Vert\lt\infty$, we can state this formally.

**Note (addendum).** Mathematical completion: Fix $m \ge 1$ and equip $ℝ^{m}$ with the Euclidean norm $\Vert x\Vert = (\sum _ {j=1}^{m} x _ {j}^{2})^{1/2}$. For every $x \in ℝ^{m}$ and $k \in \lbrace1, \dots, m\rbrace$, $\vert x _ {k}\vert \le \Vert x\Vert \le \sum _ {j=1}^{m} \vert x _ {j}\vert$ (since $(\sum _ {j=1}^{m} \vert x _ {j}\vert)^{2} = \Vert x\Vert^{2} + \sum _ {j \ne \ell} \vert x _ {j}\vert\thinspace\vert x _ {\ell}\vert \ge \Vert x\Vert^{2}$), so taking expectations proves the stated equivalence $𝔼\Vert X\Vert \lt \infty \iff 𝔼\vert X _ {j}\vert \lt \infty$ for all $j = 1, \dots, m$. Because each coordinate projection $\pi _ {j}(x) = x _ {j}$ is continuous (hence Borel-measurable), $(X _ {i,j}) _ {i \ge 1}$ are i.i.d. real random variables with $𝔼\vert X _ {1,j}\vert \lt \infty$, so `Theorem 7.4` gives $\bar{X} _ {n,j} \xrightarrow{p} 𝔼[X _ {1,j}]$ for each $j = 1, \dots, m$, yielding $\bar{X} _ {n} \xrightarrow{p} 𝔼[X]$ both componentwise and in Euclidean norm via `Definition (7.9 vector convergence in probability)` (companion `hansen_2022_econometrics :: Theorem 6.1`).

**Note.** The paragraph immediately before the theorem uses the definition of vector convergence and the scalar WLLN component by component. Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 260-264; proof lines 257-258; manuscript p. 155.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L495-L515). Also: [`theorem_7_6_coord_iff`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L485-L493)

---

### Definition 7.4

**Depends on:** none

**Statement.**
**Definition 7.4** A function $h(x)$ is **continuous** at $x=c$ if for all ${\epsilon\gt0}$ there is some ${\delta\gt0}$ such that $\Vert x-c\Vert \leq$ $\delta$ implies $\Vert h(x)-h(c)\Vert \leq \epsilon$.

**Note (addendum).** Mathematical completion: Formally, let $h : D \to ℝ^{\ell}$ be defined on a subset $D \subseteq ℝ^{m}$ ($m, \ell \ge 1$) with $c \in D$; continuity of $h$ at $c$ relative to $D$ (`ContinuousWithinAt h D c` in `Mathlib`, or `ContinuousAt h c` when $D = ℝ^{m}$) requires that for every ${\epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that for all $x \in D$ with $\Vert x - c\Vert \le \delta$, $\Vert h(x) - h(c)\Vert \le \epsilon$ (when $c$ lies in the interior $\mathop{\mathrm{int}}\nolimits(D)$, choosing ${\delta \gt 0}$ small enough that $\lbrace x \in ℝ^{m} : \Vert x - c\Vert \le \delta\rbrace \subseteq D$ ensures $h(x)$ is defined throughout the closed $\delta$-ball). Quantifying over all ${\epsilon \gt 0}$ makes this weak-inequality formulation equivalent to the standard strict-inequality formulation ($\Vert x - c\Vert \lt \delta^{\prime} \implies \Vert h(x) - h(c)\Vert \lt \epsilon$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 270-270; manuscript p. 155.

---

### Theorem 7.7

**Depends on:** Definition 7.2, Definition 7.4

**Regime.** Convergence in probability to a constant, transformation continuous at that constant, no moment condition.

**Delivers.** Convergence in probability after continuous transformation.

**Statement.**
**Theorem 7.7 Continuous Mapping Theorem (CMT)**. If $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ and $h(\cdot)$ is continuous at $c$ then $h\left(Z _ {n}\right) \xrightarrow[p]{ } h(c)$ as $n \rightarrow \infty$.

**Proof.**
Fix ${\epsilon\gt0}$. Continuity of $h(u)$ at $c$ means that there exists ${\delta\gt0}$ such that $\Vert u-c\Vert \leq \delta$ implies $\Vert h(u)-h(c)\Vert \leq \epsilon$. Evaluated at $u=Z _ {n}$ we find

$$
    ℙ\left[\left\Vert h\left(Z _ {n}\right)-h(c)\right\Vert \leq \epsilon\right] \geq ℙ\left[\left\Vert Z _ {n}-c\right\Vert \leq \epsilon\right] \longrightarrow 1
$$

where the final convergence holds as $n \rightarrow \infty$ by the assumption that $Z _ {n} \xrightarrow[p]{ } c$. This implies $h\left(Z _ {n}\right) \xrightarrow[p]{ }$ $h(c)$.

**Note (printed slip).** In the proof the display reads P[‖h(Z_n) − h(c)‖ ≤ ε] ≥ P[‖Z_n − c‖ ≤ ε]. By the continuity implication stated just before it, the event on the right is ‖Z_n − c‖ ≤ δ; read δ there.

**Note (addendum).** Mathematical completion: Assume $Z _ {n}$ ($n \ge 1$) are Borel-measurable random vectors in $ℝ^{m}$, $c \in D \subseteq ℝ^{m}$ ($D$ Borel), and $h : D \to ℝ^{\ell}$ ($m, \ell \ge 1$) is Borel-measurable as well as continuous at $c$ (Davidson (1994, Theorem 18.10); companion `hansen_2022_econometrics :: Theorem 6.6`): continuity at $c$ without Borel measurability away from $c$ is insufficient because $h(Z _ {n})$ need not be measurable (for a non-Borel set $E \subset [1, 2]$, $h(u) = u\mathbb{1} _ {E}(u)$ vanishes on $(-1, 1)$ and so is smooth at $c = 0$, yet for $Z _ {n} \sim \mathrm{N}(0, 1/n) \xrightarrow{p} 0$, $\lbrace h(Z _ {n}) \gt 1/2\rbrace = \lbrace Z _ {n} \in E\rbrace$ is not an event). When $c \in \mathop{\mathrm{int}}\nolimits(D)$ and $ℙ[Z _ {n} \notin D] \gt 0$ at finite $n$, extending $h$ Borel-measurably to $ℝ^{m}$ (e.g., $h(u) = 0$ for $u \notin D$) and choosing ${\delta \gt 0}$ with $\lbrace u : \Vert u - c\Vert \le \delta\rbrace \subseteq D$ and $\Vert u - c\Vert \le \delta \implies \Vert h(u) - h(c)\Vert \le \epsilon$ (reading $\delta$ for the printed $\epsilon$ on the right) gives $1 \ge ℙ[\Vert h(Z _ {n}) - h(c)\Vert \le \epsilon] \ge ℙ[\Vert Z _ {n} - c\Vert \le \delta] \to 1$ via `Definition (7.9 vector convergence in probability)`. *Extension to random limits at continuity set* $ℙ[Z \in C _ {h}] = 1$ (van der Vaart (1998, Theorem 2.3); Billingsley (1999, Theorem 2.7); Davidson (1994, Theorem 18.8); `hansen_2022_econometrics :: Theorem 6.7`): let $h : ℝ^{m} \to ℝ^{\ell}$ be Borel-measurable with continuity set $C _ {h}$ (its complement $D _ {h} = \bigcup _ {k=1}^{\infty} \lbrace x : \inf _ {\delta \gt 0}\sup _ {y,z \in B(x,\delta)} \Vert h(y) - h(z)\Vert \ge 1/k\rbrace$ is $F _ {\sigma}$, hence Borel) and $ℙ[Z \in C _ {h}] = 1$. If $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$, then $h(Z _ {n}) \to h(Z)$ on $\lbrace\lim _ {n} Z _ {n} = Z\rbrace \cap \lbrace Z \in C _ {h}\rbrace$, giving $h(Z _ {n}) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} h(Z)$. If $Z _ {n} \xrightarrow{p} Z$, fix ${\epsilon \gt 0}$ and for ${\delta \gt 0}$ define $G _ {\epsilon,\delta} := \lbrace x \in ℝ^{m} : \exists y, z \in B(x, \delta),\thinspace \Vert h(y) - h(z)\Vert \gt \epsilon\rbrace$, which is *open* (if $y, z \in B(x _ {0}, \delta)$, setting $r = \delta - \max(\Vert y - x _ {0}\Vert, \Vert z - x _ {0}\Vert) \gt 0$ gives $y, z \in B(x, \delta)$ for all $x \in B(x _ {0}, r){}$) and hence Borel; since $\lbrace\Vert h(Z _ {n}) - h(Z)\Vert \gt \epsilon\rbrace \subseteq \lbrace Z \in G _ {\epsilon,\delta}\rbrace \cup \lbrace\Vert Z _ {n} - Z\Vert \ge \delta\rbrace$ and $\bigcap _ {k=1}^{\infty}(G _ {\epsilon,1/k} \cap C _ {h}) = \varnothing$, letting $n \to \infty$ gives $\limsup _ {n \to \infty} ℙ[\Vert h(Z _ {n}) - h(Z)\Vert \gt \epsilon] \le ℙ[Z \in G _ {\epsilon,1/k}] \to 0$ as $k \to \infty$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 286-286; proof lines 532-538; manuscript p. 156.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L517-L526)

---

[Next part](part_02.md)
