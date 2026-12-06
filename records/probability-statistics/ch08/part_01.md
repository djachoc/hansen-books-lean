[Probability and Statistics: records](../README.md) / [`ch08`](../ch08.md) / part 1 of 2

### Definition 8.1

**Depends on:** none

**Statement.**
**Definition 8.1** Let $Z _ {n}$ be a sequence of random variables or vectors with distribution $G _ {n}(u)=ℙ\left[Z _ {n} \leq u\right]$. We say that $Z _ {n}$ **converges in distribution** to $Z$ as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[d]{ } Z$, if for all $u$ at which $G(u)=$ $ℙ[Z \leq u]$ is continuous, $G _ {n}(u) \rightarrow G(u)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Unlike convergence in probability to a random limit (`Definition 7.2`), $Z _ n : (\Omega _ n, ℱ _ n, ℙ _ n) \to ℝ^k$ ($n \ge 1$) and $Z : (\Omega, ℱ, ℙ) \to ℝ^k$ ($k \ge 1$) need not share a common probability space: $Z _ n \le u$ denotes the coordinatewise inequality $Z _ {n,j} \le u _ j$ for all $j = 1, \dots, k$, and $Z _ n \xrightarrow{d} Z$ depends solely on the pushforward Borel probability laws $\mu _ n = ℙ _ n \circ Z _ n^{-1}$ and $\mu = ℙ \circ Z^{-1}$ on $(ℝ^k, ℬ(ℝ^k))$ (cf. `hansen_2022_econometrics :: Definition 6.2`). Because $E _ j := \lbrace t \in ℝ : ℙ(Z _ j = t) \gt 0\rbrace$ is at most countable for each $1 \le j \le k$ and $\partial(-\infty, u] \subseteq \bigcup _ {j=1}^k \lbrace z \in ℝ^k : z _ j = u _ j\rbrace$, the continuity set $C(G) := \lbrace u \in ℝ^k : G \text{ is continuous at } u\rbrace = \lbrace u \in ℝ^k : ℙ(Z \in \partial(-\infty, u]) = 0\rbrace$ contains the dense product $\prod _ {j=1}^k (ℝ \setminus E _ j)$, so right-continuity $G(x) = \inf _ {u \in C(G),\thinspace u \gt x} G(u)$ ensures the limit law $\mu$ is unique ($Z$ is determined up to equality in distribution). Restricting $G _ n(u) \to G(u)$ to $u \in C(G)$ is indispensable: for deterministic $Z _ n = 1/n$ ($\delta _ {1/n}$) and $Z = 0$ ($\delta _ 0$), $Z _ n \to 0$ everywhere and $Z _ n \xrightarrow{d} 0$, yet $G _ n(0) = ℙ(1/n \le 0) = 0 \not\to 1 = G(0)$ at the atom $u = 0 \notin C(G)$ (while $G _ n(u) \to G(u)$ for all $u \ne 0$). By the Portmanteau Theorem in van der Vaart (1998, Lemma 2.2), Billingsley (1999, Theorem 2.1), Billingsley (1999, Example 2.3), and Bass (2024, Proposition 21.31), $Z _ n \xrightarrow{d} Z$ is equivalent to weak convergence of probability measures in `Mathlib` (`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, i.e., $𝔼[f(Z _ n)] \to 𝔼[f(Z)]$ for every bounded continuous $f : ℝ^k \to ℝ$, distinct from $\text{weak-}L^p$ convergence in Banach spaces), to $𝔼[f(Z _ n)] \to 𝔼[f(Z)]$ for every bounded Lipschitz $f : ℝ^k \to ℝ$, to $\limsup _ {n \to \infty} ℙ(Z _ n \in F) \le ℙ(Z \in F)$ for every closed $F \subseteq ℝ^k$, to $\liminf _ {n \to \infty} ℙ(Z _ n \in U) \ge ℙ(Z \in U)$ for every open $U \subseteq ℝ^k$, and to $ℙ(Z _ n \in B) \to ℙ(Z \in B)$ for every $B \in ℬ(ℝ^k)$ with $ℙ(Z \in \partial B) = 0$.

**Note.** Section 8.2 Convergence in Distribution. Source passage: Ch_08/Ch_08.md, lines 15-15; manuscript p. 165.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (8.2 asymptotic distribution)

**Depends on:** Definition 8.1

**Statement.**
Under these conditions, it is also said that $G _ {n}$ **converges weakly** to $G$. It is common to refer to $Z$ and its distribution $G(u)$ as the **asymptotic distribution**, **large sample distribution**, or **limit distribution** of $Z _ {n}$.

**Note.** Section 8.2 Convergence in Distribution. Source passage: Ch_08/Ch_08.md, lines 17-17; manuscript p. 165.

---

### Result (8.2 convergence to a constant)

**Depends on:** Definition 8.1, Definition 7.2

**Regime.** Degenerate limit at a constant, no moment condition.

**Delivers.** Equivalence of convergence in distribution and convergence in probability to the constant.

**Statement.**
When the limit distribution $G$ is degenerate (that is, $ℙ[Z=c]=1$ for some $c$ ) we can write the convergence as $Z _ {n} \xrightarrow[d]{ } c$, which is equivalent to convergence in probability, $Z _ {n} \xrightarrow[p]{ } c$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of equivalence for constant limits): Let $c = (c _ 1, \dots, c _ k)^{\prime} \in ℝ^k$ ($k \ge 1$) be deterministic and $Z = c$ almost surely, so $Z _ n : (\Omega _ n, ℱ _ n, ℙ _ n) \to ℝ^k$ need not share a single probability space across $n$, and $G(u) = \prod _ {j=1}^k \mathbb{1}\lbrace u _ j \ge c _ j\rbrace$ has continuity set $C(G) = \lbrace u \in ℝ^k : \text{either } u _ j \lt c _ j \text{ for some } j \text{ (where } G(u) = 0\text{) or } u _ j \gt c _ j \text{ for all } j \text{ (where } G(u) = 1\text{)}\rbrace$ (cf. van der Vaart (1998, Theorem 2.7), Bass (2024, Proposition 21.32), Davidson (1994, Theorem 22.5), and `hansen_2022_econometrics :: Definition 6.2`). ($Z _ n \xrightarrow{p} c \implies Z _ n \xrightarrow{d} c$): Suppose $ℙ(\Vert Z _ n - c\Vert \gt \epsilon) \to 0$ for all ${\epsilon \gt 0}$ (`Definition 7.2` and `Definition (7.9 vector convergence in probability)`) and take $u \in C(G)$. If $u _ j \lt c _ j$ for some $j$, set $\epsilon = (c _ j - u _ j)/2 \gt 0$; then $\lbrace Z _ n \le u\rbrace \subseteq \lbrace\vert Z _ {n,j} - c _ j\vert \gt \epsilon\rbrace \subseteq \lbrace\Vert Z _ n - c\Vert \gt \epsilon\rbrace$, so $0 \le G _ n(u) \le ℙ(\Vert Z _ n - c\Vert \gt \epsilon) \to 0 = G(u)$. If instead $u _ j \gt c _ j$ for all $j = 1, \dots, k$, set $\epsilon = \frac{1}{2}\min _ {1 \le j \le k}(u _ j - c _ j) \gt 0$; then $\lbrace\Vert Z _ n - c\Vert \le \epsilon\rbrace \subseteq \lbrace Z _ n \le u\rbrace$, so $1 \ge G _ n(u) \ge 1 - ℙ(\Vert Z _ n - c\Vert \gt \epsilon) \to 1 = G(u)$. ($Z _ n \xrightarrow{d} c \implies Z _ n \xrightarrow{p} c$): Directly from `Definition 8.1`, fix ${\epsilon \gt 0}$ and set $\delta = \epsilon / \sqrt{k} \gt 0$, $u^{+} = c + \delta 𝟏 _ k$, and $u^{(j)} = c + \delta 𝟏 _ k - 2\delta e _ j$ ($j = 1, \dots, k$), where $𝟏 _ k = (1, \dots, 1)^{\prime}$ and $e _ j$ is the $j$-th standard basis vector. Since $u^{+} \gt c$ coordinatewise and $u _ j^{(j)} = c _ j - \delta \lt c _ j$, we have $u^{+}, u^{(1)}, \dots, u^{(k)} \in C(G)$ with $G(u^{+}) = 1$ and $G(u^{(j)}) = 0$. On $E _ n := \lbrace c _ j - \delta \lt Z _ {n,j} \le c _ j + \delta \text{ for all } 1 \le j \le k\rbrace$ we have $\Vert Z _ n - c\Vert \le \sqrt{k}\delta = \epsilon$, while if $Z _ n \le u^{+}$ yet $Z _ n \notin E _ n$, some coordinate satisfies $Z _ {n,j} \le c _ j - \delta = u _ j^{(j)}$ alongside $Z _ {n,\ell} \le c _ \ell + \delta = u _ \ell^{(j)}$ for $\ell \ne j$, giving $E _ n^c = \lbrace Z _ n \not\le u^{+}\rbrace \cup \bigcup _ {j=1}^k \lbrace Z _ n \le u^{(j)}\rbrace$ and $ℙ(\Vert Z _ n - c\Vert \gt \epsilon) \le (1 - G _ n(u^{+})) + \sum _ {j=1}^k G _ n(u^{(j)}) \to 0$ (or in one line via Portmanteau on the closed set $F _ \epsilon = \lbrace z \in ℝ^k : \Vert z - c\Vert \ge \epsilon\rbrace$, $\limsup _ {n \to \infty} ℙ(Z _ n \in F _ \epsilon) \le ℙ(c \in F _ \epsilon) = 0$). Warning: for non-degenerate $Z$, $Z _ n \xrightarrow{d} Z$ never implies $Z _ n \xrightarrow{p} Z$ in general (e.g., for $ℙ(Z = \pm 1) = 1/2$ and $Z _ n = -Z$, $Z _ n \xrightarrow{d} Z$ while $\vert Z _ n - Z\vert = 2$; Bass (2024, Example 21.33) gives an i.i.d. $\text{Bernoulli}(1/2)$ example; and even the CLT partial sum fails to converge in probability by Davidson (1994, Theorem 23.4)).

**Note.** Section 8.2 Convergence in Distribution. Source passage: Ch_08/Ch_08.md, lines 20-20; manuscript p. 165.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L40-L116). Also: [`result_8_2_convergence_constant_inMeasure`](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L118-L129)

---

### Definition (8.3 centered and scaled sample mean)

**Depends on:** none

**Statement.**
This suggests renormalizing the statistic as

$$
    Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $Z _ n = \sqrt{n}(\bar{X} _ n - \mu)$ with $\bar{X} _ n = \frac{1}{n}\sum _ {i=1}^n X _ i$ requires $n \ge 1$ and $𝔼\vert X _ i\vert \lt \infty$ with common mean $\mu = 𝔼[X _ i]$. The variance stabilization $𝔼[Z _ n] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z _ n] = \sigma^2 \lt \infty$ invoked in Section 8.3 (`Theorem 6.1` and `Theorem 6.3`) additionally requires $𝔼[X _ i^2] \lt \infty$ with common variance $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X _ i] \ge 0$ and pairwise uncorrelated observations ($\mathop{\mathrm{cov}}\nolimits(X _ i, X _ j) = 0$ for $i \ne j$, which holds under i.i.d. sampling; cf. `hansen_2022_econometrics :: Theorem 6.3`); $\sigma^2 = 0$ is permitted and yields $Z _ n = 0$ almost surely.

**Note.** Section 8.3 takes the sample mean of observations with mean μ and variance σ². The centered and scaled mean has mean zero and variance σ². Section 8.3 Sample Mean. Source passage: Ch_08/Ch_08.md, lines 25-29; manuscript p. 166.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (8.4 moments of the scaled sample mean)

**Depends on:** Definition (8.3 centered and scaled sample mean), Result (6.17 third through sixth moments), Result (6.17 odd and even higher moments)

**Regime.** Sample mean of observations with finite moment of the order considered and variance σ².

**Delivers.** Convergence of the scaled sample mean’s moments to the corresponding normal moments.

**Statement.**
Indeed, if $X$ has a finite $r^{t h}$ moment, then $𝔼\left[Z _ {n}^{r}\right]$ converges to $𝔼\left[Z^{r}\right]$ where $Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$.

**Proof.**
Consider the moments of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$. We know that the mean is 0 and variance is $\sigma^{2}$. In Section 6.17 we calculated the exact finite sample moments of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$. Let's look at the $3^{r d}$ and $4^{t h}$ moments and calculate their limits as $n \rightarrow \infty$. They are

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{3}\right]=\kappa _ {3} / n^{1 / 2} \rightarrow 0 \cr
    & 𝔼\left[Z _ {n}^{4}\right]=\kappa _ {4} / n+3 \sigma^{4} \rightarrow 3 \sigma^{4} .
    \end{aligned}
$$

The limits are the $3^{r d}$ and $4^{t h}$ moments of the $\mathrm{N}\left(0, \sigma^{2}\right)$ distribution! (See Section 5.3.) Thus as the sample size increases these moments converge to those of the normal distribution.

Now let's look at the $5^{t h}$ and $6^{t h}$ moments. They are

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2} \rightarrow 0 \cr
    & 𝔼\left[Z _ {n}^{6}\right]=\kappa _ {6} / n^{2}+\left(15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}\right) / n+15 \sigma _ {2}^{6} \rightarrow 15 \sigma _ {2}^{6} .
    \end{aligned}
$$

These limits are also the $5^{t h}$ and $6^{t h}$ moments of $\mathrm{N}\left(0, \sigma^{2}\right)$.

**Note (printed slip).** The fifth-moment formula is printed with a minus sign, $𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}$. The sign should be plus: a mean-zero variable has fifth moment $\kappa _ {5}+10 \kappa _ {3} \kappa _ {2}$ in terms of its cumulants, which for $Z _ {n}$ gives $\kappa _ {5} / n^{3 / 2}+10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}$. Section 6.17 prints the same minus sign. The limit 0 is not affected.

**Note (printed slip).** The sixth-moment formula prints $15 \sigma _ {2}^{6}$ twice, as its last term and as its limit. Read $15 \sigma^{6}$: Section 6.17 writes this term as $15 \kappa _ {2}^{3}$ with $\kappa _ {2}=\sigma^{2}$, and $15 \sigma^{6}$ is the sixth moment of $\mathrm{N}\left(0, \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion (omitted proof for arbitrary integer order $r \ge 1$): Assume $X _ 1, \dots, X _ n$ are i.i.d. with $𝔼\vert X\vert^r \lt \infty$ for an integer $r \ge 1$ (and $𝔼[X^2] \lt \infty$ when $r = 1$ so $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X]$ is defined; for $r \ge 2$, Lyapunov's inequality in `Theorem 2.11` implies $𝔼[X^2] \lt \infty$ automatically). Without assuming a finite MGF, set $Y _ i = X _ i - \mu$, so $Y _ 1, \dots, Y _ n$ are i.i.d. with $𝔼[Y _ 1] = 0$ and $𝔼\vert Y _ 1\vert^r \lt \infty$ by Minkowski's inequality (`Theorem 4.16`). Grouping tuples $(i _ 1, \dots, i _ r) \in \lbrace1, \dots, n\rbrace^r$ in $Z _ n^r = n^{-r/2}\sum _ {i _ 1, \dots, i _ r} Y _ {i _ 1}\cdots Y _ {i _ r}$ by the set partition $\pi$ of $\lbrace1, \dots, r\rbrace$ induced by index equality ($s \sim t \iff i _ s = i _ t$), there are $(n) _ {\vert\pi\vert} := n(n-1)\cdots(n - \vert\pi\vert + 1)$ tuples for a partition $\pi$ with $\vert\pi\vert$ blocks, and mutual independence gives $𝔼[Z _ n^r] = \sum _ {\pi} n^{-r/2}(n) _ {\vert\pi\vert}\prod _ {B \in \pi}𝔼[Y _ 1^{\vert B\vert}]$. Any partition containing a singleton block ($\vert B\vert = 1$) vanishes since $𝔼[Y _ 1] = 0$. Every surviving partition satisfies $\vert B\vert \ge 2$ for all $B \in \pi$, whence $2\vert\pi\vert \le \sum _ {B \in \pi}\vert B\vert = r$, i.e., $\vert\pi\vert \le \lfloor r/2 \rfloor$. Because $n^{-r/2}(n) _ m = n^{m - r/2}(1 + O(n^{-1})) \to 0$ whenever $m \lt r/2$, if $r$ is odd then every surviving term has $\vert\pi\vert \le (r - 1)/2 \lt r/2$, so $𝔼[Z _ n^r] \to 0 = 𝔼[Z^r]$. If $r = 2m$ is even, $\vert\pi\vert = m$ holds if and only if $\vert B\vert = 2$ for every $B \in \pi$; there are $(2m)!/(2^m m!) = (2m - 1)!!$ such pair partitions, each contributing $n^{-m}(n) _ m \sigma^{2m} \to \sigma^{2m}$, while all partitions with $\vert\pi\vert \lt m$ contribute $O(n^{-1})$, yielding $𝔼[Z _ n^{2m}] \to (2m - 1)!!\sigma^{2m} = 𝔼[Z^{2m}]$ for $Z \sim \mathrm{N}(0, \sigma^2)$ (`Theorem 5.6`). (Note on Section 8.4's closing remark: while convergence of finitely many moments—or of all moments toward a moment-indeterminate law such as the lognormal—does not imply convergence in distribution, $\mathrm{N}(0, \sigma^2)$ is uniquely determined by its moments, so convergence $𝔼[Z _ n^r] \to 𝔼[Z^r]$ for all $r \in ℕ$ does imply $Z _ n \xrightarrow{d} Z$ by the method-of-moments theorem in van der Vaart (1998, Theorem 2.22) and van der Vaart (1998, Example 2.23), albeit under the much stronger hypothesis that $𝔼\vert X\vert^r \lt \infty$ for every $r \in ℕ$.)

**Note.** Section 8.4 works out orders three through six before stating the general claim. It gives no separate argument here for arbitrary order and refers to Section 6.17 for the finite-sample moments. The symbols κⱼ denote cumulants, with the finite-sample formulas taken from Section 6.17. Section 8.4 A Moment Investigation. Source passage: Ch_08/Ch_08.md, lines 61-61; proof lines 39-59; manuscript p. 166.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L277-L624). Also: [`result_8_4_moments_scaled_sample_mean_max`](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L626-L642)

---

### Theorem 8.1

**Depends on:** Definition 8.1, Definition 2.21

**Regime.** Pointwise convergence of moment generating functions to the limit variable’s MGF for every real t.

**Delivers.** Convergence in distribution to the variable with the limiting MGF.

**Statement.**
**Theorem 8.1 Lévy's Continuity Theorem** $Z _ {n} \xrightarrow[d]{ } Z$ if $𝔼\left[\exp \left(t Z _ {n}\right)\right] \rightarrow 𝔼[\exp (t Z)]$ for every $t \in ℝ$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (finiteness hypotheses, omitted MGF proof, and characteristic-function Lévy theorem): (1) *Implicit finiteness and local neighborhood*: As stated, $𝔼[\exp(tZ _ n)] \to 𝔼[\exp(tZ)]$ must assume that the limit MGF $M(t) = 𝔼[\exp(tZ)]$ is finite (otherwise, for $Z _ n \sim t _ 3$ and $Z \sim \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$, both expectations equal $+\infty$ for all $t \ne 0$ and ${1}$ at $t = 0$, yet $Z _ n \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} Z$). In fact, Curtiss (1942, Theorem 3) requires finiteness and pointwise convergence $M _ n(t) = 𝔼[\exp(tZ _ n)] \to M(t) \lt \infty$ only on an open interval $(-t _ 0, t _ 0)$ ($t _ 0 \gt 0$), with $M _ n(t) \lt \infty$ for all sufficiently large $n$. Note also that the converse fails for MGFs without uniform integrability: for $ℙ(Z _ n = n) = 1/n$ and $ℙ(Z _ n = 0) = 1 - 1/n$, $Z _ n \xrightarrow{d} 0$ ($M(t) \equiv 1$) while $M _ n(t) \to +\infty$ for all $t \gt 0$. (2) *Complete proof of the MGF Continuity Theorem*: Fix $0 \lt \delta \lt t _ 0$ and $N _ 0$ such that $C := \sup _ {n \ge N _ 0}(M _ n(\delta) + M _ n(-\delta)) \lt \infty$. By Markov's inequality (`Theorem 7.3`), $ℙ(\vert Z _ n\vert \gt K) \le e^{-\delta K}𝔼[e^{\delta\vert Z _ n\vert}] \le Ce^{-\delta K}$ for all $n \ge N _ 0$ and $K \gt 0$, so $\lbrace Z _ n\rbrace$ is uniformly tight (Bass (2024, Proposition 21.36)). By Prohorov's and Helly's theorems in van der Vaart (1998, Theorem 2.4) and van der Vaart (1998, Lemma 2.5) (cf. Bass (2024, Theorem 21.34)), every subsequence of $\lbrace Z _ n\rbrace$ admits a further subsequence $Z _ {n _ m} \xrightarrow{d} W$. For $\vert t\vert \le \delta/2$, $\sup _ {m : n _ m \ge N _ 0}𝔼[(e^{tZ _ {n _ m}})^2] = \sup _ {m : n _ m \ge N _ 0} M _ {n _ m}(2t) \le C \lt \infty$, so $\lbrace e^{tZ _ {n _ m}}\rbrace$ is uniformly integrable (`Theorem 9.6`; `hansen_2022_econometrics :: Theorem 6.13`), and van der Vaart (1998, Theorem 2.20) (`Theorem 9.9`; `hansen_2022_econometrics :: Theorem 6.14`) gives $𝔼[e^{tW}] = \lim _ {m \to \infty} M _ {n _ m}(t) = M(t) = 𝔼[e^{tZ}] \lt \infty$ for all $t \in [-\delta/2, \delta/2]$, whence $𝔼[e^{(\delta/2)\vert W\vert}] \le M(\delta/2) + M(-\delta/2) \lt \infty$ (and likewise for $Z$). On the connected open strip $S = \lbrace z \in ℂ : \vert\mathop{\mathrm{Re}}\nolimits(z)\vert \lt \delta/2\rbrace$, for any $z \in S$ and $0 \lt \vert h\vert \le \eta := \frac{1}{2}(\frac{\delta}{2} - \vert\mathop{\mathrm{Re}}\nolimits(z)\vert)$, $\vert(e^{(z+h)W} - e^{zW})/h\vert \le \vert W\vert e^{(\vert\mathop{\mathrm{Re}}\nolimits(z)\vert + \eta)\vert W\vert} \le \eta^{-1}e^{(\delta/2)\vert W\vert} \in L^1$, so `Theorem A.26` implies $z \mapsto 𝔼[e^{zW}]$ and $z \mapsto 𝔼[e^{zZ}]$ are holomorphic on $S$; since they agree on $(-\delta/2, \delta/2) \subset S$, the holomorphic Identity Theorem forces equality throughout $S$, and evaluating at $z = is \in S$ ($s \in ℝ$) gives $𝔼[e^{i s W}] = 𝔼[e^{i s Z}]$ for all $s \in ℝ$. By uniqueness of characteristic functions in van der Vaart (1998, Lemma 2.15) (and Bass (2024, Corollary 21.40)), $W \stackrel{d}{=} Z$, so Billingsley (1999, Corollary 5.1) yields $Z _ n \xrightarrow{d} Z$. (3) *Genuine Lévy Continuity Theorem*: For arbitrary random vectors $Z _ n, Z \in ℝ^k$ (requiring no finite moments), $\varphi _ {Z _ n}(t) = 𝔼[e^{it^{\prime}Z _ n}]$ always exists with $\vert\varphi _ {Z _ n}(t)\vert \le 1$, and by van der Vaart (1998, Theorem 2.13) (cf. Davidson (1994, Theorem 22.17) and Bass (2024, Theorem 21.44)), $Z _ n \xrightarrow{d} Z$ holds if and only if $\varphi _ {Z _ n}(t) \to \varphi _ Z(t)$ for every $t \in ℝ^k$ (moreover, if $\varphi _ {Z _ n}(t) \to \varphi(t)$ pointwise on $ℝ^k$ and $\varphi$ is continuous at ${0}$, then $\lbrace Z _ n\rbrace$ is uniformly tight and converges in distribution to a random vector $Z$ with $\varphi _ Z = \varphi$).

**Note.** Section 8.5 Convergence of the Moment Generating Function. Source passage: Ch_08/Ch_08.md, lines 75-75; manuscript p. 167.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Curtiss, John H. (1942): “A note on the theory of moment generating functions,” *The Annals of Mathematical Statistics*, 13, 430-433. · [DOI 10.1214/aoms/1177731541](https://doi.org/10.1214/aoms/1177731541) (4) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (5) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L646-L909). Also: [`theorem_8_1_of_integrable_limit`](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L911-L929)

---

### Result (8.5 cumulant generating function of the scaled mean)

**Depends on:** Definition (8.3 centered and scaled sample mean), Theorem 4.6, Definition (2.24 cumulant generating function)

**Regime.** Independent observations with a common MGF, centered to mean zero.

**Delivers.** Exact identity for the cumulant generating function of the scaled sample mean.

**Statement.**
This means that the cumulant generating function of $Z _ {n}$ takes the simple form

$$
    K _ {n}(t)=\log M _ {n}(t)=n K\left(\frac{t}{\sqrt{n}}\right) . \qquad (8.1)
$$

**Proof.**
We now calculate the MGF of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$. Without loss of generality assume $\mu=0$.

Recall that $M(t)=𝔼[\exp (t X)]$ is the MGF of $X$ and $K(t)=\log M(t)$ is its cumulant generating function. We can write

$$
    Z _ {n}=\sum _ {i=1}^{n} \frac{X _ {i}}{\sqrt{n}}
$$

as the sum of independent random variables. From Theorem 4.6, the MGF of a sum of independent random variables is the product of the MGFs. The MGF of $X _ {i} / \sqrt{n}$ is $𝔼[\exp (t X / \sqrt{n})]=M(t / \sqrt{n})$, so that of $Z _ {n}$ is

$$
    M _ {n}(t)=\prod _ {i=1}^{n} M\left(\frac{t}{\sqrt{n}}\right)=M\left(\frac{t}{\sqrt{n}}\right)^{n} .
$$

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. ($n \ge 1$) with finite mean $\mu = 𝔼[X]$ and centered MGF $M(s) := 𝔼[\exp(s(X - \mu))] \lt \infty$ for $s \in (-t _ 0, t _ 0)$ ($t _ 0 \gt 0$). Iterating `Theorem 4.6` across $n$ mutually independent summands $(X _ i - \mu)/\sqrt{n}$ gives $M _ n(t) = M(t/\sqrt{n})^n$; because $\exp(\cdot) \gt 0$, $0 \lt M(s) \lt \infty$ on $(-t _ 0, t _ 0)$, so $K(s) = \log M(s) \in ℝ$ (`Definition (2.24 cumulant generating function)`) is well-defined there, and (8.1) holds for every $t \in ℝ$ and all $n \gt (t/t _ 0)^2$ (for all $n \ge 1$ when $t _ 0 = \infty$). When ${\mu \ne 0}$, $K(s)$ in (8.1) denotes the CGF of the centered variable $X - \mu$, related to the uncentered CGF $K _ X(s) = \log 𝔼[\exp(sX)]$ by $K(s) = K _ X(s) - s\mu$, so $K _ n(t) = nK(t/\sqrt{n}) = nK _ X(t/\sqrt{n}) - \sqrt{n}\mu t$.

**Note.** The preceding paragraphs express the scaled mean as a sum and multiply the individual MGFs. Taking the logarithm gives the statement. Section 8.5 Convergence of the Moment Generating Function. Source passage: Ch_08/Ch_08.md, lines 91-95; proof lines 77-89; manuscript p. 168.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L931-L961). Also: [`result_8_5_cumulant_generating_function_interior`](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L963-L974)

---

### Theorem 8.2

**Depends on:** Definition (8.3 centered and scaled sample mean), Result (8.5 cumulant generating function of the scaled mean)

**Regime.** i.i.d. observations with a finite MGF, centered as in Section 8.5.

**Delivers.** Pointwise convergence of the scaled sample mean’s MGF to that of a centered normal with variance σ².

**Statement.**
**Theorem 8.2** For random variables with a finite MGF

$$
    M _ {n}(t)=𝔼\left[\exp \left(t Z _ {n}\right)\right] \rightarrow \exp \left(\frac{t^{2} \sigma^{2}}{2}\right) .
$$

**Referenced equations:**

$$
    K(s)=\kappa _ {0}+s \kappa _ {1}+s^{2} \frac{\kappa _ {2}}{2}+s^{3} \frac{\kappa _ {3}}{6}+\cdots . \qquad (8.2)
$$

$$
    K _ {n}(t)=\log M _ {n}(t)=n K\left(\frac{t}{\sqrt{n}}\right) . \qquad (8.1)
$$

**Proof.**
Instead of the power series expansion (8.2) use the mean-value expansion

$$
    K(s)=K(0)+s K^{\prime}(0)+\frac{s^{2}}{2} K^{\prime \prime}\left(s^{\ast}\right)
$$

where $s^{\ast}$ lies between 0 and $s$. Since $𝔼\left[X^{2}\right]\lt\infty$ the second derivative $K^{\prime \prime}(s)$ is continuous at 0 so this expansion is valid for small $s$. Since $K(0)=K^{\prime}(0)=0$ this implies $K(s)=\frac{s^{2}}{2} K^{\prime \prime}\left(s^{\ast}\right)$. Inserted into (8.1) this implies

$$
    K _ {n}(t)=n K\left(\frac{t}{\sqrt{n}}\right)=\frac{t^{2}}{2} K^{\prime \prime}\left(\frac{t^{\ast}}{\sqrt{n}}\right)
$$

where $t^{\ast}$ lies between 0 and $t / \sqrt{n}$. For any $t, t / \sqrt{n} \rightarrow 0$ as $n \rightarrow \infty$ and thus $K^{\prime \prime}\left(t^{\ast} / \sqrt{n}\right) \rightarrow K^{\prime \prime}(0)=\sigma^{2}$. It follows that

$$
    K _ {n}(t) \rightarrow \frac{t^{2} \sigma^{2}}{2}
$$

and hence $M _ {n}(t) \rightarrow \exp \left(t^{2} \sigma^{2} / 2\right)$ as stated.

**Note (printed slip).** The proof writes $K _ {n}(t)=\frac{t^{2}}{2} K^{\prime \prime}\left(t^{\ast} / \sqrt{n}\right)$ and then says that $t^{\ast}$ lies between 0 and $t / \sqrt{n}$. With the argument written as $t^{\ast} / \sqrt{n}$, it is $t^{\ast}$ that lies between 0 and $t$, and $t^{\ast} / \sqrt{n}$ that lies between 0 and $t / \sqrt{n}$. The limit $K^{\prime \prime}\left(t^{\ast} / \sqrt{n}\right) \rightarrow K^{\prime \prime}(0)$ is not affected.

**Note (addendum).** Mathematical completion: Assume $X _ 1, X _ 2, \dots$ are i.i.d. with mean $\mu = 𝔼[X]$, variance $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X]$, $Z _ n = \sqrt{n}(\bar{X} _ n - \mu)$, and a finite MGF on an open neighborhood $(-t _ 0, t _ 0)$ of ${0}$ ($t _ 0 \gt 0$), i.e., $M(s) = 𝔼[\exp(s(X - \mu))] \lt \infty$ for $\vert s\vert \lt t _ 0$ (for any fixed $t \in ℝ$, $\vert t/\sqrt{n}\vert \lt t _ 0$ holds for all $n \gt (t/t _ 0)^2$, so $M _ n(t) \lt \infty$ eventually and converges to $\exp(t^2\sigma^2/2)$ for every $t \in ℝ$, even when $M(s) = +\infty$ for some $\vert s\vert \ge t _ 0$, as in $\mathop{\mathrm{exponential}}\nolimits(1)$ where $t _ 0 = 1$ and $M(s) = +\infty$ exactly for $s \ge 1$). In the printed proof, note that $𝔼[X^2] \lt \infty$ alone does not make $M(s)$ or $K(s) = \log M(s)$ finite away from ${0}$ or justify Lagrange's expansion; rather, finiteness of $M(s)$ on $(-t _ 0, t _ 0)$ yields $C^2$ smoothness via the Dominated Convergence Theorem (`Theorem A.26`): choose $0 \lt r \lt r _ 1 \lt t _ 0$ so that $\pm r _ 1 \in (-t _ 0, t _ 0)$ and hence $e^{r _ 1 Y} + e^{-r _ 1 Y} \in L^1$ for $Y = X - \mu$. For all $\vert s\vert \le r$ and $k \in \lbrace0, 1, 2\rbrace$, using $\frac{((r _ 1 - r)\vert y\vert)^k}{k!} \le e^{(r _ 1 - r)\vert y\vert}$ gives $\vert Y\vert^k e^{sY} \le \vert Y\vert^k e^{r\vert Y\vert} \le k!(r _ 1 - r)^{-k}e^{r _ 1\vert Y\vert} \le k!(r _ 1 - r)^{-k}(e^{r _ 1 Y} + e^{-r _ 1 Y}) \in L^1$. Applying differentiation under the expectation (`Theorem A.22` and `Theorem A.26`) twice on $(-r, r)$ gives $M \in C^2((-r, r))$ with $M(0) = 1$, $M^{\prime}(0) = 𝔼[Y] = 0$, and $M^{\prime\prime}(0) = 𝔼[Y^2] = \sigma^2$; since $M(s) \gt 0$, `Theorem A.9` and `Theorem A.10` give $K = \log M \in C^2((-r, r))$ with $K(0) = K^{\prime}(0) = 0$ and $K^{\prime\prime}(s) = (M^{\prime\prime}(s)M(s) - M^{\prime}(s)^2)/M(s)^2 \to \sigma^2$ as $s \to 0$. Applying Lagrange's Taylor formula (`Theorem A.16`) on $(-r, r)$ for $n \gt (t/r)^2$ produces $t _ n^{\ast}$ between ${0}$ and $t$ with $K _ n(t) = \frac{t^2}{2}K^{\prime\prime}(t _ n^{\ast}/\sqrt{n}) \to \frac{t^2\sigma^2}{2}$ and $M _ n(t) = \exp(K _ n(t)) \to \exp(t^2\sigma^2/2)$.

**Note.** Section 8.5 also gives a power-series heuristic. The proof given here is the mean-value argument of Section 8.15. K is the log MGF of a centered observation and Kₙ is that of its scaled sample mean. The coefficients in (8.2) are the cumulants of X. Section 8.5 Convergence of the Moment Generating Function. Source passage: Ch_08/Ch_08.md, lines 125-129; proof lines 430-448; manuscript p. 168.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L976-L1163)

---

### Theorem 8.3

**Depends on:** Theorem 8.1, Theorem 8.2

**Regime.** i.i.d. observations with finite second moment.

**Delivers.** Convergence in distribution of the centered and scaled sample mean to N(0, σ²).

**Statement.**
**Theorem 8.3 Lindeberg-Lévy Central Limit Theorem (CLT)** If $X _ {i}$ are i.i.d. and $𝔼\left[X^{2}\right]\lt\infty$ then as $n \rightarrow$ $\infty$

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)
$$

where $\mu=𝔼[X]$ and $\sigma^{2}=𝔼\left[(X-\mu)^{2}\right]$.

**Proof.**
Theorem 8.2 showed that the MGF of $Z _ {n}$ converges to $\exp \left(t^{2} \sigma^{2} / 2\right)$. This is the MGF of the $\mathrm{N}\left(0, \sigma^{2}\right)$ distribution. Combined with the Lévy continuity theorem this proves that $Z _ {n}$ converges in distribution to $\mathrm{N}\left(0, \sigma^{2}\right)$. This theorem applies to any random variable which has a finite MGF, which includes many examples but excludes others such as the Pareto and student t. To avoid this restriction the proof can be updated using the characteristic function $C _ {n}(t)=𝔼\left[\exp \left(i t Z _ {n}\right)\right]$ which exists for all random variables and yields the same asymptotic approximation. It turns out that a sufficient condition is a finite variance. No other condition is needed.

**Note (addendum).** Mathematical completion (complete characteristic-function proof under $𝔼[X^2] \lt \infty$ removing the MGF restriction): Assume $(X _ i) _ {i \ge 1}$ are mutually independent and identically distributed with $𝔼[X^2] \lt \infty$ (sharp at $\sqrt{n}$ scaling: for $X _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$, $\sqrt{n}\bar{X} _ n \stackrel{d}{=} \sqrt{n}X _ 1$ diverges in probability; cf. `hansen_2022_econometrics :: Theorem 6.3`). Let $Y _ i = X _ i - \mu$, so $(Y _ i) _ {i \ge 1}$ are i.i.d. with $𝔼\vert X _ 1\vert \le (𝔼[X _ 1^2])^{1/2} \lt \infty$, $𝔼[Y _ 1] = 0$, and $𝔼[Y _ 1^2] = \sigma^2 \in [0, \infty)$. Following van der Vaart (1998, Proposition 2.17), Bass (2024, Theorem 21.46), and Davidson (1994, Theorem 23.3), for every $u \in ℝ$ integration by parts (`Theorem A.21`) gives $e^{iu} - 1 - iu + \frac{1}{2}u^2 = -\int _ 0^u (u - s)(e^{is} - 1)\thinspace ds$; using $\vert e^{is} - 1\vert = \vert2\sin(s/2)\vert \le \min(\vert s\vert, 2)$ yields the global remainder bound $\vert e^{iu} - 1 - iu + \frac{1}{2}u^2\vert \le \min(\vert u\vert^3/6, u^2)$. Let $\varphi(s) := 𝔼[e^{isY _ 1}]$ ($s \in ℝ$), which exists for every distribution (Bass (2024, Proposition 21.37)). Since $𝔼[Y _ 1] = 0$ and $𝔼[Y _ 1^2] = \sigma^2$, $\vert\varphi(s) - (1 - \frac{1}{2}\sigma^2 s^2)\vert = \vert 𝔼[e^{isY _ 1} - 1 - isY _ 1 + \frac{1}{2}s^2 Y _ 1^2]\vert \le s^2 𝔼[Y _ 1^2 \min(\vert s\vert\thinspace\vert Y _ 1\vert/6, 1)]$. Because $Y _ 1^2 \min(\vert s\vert\thinspace\vert Y _ 1\vert/6, 1) \to 0$ pointwise as $s \to 0$ and is dominated by $Y _ 1^2 \in L^1$, `Theorem A.26` gives $\varphi(s) = 1 - \frac{1}{2}\sigma^2 s^2 + o(s^2)$ as $s \to 0$ (equivalently $\varphi \in C^2(ℝ)$ with $\varphi(0) = 1, \varphi^{\prime}(0) = 0, \varphi^{\prime\prime}(0) = -\sigma^2$ by Bass (2024, Proposition 21.43) and `Theorem A.15`). Fix $t \in ℝ$. By mutual independence (Bass (2024, Proposition 21.38)), $Z _ n = n^{-1/2}\sum _ {i=1}^n Y _ i$ has characteristic function $\varphi _ {Z _ n}(t) = a _ n^n$ where $a _ n := \varphi(t/\sqrt{n}) = 1 - \frac{\sigma^2 t^2}{2n} + o(n^{-1})$ satisfies $\vert a _ n\vert \le 1$. Set $b _ n := \exp(-\sigma^2 t^2 / (2n)) \in (0, 1]$, so $\vert b _ n\vert \le 1$, $b _ n^n = \exp(-\sigma^2 t^2 / 2)$, and $b _ n = 1 - \frac{\sigma^2 t^2}{2n} + O(n^{-2})$. Avoiding multi-valued complex logarithms via the telescoping bound $\vert a _ n^n - b _ n^n\vert = \vert(a _ n - b _ n)\sum _ {j=0}^{n-1} a _ n^j b _ n^{n-1-j}\vert \le n\vert a _ n - b _ n\vert$ yields $\vert\varphi _ {Z _ n}(t) - \exp(-\sigma^2 t^2 / 2)\vert \le n \cdot o(n^{-1}) \to 0$. Since $\exp(-\sigma^2 t^2 / 2)$ is the characteristic function of $\mathrm{N}(0, \sigma^2)$ (`Definition 5.2` and van der Vaart (1998, Example 2.14), equal to $\delta _ 0$ when $\sigma^2 = 0$), Lévy's Continuity Theorem in van der Vaart (1998, Theorem 2.13) yields $Z _ n \xrightarrow{d} \mathrm{N}(0, \sigma^2)$ (whereas dividing by $\sigma$ to write $\sqrt{n}(\bar{X} _ n - \mu)/\sigma \xrightarrow{d} \mathrm{N}(0, 1)$ additionally requires ${\sigma \gt 0}$; for non-identically distributed arrays see `Theorem 9.1` and `hansen_2022_econometrics :: Theorem 6.4`).

**Note.** The paragraph before the statement proves the finite-MGF case and identifies the characteristic-function extension for finite variance. The chapter does not work through that extension. Section 8.6 Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 137-143; proof lines 135-135; manuscript p. 169.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L33-L48)

---

### Definition (8.7 approximate normal distribution of the sample mean)

**Depends on:** none

**Statement.**
The central limit theorem says that

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\rightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \qquad (8.3)
$$

which means that the distribution of the random variable $\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ is approximately the same as $\mathrm{N}\left(0, \sigma^{2}\right)$ when $n$ is large. We sometimes use the CLT, however, to approximate the distribution of the unnormalized statistic $\bar{X} _ {n}$. In this case we may write

$$
    \bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}\left(\mu, \frac{\sigma^{2}}{n}\right) . \qquad (8.4)
$$

Technically this means nothing different from (8.3). Equation (8.4) is an informal interpretive statement. Its usage, however, is to suggest that $\bar{X} _ {n}$ is approximately distributed as $\mathrm{N}\left(\mu, \sigma^{2} / n\right)$. The " $a$ " means that the left-hand-side is approximately (asymptotically upon rescaling) distributed as the right-hand-side.

**Note (addendum).** Mathematical completion: In `Definition 8.1`, the target law of $\xrightarrow{d}$ must be fixed and cannot depend on $n$ (indeed $\bar{X} _ n \xrightarrow{d} \mu$ degenerately as $n \to \infty$). When $X _ 1, \dots, X _ n$ are i.i.d. with $\sigma = (\mathop{\mathrm{var}}\nolimits[X])^{1/2} \gt 0$, the rigorous mathematical meaning of the informal notation $\bar{X} _ n \underset{a}{\sim} \mathrm{N}(\mu, \sigma^2/n)$ in (8.4) is uniform CDF approximation: because the limit CDF $\Phi(u/\sigma)$ of $\mathrm{N}(0, \sigma^2)$ is continuous everywhere on $ℝ$, Pólya's Theorem in van der Vaart (1998, Lemma 2.11) strengthens `Theorem 8.3` to $\sup _ {u \in ℝ}\vert ℙ(\sqrt{n}(\bar{X} _ n - \mu) \le u) - \Phi(u/\sigma)\vert \to 0$, and substituting $u = \sqrt{n}(x - \mu)$ yields $\sup _ {x \in ℝ}\vert ℙ(\bar{X} _ n \le x) - \Phi(\frac{x - \mu}{\sigma/\sqrt{n}})\vert \to 0$ as $n \to \infty$ (with quantitative uniform rate $O(𝔼\vert X - \mu\vert^3 / (\sigma^3\sqrt{n}))$ whenever $𝔼\vert X\vert^3 \lt \infty$ by the Berry–Esseen theorem in Davidson (1994, Theorem 25.7); see also `Theorem 9.11`).

**Note.** The subscript a denotes the chapter’s informal large-sample approximation. Theorem 8.3 gives the convergence statement used here. Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 153-165; manuscript p. 169.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 8.4

**Depends on:** Definition 8.1, Theorem 8.1

**Regime.** Random vectors in Euclidean space, all unit linear projections, no moment condition.

**Delivers.** Equivalence between vector convergence in distribution and convergence of all unit projections.

**Statement.**
**Theorem 8.4 Cramér-Wold Device** $Z _ {n} \xrightarrow[d]{ } Z$ if and only if $\lambda^{\prime} Z _ {n} \xrightarrow[d]{ } \lambda^{\prime} Z$ for every $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$.

**Proof.**
By Lévy's Continuity Theorem (Theorem 8.1), $Z _ {n} \xrightarrow[d]{ } Z$ if and only if $𝔼\left[\exp \left(i s^{\prime} Z _ {n}\right)\right] \rightarrow$ $𝔼\left[\exp \left(i s^{\prime} Z\right)\right]$ for every $s \in ℝ^{k}$. We can write $s=t \lambda$ where $t \in ℝ$ and $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$. Thus the convergence holds if and only if $𝔼\left[\exp \left(i t \lambda^{\prime} Z _ {n}\right)\right] \rightarrow 𝔼\left[\exp \left(i t \lambda^{\prime} Z\right)\right]$ for every $t \in ℝ$ and $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$. Again by Lévy's Continuity Theorem, this holds if and only if $\lambda^{\prime} Z _ {n} \xrightarrow[d]{ } \lambda^{\prime} Z$ for every $\lambda \in ℝ^{k}$ and with $\lambda^{\prime} \lambda=1$.

**Note (addendum).** The proof cites Theorem 8.1 for the statement that $Z _ {n} \xrightarrow[d]{ } Z$ if and only if $𝔼\left[\exp \left(i s^{\prime} Z _ {n}\right)\right] \rightarrow 𝔼\left[\exp \left(i s^{\prime} Z\right)\right]$ for every $s \in ℝ^{k}$: an equivalence, for random vectors, in terms of characteristic functions. Theorem 8.1 as printed is one-directional ("if"), for scalars, and in terms of the moment generating functions $𝔼\left[\exp \left(t Z _ {n}\right)\right]$. The proof therefore rests on the characteristic-function form of Lévy's continuity theorem, which the chapter does not state.

**Note (addendum).** Mathematical completion: Assume $k \ge 1$ (so the unit sphere $𝕊^{k-1} = \lbrace\lambda \in ℝ^k : \lambda^{\prime}\lambda = 1\rbrace$ is nonempty) and $Z _ n, Z$ are $ℝ^k$-valued random vectors. Restricting to $\lambda \in 𝕊^{k-1}$ is equivalent to requiring $s^{\prime}Z _ n \xrightarrow{d} s^{\prime}Z$ for every $s \in ℝ^k$ (cf. Davidson (1994, Theorem 25.5)): for $s \ne 0$ set $t = \Vert s\Vert \gt 0$ and $\lambda = s/\Vert s\Vert \in 𝕊^{k-1}$ so $s = t\lambda$, while for $s = 0$ set $t = 0$ and $\lambda = e _ 1 \in 𝕊^{k-1}$ so $s = 0 \cdot e _ 1$. To supply the multivariate characteristic-function Lévy Continuity Theorem invoked in the proof (in place of the scalar MGF `Theorem 8.1`), apply van der Vaart (1998, Theorem 2.13) and van der Vaart (1998, Lemma 2.15): ($\implies$) if $Z _ n \xrightarrow{d} Z$, applying the Portmanteau characterization (`Definition 8.1`, van der Vaart (1998, Lemma 2.2)) to the bounded continuous maps $x \mapsto \cos(s^{\prime}x)$ and $x \mapsto \sin(s^{\prime}x)$ gives $\varphi _ {Z _ n}(s) := 𝔼[e^{is^{\prime}Z _ n}] \to 𝔼[e^{is^{\prime}Z}] =: \varphi _ Z(s)$ for all $s \in ℝ^k$ (or directly $\lambda^{\prime}Z _ n \xrightarrow{d} \lambda^{\prime}Z$ via `Theorem 8.6` since $x \mapsto \lambda^{\prime}x$ is continuous); ($\Longleftarrow$) conversely, if $\lambda^{\prime}Z _ n \xrightarrow{d} \lambda^{\prime}Z$ for all $\lambda \in 𝕊^{k-1}$, the $k = 1$ Portmanteau step gives $\varphi _ {Z _ n}(t\lambda) = 𝔼[e^{it(\lambda^{\prime}Z _ n)}] \to 𝔼[e^{it(\lambda^{\prime}Z)}] = \varphi _ Z(t\lambda)$ for all $t \in ℝ$ and $\lambda \in 𝕊^{k-1}$, hence $\varphi _ {Z _ n}(s) \to \varphi _ Z(s)$ for all $s \in ℝ^k$. For each coordinate $j = 1, \dots, k$ and ${\delta \gt 0}$, Fubini's theorem (`Theorem A.23`) gives $ℙ(\vert e _ j^{\prime}Z _ n\vert \gt 2/\delta) \le \delta^{-1}\int _ {-\delta}^{\delta}\mathop{\mathrm{Re}}\nolimits(1 - \varphi _ {Z _ n}(te _ j))\thinspace dt \to \delta^{-1}\int _ {-\delta}^{\delta}\mathop{\mathrm{Re}}\nolimits(1 - \varphi _ Z(te _ j))\thinspace dt$, which is arbitrarily small for small ${\delta \gt 0}$ by continuity of $\varphi _ Z$ at ${0}$; hence each marginal $\lbrace e _ j^{\prime}Z _ n\rbrace$ and therefore $\lbrace Z _ n\rbrace$ on $ℝ^k$ is uniformly tight, and by van der Vaart (1998, Theorem 2.4) and van der Vaart (1998, Lemma 2.15) every subsequential weak limit has characteristic function $\varphi _ Z$ and law equal to that of $Z$, yielding $Z _ n \xrightarrow{d} Z$. Convergence along *all* directions $\lambda \in 𝕊^{k-1}$ is essential: marginal convergence $e _ j^{\prime}Z _ n \xrightarrow{d} e _ j^{\prime}Z$ ($1 \le j \le k$) fails to imply $Z _ n \xrightarrow{d} Z$ (for independent $U, V \sim \mathrm{N}(0, 1)$, $Z _ n = (U, U)^{\prime}$ and $Z = (U, V)^{\prime}$ share $\mathrm{N}(0, 1)$ marginals, yet $2^{-1/2}(1, -1)Z _ n = 0 \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} \mathrm{N}(0, 1){}$).

**Note.** Section 8.8 Multivariate Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 185-185; proof lines 450-450; manuscript p. 170.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L52-L89)

---

### Theorem 8.5

**Depends on:** Theorem 8.3, Theorem 8.4

**Regime.** i.i.d. random vectors with finite second norm moment.

**Delivers.** Multivariate normal limit for the centered and scaled sample mean with covariance Σ.

**Statement.**
**Theorem 8.5 Multivariate Lindeberg-Lévy Central Limit Theorem** If $X _ {i} \in ℝ^{k}$ are i.i.d. and $𝔼\Vert X\Vert^{2}\lt\infty$ then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

where $\mu=𝔼[X]$ and $\Sigma=𝔼\left[(X-\mu)(X-\mu)^{\prime}\right]$.

**Proof.**
Set $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$ and define $U _ {i}=\lambda^{\prime}\left(X _ {i}-\mu\right)$. The $U _ {i}$ are i.i.d. with $𝔼\left[U^{2}\right]=$ $\lambda^{\prime} \Sigma \lambda\lt\infty$. By Theorem 8.3,

$$
    \lambda^{\prime} \sqrt{n}\left(\bar{X} _ {n}-\mu\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \lambda^{\prime} \Sigma \lambda\right) .
$$

Notice that if $Z \sim \mathrm{\nobreakspace N}(0, \Sigma)$ then $\lambda^{\prime} Z \sim \mathrm{\nobreakspace N}\left(0, \lambda^{\prime} \Sigma \lambda\right)$. Thus

$$
    \lambda^{\prime} \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\longrightarrow} \lambda^{\prime} Z .
$$

Since this holds for all $\lambda$, the conditions of Theorem 8.4 are satisfied and we deduce that

$$
    \sqrt{n}\left(\bar{X} _ {n}-\mu\right) \underset{d}{\longrightarrow} Z \sim \mathrm{\nobreakspace N}(0, \Sigma)
$$

as stated.

**Note (addendum).** Mathematical completion: Here $\Vert x\Vert = (x^{\prime}x)^{1/2}$ on $ℝ^k$ ($k \ge 1$; cf. `hansen_2022_econometrics :: Theorem 6.3` and van der Vaart (1998, Example 2.18)). Since $\vert X _ j\vert \le \Vert X\Vert$ and $\vert(X _ j - \mu _ j)(X _ \ell - \mu _ \ell)\vert \le \Vert X - \mu\Vert^2$ with $𝔼\Vert X\Vert \le (𝔼\Vert X\Vert^2)^{1/2} \lt \infty$ and $𝔼\Vert X - \mu\Vert^2 = 𝔼\Vert X\Vert^2 - \Vert\mu\Vert^2 \lt \infty$ by Cauchy–Schwarz, $𝔼\Vert X\Vert^2 \lt \infty$ ensures that $\mu = 𝔼[X] \in ℝ^k$ and every entry of $\boldsymbol{\Sigma} = 𝔼[(X - \mu)(X - \mu)^{\prime}] \in ℝ^{k \times k}$ are finite, with $\boldsymbol{\Sigma}$ symmetric positive semidefinite ($\boldsymbol{\Sigma} \ge 0$, since $\lambda^{\prime}\boldsymbol{\Sigma}\lambda = 𝔼[(\lambda^{\prime}(X - \mu))^2] \ge 0$). Crucially, $\boldsymbol{\Sigma}$ need not be strictly positive definite ($\det\boldsymbol{\Sigma} = 0$ is permitted; see `hansen_2022_econometrics :: Result (6.4 singular covariance in the CLT)`): when $\mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Sigma}) = r \lt k$, $\mathrm{N}(0, \boldsymbol{\Sigma})$ admits no Lebesgue density on $ℝ^k$ (`Theorem 5.11` does not apply) and is defined constructively via `Definition 5.5` (and Bass (2024, Definition (jointly normal)), van der Vaart (1998, Example 2.14)) as the law of $\boldsymbol{\Sigma}^{1/2}\varepsilon$ with $\varepsilon \sim \mathrm{N}(0, 𝑰 _ k)$ and spectral square root $\boldsymbol{\Sigma}^{1/2} = 𝑸\boldsymbol{\Lambda}^{1/2}𝑸^{\prime}$—equivalently via $\varphi _ Z(s) = \exp(-\frac{1}{2}s^{\prime}\boldsymbol{\Sigma}s)$ ($s \in ℝ^k$)—supported on the $r$-dimensional subspace $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Sigma}) = (\ker\boldsymbol{\Sigma})^{\perp} \subsetneq ℝ^k$. Under `Definition 5.5` and `Theorem 5.15`, $\lambda^{\prime}Z \sim \mathrm{N}(0, \lambda^{\prime}\boldsymbol{\Sigma}\lambda)$ holds for every $\lambda \in ℝ^k$: if $\lambda \notin \ker(\boldsymbol{\Sigma})$, $\lambda^{\prime}\boldsymbol{\Sigma}\lambda \gt 0$; if $\lambda \in \ker(\boldsymbol{\Sigma})$, $𝔼[U _ i^2] = \lambda^{\prime}\boldsymbol{\Sigma}\lambda = 0$ forces $U _ i = 0$ a.s. and $n^{-1/2}\sum _ {i=1}^n U _ i = 0 \xrightarrow{d} \delta _ 0 = \mathrm{N}(0, 0) \stackrel{d}{=} \lambda^{\prime}Z$. By contrast, forming the standardized limit $\boldsymbol{\Sigma}^{-1/2}\sqrt{n}(\bar{X} _ n - \mu) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ k)$ (cf. Davidson (1994, Theorem 25.6)) or $n(\bar{X} _ n - \mu)^{\prime}\boldsymbol{\Sigma}^{-1}(\bar{X} _ n - \mu) \xrightarrow{d} \chi _ k^2$ additionally requires strict positive definiteness $\boldsymbol{\Sigma} \gt 0$ ($\det\boldsymbol{\Sigma} \gt 0$).

**Note.** Section 8.8 Multivariate Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 191-197; proof lines 452-470; manuscript p. 170.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L91-L109)

---

### Theorem 8.6

**Depends on:** Definition 8.1

**Regime.** Convergence in distribution, with probability zero on the discontinuity set of the transformation under the limit law. No moment condition.

**Delivers.** Convergence in distribution after applying the transformation.

**Statement.**
**Theorem 8.6 Continuous Mapping Theorem (CMT)** If $Z _ {n} \xrightarrow[d]{ } Z$ as $n \rightarrow \infty$ and $h: ℝ^{m} \rightarrow ℝ^{k}$ has the set of discontinuity points $D _ {h}$ such that $ℙ\left[Z \in D _ {h}\right]=0$, then $h\left(Z _ {n}\right) \xrightarrow[d]{ } h(Z)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "We do not provide a proof as the details are rather advanced. See Theorem 2.3 of van der Vaart (1998)."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): (1) *Measurability and sharp condition*: Assume $Z _ n : (\Omega _ n, ℱ _ n, ℙ _ n) \to ℝ^m$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^m$ ($m, k \ge 1$) are Borel measurable and $h : ℝ^m \to ℝ^k$ is $(ℬ(ℝ^m), ℬ(ℝ^k))$-measurable so that $h(Z _ n)$ and $h(Z)$ are random vectors (cf. `hansen_2022_econometrics :: Theorem 6.7`). For any map $h : ℝ^m \to ℝ^k$, each oscillation level set $S _ r := \lbrace x \in ℝ^m : \inf _ {\delta \gt 0}\sup _ {y, z \in B(x, \delta)}\Vert h(y) - h(z)\Vert \ge 1/r\rbrace$ is closed (if $x \notin S _ r$, some ball $B(x, \delta)$ has oscillation $\lt 1/r$, hence every $x^{\prime} \in B(x, \delta/2)$ satisfies $B(x^{\prime}, \delta/2) \subseteq B(x, \delta)$ and $x^{\prime} \notin S _ r$), so $D _ h = \bigcup _ {r=1}^{\infty} S _ r$ is an $F _ \sigma$ Borel set ($D _ h \in ℬ(ℝ^m)$; Billingsley (1999, Definition M10)). The condition $ℙ(Z \in D _ h) = 0$ is sharp: for $Z _ n = 1/n \xrightarrow{d} 0 = Z$ and $h(x) = \mathbb{1}\lbrace x \gt 0\rbrace$, $D _ h = \lbrace0\rbrace$ has $ℙ(Z \in D _ h) = 1$ and $h(Z _ n) = 1 \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = h(Z)$. (2) *Complete proof* following van der Vaart (1998, Theorem 2.3) and Billingsley (1999, Theorem 2.7) (cf. Davidson (1994, Corollary 22.12)): By the Portmanteau closed-set characterization (van der Vaart (1998, Lemma 2.2) and Billingsley (1999, Theorem 2.1); `Definition 8.1`), $h(Z _ n) \xrightarrow{d} h(Z)$ holds iff $\limsup _ {n \to \infty}ℙ(h(Z _ n) \in F) \le ℙ(h(Z) \in F)$ for every closed set $F \subseteq ℝ^k$. Fix $F \subseteq ℝ^k$ closed and take any $x \in \overline{h^{-1}(F)}$, so $x _ j \to x$ for some sequence $x _ j \in h^{-1}(F)$ ($h(x _ j) \in F$). Either $x \in D _ h$, or $h$ is continuous at $x$ so $h(x _ j) \to h(x) \in F$ (since $F$ is closed), whence $x \in h^{-1}(F)$; this proves $\overline{h^{-1}(F)} \subseteq h^{-1}(F) \cup D _ h$. Applying Portmanteau to $Z _ n \xrightarrow{d} Z$ on the closed set $\overline{h^{-1}(F)}$ and using $ℙ(Z \in D _ h) = 0$ gives $\limsup _ {n \to \infty}ℙ(h(Z _ n) \in F)$ ${} = \limsup _ {n \to \infty}ℙ(Z _ n \in h^{-1}(F))$ ${} \le \limsup _ {n \to \infty}ℙ(Z _ n \in \overline{h^{-1}(F)})$ ${} \le ℙ(Z \in \overline{h^{-1}(F)})$ ${} \le ℙ(Z \in h^{-1}(F)) + ℙ(Z \in D _ h)$ ${} = ℙ(h(Z) \in F)$. (By van der Vaart (1998, Theorem 2.3), the same condition $ℙ(Z \in D _ h) = 0$ also preserves $Z _ n \xrightarrow{p} Z$ and $Z _ n \overset{\text{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$ on a common probability space, generalizing `Theorem 7.7`.)

**Note.** The chapter also calls this the Mann-Wald Theorem. Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 207-207; manuscript p. 170.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L113-L127)

---

[Next part](part_02.md)
