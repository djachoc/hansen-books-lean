[Probability and Statistics: records](../README.md) / [`ch11`](../ch11.md) / part 3 of 3

### Result (11.12 pointwise EDF consistency)

**Depends on:** Definition (11.12 empirical distribution function), Theorem 7.4

**Regime.** i.i.d. random vectors and fixed evaluation point, with bounded indicator summands.

**Delivers.** Pointwise convergence in probability of the EDF to the population distribution function.

**Statement.**
The EDF $F _ {n}(x)$ is a consistent estimator of the distribution function $F(x)$.

**Proof.**
To see this, note that for any $x \in ℝ^{m}, \mathbb{1}\left\lbrace X _ {i} \leq x\right\rbrace$ is a bounded i.i.d. random variable with expectation $F(x)$. Thus by the WLLN (Theorem 7.4), $F _ {n}(x) \xrightarrow[p]{ } F(x)$.

**Note (addendum).** Mathematical completion: Because $\vert\mathbb{1}\lbrace X _ {i} \le x\rbrace\vert \le 1 \in L^{1}$, Theorem 7.12 (SLLN) strengthens pointwise consistency to $F _ {n}(x) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} F(x)$ (and $F _ {n}(x-) := \frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \lt x\rbrace \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} F(x-) := ℙ[X \lt x]$) for every $x \in ℝ^{m}$. For $m = 1$, right-continuity gives measurability $\sup _ {x \in ℝ}\vert F _ {n}(x) - F(x)\vert = \sup _ {q \in ℚ}\vert F _ {n}(q) - F(q)\vert$, and pointwise SLLN strengthens uniformly to the strong Glivenko-Cantelli theorem $\sup _ {x \in ℝ}\vert F _ {n}(x) - F(x)\vert \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ without any continuity assumption on $F$ (van der Vaart (1998, Theorem 19.1); strengthening Theorem 18.1): fix $K \ge 2$ and set $x _ {k} := \inf\lbrace x \in ℝ : F(x) \ge k/K\rbrace \in ℝ$ for $1 \le k \le K - 1$, with $x _ {0} := -\infty$ and $x _ {K} := +\infty$. By right-continuity of $F$ and definition of the infimum (van der Vaart (1998, Lemma 21.1)), $F(x _ {k-1}) \ge (k-1)/K$ for $k \ge 2$ ($F(x _ {0}) = 0$) while $F(x _ {k}-) \le k/K$ for $k \le K - 1$ ($F(x _ {K}-) = 1$), so on every nonempty open interval $(x _ {k-1}, x _ {k})$ we have $F(x _ {k}-) - F(x _ {k-1}) \le 1/K$ even if $F$ has jump atoms at $x _ {k-1}$ or $x _ {k}$. For any $x \in (x _ {k-1}, x _ {k})$, monotonicity gives $F _ {n}(x) - F(x) \le F _ {n}(x _ {k}-) - F(x _ {k-1}) \le [F _ {n}(x _ {k}-) - F(x _ {k}-)] + 1/K$ and $F _ {n}(x) - F(x) \ge F _ {n}(x _ {k-1}) - F(x _ {k}-) \ge [F _ {n}(x _ {k-1}) - F(x _ {k-1})] - 1/K$, whence $\sup _ {x \in ℝ}\vert F _ {n}(x) - F(x)\vert \le \Delta _ {n,K} + 1/K$ where $\Delta _ {n,K} := \max _ {1 \le k \le K-1}\max(\vert F _ {n}(x _ {k}) - F(x _ {k})\vert, \vert F _ {n}(x _ {k}-) - F(x _ {k}-)\vert) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ by Theorem 7.12; intersecting over all $K \ge 2$ proves $\sup _ {x \in ℝ}\vert F _ {n}(x) - F(x)\vert \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$. Non-asymptotically, the Dvoretzky-Kiefer-Wolfowitz-Massart inequality (Massart (1990, Corollary 1); Kosorok (2008, Theorem 11.6)) yields $ℙ[\sup _ {x \in ℝ}\vert F _ {n}(x) - F(x)\vert \gt \epsilon] \le 2e^{-2n\epsilon^{2}}$ for all $n \ge 1, \epsilon \gt 0$, while in any dimension $m \ge 1$, replacing one $X _ {i}$ changes $\Vert F _ {n} - F\Vert _ {\infty}$ by at most ${1}/n$, so the bounded-differences inequality of Boucheron, Lugosi, and Massart (2013, Theorem 6.2) gives $ℙ[\Vert F _ {n} - F\Vert _ {\infty} - 𝔼\Vert F _ {n} - F\Vert _ {\infty} \gt t] \le e^{-2nt^{2}}$ for all $t \gt 0$.

**Note.** The same paragraph applies the weak law to indicators of the lower orthant. Section 11.12 Empirical Distribution Function. Source passage: Ch_11/Ch_11.md, lines 895-895; proof lines 896-896; manuscript p. 241.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L40-L83). Also: [`result_11_12_pointwise_edf_consistency_1d`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L85-L128)

---

### Theorem 11.5

**Depends on:** Definition (11.12 empirical distribution function), Exercise 11.11

**Regime.** i.i.d. random vectors, fixed evaluation point, no moment condition on X.

**Delivers.** Pointwise normal limit of the centered EDF with variance F(x)(1−F(x)).

**Statement.**
**Theorem 11.5** If $X _ {i} \in ℝ^{m}$ are i.i.d. then for any $x \in ℝ^{m}$, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(F _ {n}(x)-F(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, F(x)(1-F(x))) .
$$

**Proof.** Not proved in source. Exercise 11.11 says: “Prove Theorem 11.5.”

**Note (addendum).** Mathematical completion (omitted proof of pointwise EDF asymptotic normality): Fix $x \in ℝ^{m}$ and set $Y _ {i} := \mathbb{1}\lbrace X _ {i} \le x\rbrace$ for $i = 1, \dots, n$. Because $X _ {1}, \dots, X _ {n}$ are i.i.d. and $\prod _ {j=1}^{m}(-\infty, x _ {j}]$ is Borel measurable, $Y _ {1}, \dots, Y _ {n}$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(F(x))$ random variables (`Result (6.2 transformations of an i.i.d. sample)`, `Result (3.2 Bernoulli moments)`) with $𝔼[Y _ {i}] = F(x)$, $𝔼[Y _ {i}^{2}] = F(x) \le 1 \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[Y _ {i}] = F(x) - F(x)^{2} = F(x)(1 - F(x))$, and $F _ {n}(x) = \bar{Y} _ {n}$. When $0 \lt F(x) \lt 1$, Theorem 8.3 directly yields $\sqrt{n}(F _ {n}(x) - F(x)) \xrightarrow{d} \mathrm{N}(0, F(x)(1 - F(x)))$. At the degenerate boundary values $F(x) \in \lbrace0, 1\rbrace$, $ℙ[Y _ {i} = F(x)] = 1$ for every $i$, so $\sqrt{n}(F _ {n}(x) - F(x)) = 0$ almost surely for all $n$ and converges trivially to the point mass $\delta _ {0} = \mathrm{N}(0, 0)$ (`Result (8.2 convergence to a constant)`). By `Result (11.12 pointwise EDF consistency)` and Theorem 7.7, $F _ {n}(x)(1 - F _ {n}(x)) \xrightarrow{p} F(x)(1 - F(x))$ consistently estimates the asymptotic variance. More generally, for any $x^{(1)}, \dots, x^{(L)} \in ℝ^{m}$, applying Theorem 8.5 to $(\mathbb{1}\lbrace X _ {i} \le x^{(1)}\rbrace, \dots, \mathbb{1}\lbrace X _ {i} \le x^{(L)}\rbrace)^{\prime}$ gives joint convergence to $\mathrm{N}(0, 𝑪)$ with $C _ {ab} = F(x^{(a)} \wedge x^{(b)}) - F(x^{(a)})F(x^{(b)})$, and for $m = 1$ Donsker's theorem (Theorem 18.8; van der Vaart (1998, Theorem 19.3)) strengthens this to functional convergence $\sqrt{n}(F _ {n} - F) \rightsquigarrow 𝔾 _ {F}$ in $\ell^{\infty}(ℝ)$.

**Note.** Exercise 11.11 is marked UNVERIFIED (an exercise posed without a solution). Section 11.12 Empirical Distribution Function. Source passage: Ch_11/Ch_11.md, lines 899-903; manuscript p. 241.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L141-L206)

---

### Definition 11.2

**Depends on:** none

**Statement.**
**Definition 11.2** For any $\alpha \in(0,1]$ the $\alpha^{t h}$ quantile of a distribution $F(x)$ is $q(\alpha)=\inf \lbrace x: F(x) \geq \alpha\rbrace$.

**Note (addendum).** Mathematical completion: For every $\alpha \in (0, 1)$, $\lim _ {x \to -\infty}F(x) = 0 \lt \alpha \lt 1 = \lim _ {x \to +\infty}F(x)$ (Theorem 2.2) ensures $\lbrace x \in ℝ : F(x) \ge \alpha\rbrace$ is nonempty and bounded below, so $q(\alpha) \in ℝ$ is finite; right-continuity of $F$ implies the infimum is attained with $F(q(\alpha)-) \le \alpha \le F(q(\alpha))$ and establishes the Galois switching equivalence $q(\alpha) \le x \iff \alpha \le F(x)$ for all $x \in ℝ$ (van der Vaart (1998, Lemma 21.1); cf. `hansen_2022_econometrics :: Definition (24.4 quantile and quantile operator)` and `hansen_2022_econometrics :: Theorem 24.2`), with $\alpha \mapsto q(\alpha)$ nondecreasing and left-continuous on $(0, 1)$. Note a subtle correction to the commentary following the definition: exact equality $F(q(\alpha)) = \alpha$ holds iff $\alpha$ lies in the range of $F$ (automatic when $F$ is *continuous* at $q(\alpha){}$), whereas *strict increase* of $F$ alone does not imply $F(q(\alpha)) = \alpha$ if $F$ has jump atoms (for $F(x) = \frac{1}{2}\Phi(x) + \frac{1}{2}\mathbb{1}\lbrace x \ge 0\rbrace$, $F$ is strictly increasing on all of $ℝ$ yet $q(0.5) = 0$ has $F(0) = 0.75 \gt 0.5$; strict increase instead gives $q(F(x)) = x$ for all $x \in ℝ$ by van der Vaart (1998, Lemma 21.1)). At $\alpha = 1$, $q(1) \in ℝ$ is finite if and only if $X$ is bounded above almost surely ($\exists M \in ℝ$ with $F(M) = 1$); otherwise $\lbrace x \in ℝ : F(x) \ge 1\rbrace = \emptyset$ and $q(1) = +\infty$ in $[-\infty, +\infty]$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 909-909; manuscript p. 241.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (11.13 percentiles)

**Depends on:** Definition 11.2

**Statement.**
A related concept are **percentiles** which are expressed in terms of percentages. For any $\alpha$ the $\alpha^{t h}$ quantile and $100 \alpha^{t h}$ percentile are identical.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 914-914; manuscript p. 241.

---

### Definition (11.13 empirical quantile)

**Depends on:** Definition 11.2, Definition (11.12 empirical distribution function)

**Statement.**
The empirical analog of $q(\alpha)$ given a univariate sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ is the **empirical quantile**, which is obtained by replacing $F(x)$ with the empirical distribution function $F _ {n}(x)$. Thus

$$
    \widehat{q}(\alpha)=\inf \left\lbrace x: F _ {n}(x) \geq \alpha\right\rbrace .
$$

**Note (addendum).** Mathematical completion: For every nonempty sample $\lbrace X _ {1}, \dots, X _ {n}\rbrace \subset ℝ$ ($n \ge 1$) and every $\alpha \in (0, 1]$ (including $\alpha = 1$, since $F _ {n}(\max _ {i}X _ {i}) = 1$), the set $\lbrace x \in ℝ : F _ {n}(x) \ge \alpha\rbrace$ is nonempty and bounded below by $\min _ {i}X _ {i}$, and right-continuity of $F _ {n}$ ensures the infimum is attained with the exact sample Galois equivalence $\widehat{q}(\alpha) \le x \iff \alpha \le F _ {n}(x)$ for all $x \in ℝ$ (van der Vaart (1998, Lemma 21.1); for $\alpha \in (0, 1)$, $\widehat{q}(\alpha)$ is the smallest minimizer of the sample check loss $n^{-1}\sum _ {i=1}^{n}\rho _ {\alpha}(X _ {i} - \theta)$ in `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)` with $X _ {i} \equiv 1$).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 924-928; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 11.6

**Depends on:** Definition (11.13 empirical quantile)

**Regime.** Any univariate sample, with the empirical quantile level in (0,1].

**Delivers.** Exact representation of the empirical quantile by the order statistic at the ceiling of nα.

**Statement.**
**Theorem 11.6** $\hat{q}(\alpha)=X _ {(j)}$, where $j=\lceil n \alpha\rceil$.

**Proof.**
It turns out that this can be written as the $j^{t h}$ order statistic $X _ {(j)}$ of the sample. (The $j^{t h}$ ordered sample value; see Section 6.16.) Then $F _ {n}\left(X _ {(j)}\right) \geq j / n$ with equality if the sample values are unique. Set $j=\lceil n \alpha\rceil$, the value $n \alpha$ rounded up to the nearest integer (also known as the ceiling function). Thus $F _ {n}\left(X _ {(j)}\right) \geq$ $j / n \geq \alpha$. For any $x\lt X _ {(j)}, F _ {n}(x) \leq(j-1) / n\lt\alpha$. As asserted, we see that $X _ {(j)}$ is the $\alpha^{t h}$ empirical quantile.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $\alpha \in (0, 1]$, so $j = \lceil n\alpha \rceil \in \lbrace1, \dots, n\rbrace$ satisfies $(j - 1)/n \lt \alpha \le j/n$, and sort the sample via a permutation $\pi$ with $X _ {(1)} = X _ {\pi(1)} \le \dots \le X _ {(n)} = X _ {\pi(n)}$ (`Definition 6.12`; each map $(x _ {1}, \dots, x _ {n}) \mapsto x _ {(j)} = \min _ {\vert I\vert=j}\max _ {i \in I}x _ {i}$ is continuous and hence Borel measurable on $ℝ^{n}$). Both inequalities in the proof hold even when sample ties occur: for $r \in \lbrace1, \dots, j\rbrace$ we have $X _ {\pi(r)} \le X _ {(j)}$, so at least $j$ observations satisfy $X _ {i} \le X _ {(j)}$, giving $F _ {n}(X _ {(j)}) \ge j/n \ge \alpha$ and hence $\widehat{q}(\alpha) \le X _ {(j)}$; conversely, for any $x \lt X _ {(j)}$, all $n - j + 1$ indices $r \in \lbrace j, \dots, n\rbrace$ satisfy $X _ {\pi(r)} \ge X _ {(j)} \gt x$, leaving at most $n - (n - j + 1) = j - 1$ observations with $X _ {i} \le x$, so $F _ {n}(x) \le (j - 1)/n \lt \alpha$ and therefore $\widehat{q}(\alpha) \ge X _ {(j)}$.

**Note.** The preceding paragraph defines the order statistic and compares the empirical distribution function at and below it. Order statistics are introduced in Section 6.16. Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 932-932; proof lines 930-930; manuscript p. 242.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L266-L318)

---

### Result (11.13 quantile equivariance)

**Depends on:** Definition 11.2, Definition (11.13 empirical quantile)

**Regime.** Univariate quantiles, with a nondecreasing transformation as stated in the text.

**Delivers.** Transformation rule for population and sample quantiles.

**Statement.**
A useful property of quantiles and sample quantiles is that they are **equivariant to monotone transformations**. Specifically, let $h(\cdot): ℝ \rightarrow ℝ$ be nondecreasing and set $W=h(Y)$. Let $q^{y}(\alpha)$ and $q^{w}(\alpha)$ be the quantile functions of $Y$ and $W$. The equivariance property is $q^{w}(\alpha)=h\left(q^{y}(\alpha)\right)$. That is, the quantiles of $W$ are the transformations of the quantiles of $Y$. For example, the $\alpha^{t h}$ quantile of $\log (X)$ is the log of the $\alpha^{t h}$ quantile of $X$.

**Proof.** Not proved in source.

**Note (addendum).** The statement claims population quantile equivariance qʷ(α) = h(qʸ(α)) for every nondecreasing h, whereas under Definition 11.2 equivariance requires h to be left-continuous (for example, continuous) as well as nondecreasing. For Y ∼ Uniform[0, 1] and h(y) = 𝟙{y ≥ 1/2}, the 0.5 quantile of W = h(Y) is qʷ(0.5) = 0 whereas h(qʸ(0.5)) = h(0.5) = 1.

**Note (addendum).** Mathematical completion (omitted proof of population and sample quantile equivariance): (1) *Population quantiles*: For $\alpha \in (0, 1)$, a nondecreasing map $h : ℝ \to ℝ$ satisfies $q^{h(Y)}(\alpha) = h(q^{Y}(\alpha))$ for all random variables $Y$ *if and only if* $h$ is **left-continuous** (cf. `hansen_2022_econometrics :: Result (24.4 monotone equivariance of conditional quantiles)`). *Necessity* (even for strictly increasing $h$): if nondecreasing $h$ fails left-continuity at $y _ {0}$, so $L := \lim _ {y \uparrow y _ {0}}h(y) \lt h(y _ {0})$ (for instance $h(y) = y + \mathbb{1}\lbrace y \ge y _ {0}\rbrace$, which is strictly increasing, or $h(y) = \mathbb{1}\lbrace y \ge y _ {0}\rbrace$), then for $Y \sim \mathop{\mathrm{Uniform}}\nolimits[y _ {0} - \alpha, y _ {0} + 1 - \alpha]$ we have $q^{y}(\alpha) = y _ {0}$ yet $F _ {W}(L) = ℙ[Y \lt y _ {0}] = \alpha$, forcing $q^{w}(\alpha) \le L \lt h(y _ {0}) = h(q^{y}(\alpha))$. *Sufficiency via Galois adjoint*: Assume $h$ is nondecreasing and left-continuous, and define $h^{\sharp}(w) := \sup\lbrace y \in ℝ : h(y) \le w\rbrace \in [-\infty, +\infty]$ ($\sup\emptyset = -\infty$). Left-continuity of $h$ ensures that whenever $h^{\sharp}(w) \in ℝ$ is finite, $h(h^{\sharp}(w)) \le w$, yielding the exact Galois equivalence $h(y) \le w \iff y \le h^{\sharp}(w)$ for all $y, w \in ℝ$. With $F _ {Y}(-\infty) := 0 \lt \alpha$ and $F _ {Y}(+\infty) := 1 \ge \alpha$, $F _ {W}(w) = ℙ[h(Y) \le w] = ℙ[Y \le h^{\sharp}(w)] = F _ {Y}(h^{\sharp}(w))$; chaining with van der Vaart (1998, Lemma 21.1) gives $q^{w}(\alpha) \le w \iff \alpha \le F _ {Y}(h^{\sharp}(w)) \iff q^{y}(\alpha) \le h^{\sharp}(w) \iff h(q^{y}(\alpha)) \le w$ for all $w \in ℝ$, proving $q^{w}(\alpha) = h(q^{y}(\alpha))$. (2) *Sample quantiles*: For the Type 1 order-statistic quantile of Theorem 11.6 ($\alpha \in (0, 1]$), $\widehat{q}^{w}(\alpha) = h(\widehat{q}^{y}(\alpha))$ holds for *every* nondecreasing $h$ without requiring left-continuity, because $Y _ {(1)} \le \dots \le Y _ {(n)} \implies h(Y _ {(1)}) \le \dots \le h(Y _ {(n)})$ gives $W _ {(j)} = h(Y _ {(j)})$ at $j = \lceil n\alpha \rceil$, whereas interpolated Types 2, 5, and 7 in `Definition (11.13 quantile estimator types)` preserve only affine increasing maps $h(y) = a + b y$ ($b \gt 0$). (3) For $h(x) = \log x$ defined on $(0, \infty)$, equivariance requires $ℙ[X \gt 0] = 1$, on which $\log$ is continuous and strictly increasing.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 938-938; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L431-L447). Also: [`result_11_13_quantile_equivariance_iff`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L449-L533), [`result_11_13_quantile_equivariance_part1`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L333-L411), [`result_11_13_quantile_equivariance_part2`](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L413-L429)

---

### Theorem 11.7

**Depends on:** Definition (11.13 empirical quantile), Theorem 11.8, Definition 11.2

**Regime.** Strict increase at the population quantile. The source invokes the i.i.d. result of Theorem 11.8.

**Delivers.** Convergence in probability of the sample quantile to the population quantile.

**Statement.**
**Theorem 11.7** If $F(x)$ is strictly increasing at $q(\alpha)$ then $\widehat{q}(\alpha) \xrightarrow[p]{ } q(\alpha)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: “Theorem 11.7 is a special case of Theorem 11.8 presented below so its proof is omitted.”

**Note (addendum).** Mathematical completion (omitted proof of sample quantile consistency): Assume $X _ {1}, \dots, X _ {n} \in ℝ$ are i.i.d. with CDF $F$, $\alpha \in (0, 1)$, and $q(\alpha)$ is the unique population $\alpha$-quantile in the sense that $F(q(\alpha) - \epsilon) \lt \alpha \lt F(q(\alpha) + \epsilon)$ for every ${\epsilon \gt 0}$ (equivalently $q^{+}(\alpha) = q(\alpha)$ in `Definition (11.13 quantile interval)`, which holds whenever $F(q(\alpha)) \lt F(q(\alpha) + \epsilon)$ for all ${\epsilon \gt 0}$ since $F(q(\alpha) - \epsilon) \lt \alpha \le F(q(\alpha))$ always holds by Definition 11.2; note that a discrete jump strictly straddling $\alpha$ with $F(q(\alpha)-) \lt \alpha \lt F(q(\alpha))$ also satisfies this condition, whereas a flat plateau $F \equiv \alpha$ on $[q(\alpha), q^{+}(\alpha)]$ with $q(\alpha) \lt q^{+}(\alpha)$ causes $\widehat{q}(\alpha)$ to fail point consistency; cf. `hansen_2022_econometrics :: Theorem 24.3`). *Direct proof* (cf. van der Vaart (1998, Lemma 21.1) and van der Vaart (1998, Lemma 21.2)): Fix ${\epsilon \gt 0}$, so $\eta _ {1} := \alpha - F(q(\alpha) - \epsilon) \gt 0$ and $\eta _ {2} := F(q(\alpha) + \epsilon / 2) - \alpha \gt 0$. By the sample Galois equivalence $\widehat{q}(\alpha) \le x \iff \alpha \le F _ {n}(x)$, we have $\lbrace\widehat{q}(\alpha) \lt q(\alpha) - \epsilon\rbrace \subseteq \lbrace\widehat{q}(\alpha) \le q(\alpha) - \epsilon\rbrace = \lbrace F _ {n}(q(\alpha) - \epsilon) - F(q(\alpha) - \epsilon) \ge \eta _ {1}\rbrace$ and $\lbrace\widehat{q}(\alpha) \gt q(\alpha) + \epsilon\rbrace \subseteq \lbrace\widehat{q}(\alpha) \gt q(\alpha) + \epsilon / 2\rbrace = \lbrace F(q(\alpha) + \epsilon / 2) - F _ {n}(q(\alpha) + \epsilon / 2) \gt \eta _ {2}\rbrace$. Applying Theorem 7.4 (WLLN) to both bounded indicator averages gives $ℙ[\vert\widehat{q}(\alpha) - q(\alpha)\vert \gt \epsilon] \to 0$ (and applying Theorem 7.12 SLLN across rational $\epsilon \in ℚ _ {\gt0}$ strengthens this to $\widehat{q}(\alpha) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} q(\alpha){}$). *Deduction from Theorem 11.8*: Since $F^{+}(q(\alpha) + \epsilon) \ge F(q(\alpha) + \epsilon / 2) \gt \alpha$ for all ${\epsilon \gt 0}$, we have $q^{+}(\alpha) = q(\alpha)$, and Theorem 11.6 gives $X _ {(j-1)} \le \widehat{q}(\alpha) = X _ {(j)} \le X _ {(j+1)}$ ($j = \lceil n\alpha \rceil$ for $n \gt \max(1/\alpha, 1/(1 - \alpha)){}$), so Theorem 11.8 yields $\widehat{q}(\alpha) \xrightarrow{p} [q(\alpha), q(\alpha)] = \lbrace q(\alpha)\rbrace$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 944-944; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L25-L93)

---

### Definition (11.13 quantile interval)

**Depends on:** Definition 11.2

**Statement.**
While Defintion 11.2 is convenient because it defines quantiles uniquely, it may be more insightful to define the **quantile interval** as the set of solutions to $\alpha=F(q(\alpha))$. To handle this rigorously it is useful to define the left limit version of the probability function $F^{+}(q)=ℙ[X\lt x]$. We can then define the $\alpha^{t h}$ quantile interval as the set of numbers $q$ which satisfy $F^{+}(q) \leq \alpha \leq F(q)$. This equals $\left[q(\alpha), q^{+}(\alpha)\right]$ where $q(\alpha)$ is from Definition 11.2 and $q^{+}(\alpha)=\sup \left\lbrace x: F^{+}(x) \leq \alpha\right\rbrace$. We have the equality $q^{+}(\alpha)=q(\alpha)$ when $F(x)$ is strictly increasing (in both directions) at $q(\alpha)$.

**Note (printed slip).** The left-limit distribution function is printed as F⁺(q) = ℙ[X < x]; read F⁺(q) = ℙ[X < q] (or F⁺(x) = ℙ[X < x]) with the same argument on both sides.

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$ so both $q(\alpha)$ and $q^{+}(\alpha)$ are finite real numbers (at $\alpha = 1$, $q^{+}(1) = +\infty$ if $F^{+}(x) \lt 1$ for all $x \in ℝ$). To prove the asserted identity $\lbrace q \in ℝ : F^{+}(q) \le \alpha \le F(q)\rbrace = [q(\alpha), q^{+}(\alpha)]$: because $F^{+}(x) = ℙ[X \lt x]$ is nondecreasing and left-continuous ($x _ {k} \uparrow x \implies F^{+}(x _ {k}) \uparrow F^{+}(x){}$), the supremum $q^{+}(\alpha) = \sup\lbrace x : F^{+}(x) \le \alpha\rbrace$ is attained with $x \le q^{+}(\alpha) \iff F^{+}(x) \le \alpha$; combining this with $q(\alpha) \le x \iff \alpha \le F(x)$ from right-continuity of $F$ (van der Vaart (1998, Lemma 21.1)) gives $F^{+}(q) \le \alpha \le F(q) \iff q \in [q(\alpha), q^{+}(\alpha)]$. Furthermore, for all $x \lt q(\alpha)$ we have $F^{+}(x) \le F(x) \lt \alpha$, so left-continuity of $F^{+}$ as $x \uparrow q(\alpha)$ gives $F^{+}(q(\alpha)) \le \alpha$ and hence $q(\alpha) \le q^{+}(\alpha)$ (when $𝔼\vert X\vert \lt \infty$, $[q(\alpha), q^{+}(\alpha)]$ equals the exact set of population check-loss minimizers $\arg\min _ {\theta \in ℝ}𝔼[\rho _ {\alpha}(X - \theta)]$ in `hansen_2022_econometrics :: Theorem 24.2`).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 950-950; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (11.13 empirical quantile interval)

**Depends on:** Definition (11.13 empirical quantile), Definition (11.13 quantile interval)

**Statement.**
We can similarly extend the definition of the empirical quantile. The empirical analog of the interval $\left[q(\alpha), q^{+}(\alpha)\right]$ is the empirical quantile interval $\left[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)\right]$ where $\widehat{q}(\alpha)$ is the empirical quantile defined earlier and $\widehat{q}^{+}(\alpha)=\sup \left\lbrace x: F _ {n}^{+}(x) \leq \alpha\right\rbrace$ where $F _ {n}^{+}(x)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left(X _ {i}\lt x\right)$. We can calculate that when $n \alpha$ is an integer then $\widehat{q}^{+}(\alpha)=X _ {(j+1)}$ where $j=\lceil n \alpha\rceil$ but otherwise $\widehat{q}^{+}(\alpha)=X _ {(j)}$. Thus when $n \alpha$ is an integer the empirical quantile interval is $\left[X _ {(j)}, X _ {(j+1)}\right]$, and otherwise is the unique value $X _ {(j)}$.

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$ (at $\alpha = 1$, $n\alpha = n$ is an integer so $X _ {(j+1)} = X _ {(n+1)}$ does not exist and $\widehat{q}^{+}(1) = +\infty$). For $\alpha \in (0, 1)$ and $j = \lceil n\alpha \rceil$, both cases hold even with sample ties: if $n\alpha \notin ℤ$ so $(j - 1)/n \lt \alpha \lt j/n$, at most $j - 1$ observations satisfy $X _ {i} \lt X _ {(j)}$ (giving $F _ {n}^{+}(X _ {(j)}) \le (j - 1)/n \lt \alpha$), while for any $x \gt X _ {(j)}$ at least $j$ observations satisfy $X _ {i} \le X _ {(j)} \lt x$ (giving $F _ {n}^{+}(x) \ge j/n \gt \alpha$), so $\widehat{q}^{+}(\alpha) = X _ {(j)}$; if $n\alpha = j \in \lbrace1, \dots, n - 1\rbrace$ is an integer ($\alpha = j/n$), at most $j$ observations satisfy $X _ {i} \lt X _ {(j+1)}$ ($F _ {n}^{+}(X _ {(j+1)}) \le j/n = \alpha$) while for any $x \gt X _ {(j+1)}$ at least $j + 1$ observations satisfy $X _ {i} \le X _ {(j+1)} \lt x$ ($F _ {n}^{+}(x) \ge (j + 1)/n \gt \alpha$), so $\widehat{q}^{+}(\alpha) = X _ {(j+1)}$ (and $[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)] = \arg\min _ {\theta \in ℝ}n^{-1}\sum _ {i=1}^{n}\rho _ {\alpha}(X _ {i} - \theta)$ in `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)`).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 952-952; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (11.13 quantile estimator types)

**Depends on:** Definition (11.13 empirical quantile interval), Definition (11.13 empirical quantile)

**Statement.**
A number of estimators for $q(\alpha)$ have been proposed and been implemented in standard software. We will describe four of these estimators, using the labeling system expressed in the R documentation.

The Type 1 estimator is the empirical quantile, $\widehat{q}^{1}(\alpha)=\widehat{q}(\alpha)$.

The Type 2 estimator takes the midpoint of the empirical quantile interval $\left[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)\right]$. Thus the estimator is $\widehat{q}^{2}(\alpha)=\left(X _ {(j)}+X _ {(j+1)}\right) / 2$ when $n \alpha$ is an integer, and $X _ {(j)}$ otherwise. This is the method implemented in Stata. Quantiles can be obtained by the `summarize`, `detail`, `xtile`, `pctile`, and `_pctile` commands.

The Type 5 estimator defines $m=n \alpha+0.5, \ell=\mathop{\mathrm{int}}\nolimits(m)$ (integer part), and $r=m-\ell$ (remainder). It then sets $\widehat{q}^{5}(\alpha)$ as a weighted average of $X _ {(\ell)}$ and $X _ {(\ell+1)}$, using the interpolating weights ${1}-r$ and $r$, respectively. This is the method implemented in MATLAB and can be obtained by the `quantile` command.

The Type 7 estimator defines $m=n \alpha+1-\alpha, \ell=\mathop{\mathrm{int}}\nolimits(m)$, and $r=m-\ell$. It then sets $\hat{q}^{7}(\alpha)$ as a weighted average of $X _ {(\ell)}$ and $X _ {(\ell+1)}$, using the interpolating weights ${1}-r$ and $r$, respectively. This is the default method implemented in R, and can be obtained by the `quantile` command. The other methods (including Types 1, 2, and 5) can be obtained in R by specifying the Type as an option.

The Type 5 and 7 estimators may not be immediately intuitive. What they implement is to first smooth the empirical distribution function by interpolation, thus creating a strictly increasing estimator, and then inverting the interpolated EDF to obtain the corresponding quantile. The two methods differ in terms of how they implement interpolation. The estimates lie in the interval $\left[X _ {(j-1)}, X _ {(j+1)}\right]$ where $j=\lceil n \alpha\rceil$, but do not necessarily lie in the empirical quantile interval $\left[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)\right]$.

**Note (addendum).** Mathematical completion: For $\alpha \in (0, 1)$ and $n \ge 2$, Type 7 always has $1 \lt m = 1 + (n - 1)\alpha \lt n$ so $\ell, \ell + 1 \in \lbrace1, \dots, n\rbrace$, whereas Type 5 has $m = n\alpha + 0.5 \lt 1$ ($\ell = 0$) when $\alpha \lt \frac{1}{2n}$ and $m \ge n$ ($\ell + 1 = n + 1$) when $\alpha \ge 1 - \frac{1}{2n}$, where standard implementations clamp $\widehat{q}^{5}(\alpha)$ to $X _ {(1)}$ and $X _ {(n)}$ respectively (Hyndman and Fan (1996); similarly at $\alpha = 1$, $\widehat{q}^{2}(1) = \widehat{q}^{7}(1) = X _ {(n)}$). To verify the sandwich property for $j = \lceil n\alpha \rceil$ (where $j - 1 \lt n\alpha \le j$): for Type 5 on $\frac{1}{2n} \le \alpha \lt 1 - \frac{1}{2n}$, $j - \frac{1}{2} \lt m \le j + \frac{1}{2}$ forces $\ell = \lfloor m \rfloor \in \lbrace j - 1, j\rbrace$, and for Type 7 on $(0, 1)$, $j - 1 \lt n\alpha + 1 - \alpha \lt j + 1$ likewise forces $\ell \in \lbrace j - 1, j\rbrace$; thus in all cases Types 1, 2, 5, and 7 lie in $[X _ {(\max(1, j-1))}, X _ {(\min(n, j+1))}]$ (and in $[X _ {(j-1)}, X _ {(j+1)}]$ whenever $2 \le j \le n - 1$, i.e. $n \gt \max(1/\alpha, 1/(1 - \alpha))$, which by van der Vaart (1998, Lemma 21.7) with $k _ {n}/n = \alpha + O(n^{-1}) = \alpha + o(n^{-1/2})$ also makes all four types $\sqrt{n}$-asymptotically equivalent: $\sqrt{n}(\widehat{q}^{s}(\alpha) - \widehat{q}^{1}(\alpha)) = o _ {p}(1)$ under Theorem 11.9).

**Note.** The four estimators are Types 1, 2, 5 and 7. Section 6.16 defines the order statistics used in the interpolation formulas. Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 954-964; manuscript p. 243.

**Note (references).** (1) Hyndman, Rob J. and Yanan Fan (1996): “Sample quantiles in statistical packages,” *The American Statistician*, 50, 361-365. · [DOI 10.1080/00031305.1996.10473566](https://doi.org/10.1080/00031305.1996.10473566) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 11.3

**Depends on:** none

**Statement.**
**Definition 11.3** We say that a sequence of random variables $Z _ {n}$ **converges in probability** to the interval $[a, b]$ with $a \leq b$, as $n \rightarrow \infty$, denoted $Z _ {n} \xrightarrow[p]{ }[a, b]$, if for all ${\epsilon\gt0}$

$$
    ℙ\left[a-\epsilon \leq Z _ {n} \leq b+\epsilon\right] \underset{p}{\longrightarrow} 1 .
$$

**Note (printed slip).** The displayed condition prints ℙ[a − ε ≤ Zₙ ≤ b + ε] →ₚ 1 with a convergence-in-probability arrow; because these probabilities are deterministic numbers, read ordinary convergence ℙ[a − ε ≤ Zₙ ≤ b + ε] → 1.

**Note (addendum).** Mathematical completion: Defining the continuous point-to-interval distance $\mathop{\mathrm{dist}}\nolimits(z, [a, b]) := \inf _ {u \in [a, b]}\vert z - u\vert = \max(a - z, z - b, 0)$ for finite $a \le b$, we have $\lbrace a - \epsilon \le Z _ {n} \le b + \epsilon\rbrace = \lbrace\mathop{\mathrm{dist}}\nolimits(Z _ {n}, [a, b]) \le \epsilon\rbrace$ for every ${\epsilon \gt 0}$, so $Z _ {n} \xrightarrow{p} [a, b]$ is equivalent to ordinary convergence in probability $\mathop{\mathrm{dist}}\nolimits(Z _ {n}, [a, b]) \xrightarrow{p} 0$ in the sense of Definition 7.2 (and reduces to $Z _ {n} \xrightarrow{p} a$ when $a = b$; cf. van der Vaart (1998, Theorem 5.14)).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 976-980; manuscript p. 244.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 11.8

**Depends on:** Definition (11.13 quantile interval), Definition 11.3, Definition (11.12 empirical distribution function), Definition (11.13 empirical quantile interval), Theorem 7.4

**Regime.** i.i.d. univariate observations, interior level and estimator between the adjacent order-statistic bounds.

**Delivers.** Convergence in probability to the population quantile interval.

**Statement.**
**Theorem 11.8** Let $\widehat{q}(\alpha)$ be any estimator satisfying $X _ {(j-1)} \leq \widehat{q}(\alpha) \leq X _ {(j+1)}$ where $j=\lceil n \alpha\rceil$. If $X _ {i}$ are i.i.d. and ${0\lt\alpha\lt1}$, then $\widehat{q}(\alpha) \xrightarrow[p]{ }\left[q(\alpha), q^{+}(\alpha)\right]$ as $n \rightarrow \infty$.

**Proof.**
Fix ${\epsilon\gt0}$. Set $\delta _ {1}=F(q(\alpha))-F(q(\alpha)-\epsilon)$. Note that $\delta _ {1}\gt0$ by the definition of $q(\alpha)$ and the assumption $\alpha=F(q(\alpha))\gt0$. The WLLN (Theorem 7.4) implies that

$$
    F _ {n}(q(\alpha)-\epsilon)-F(q(\alpha)-\epsilon)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq q(\alpha)-\epsilon\right\rbrace-𝔼[\mathbb{1}\lbrace X \leq q(\alpha)-\epsilon\rbrace] \underset{p}{\longrightarrow} 0
$$

which means that there is a $\bar{n} _ {1}\lt\infty$ such that for all $n \geq \bar{n} _ {1}$

$$
    ℙ\left(\left\vert F(q(\alpha)-\epsilon)-F _ {n}(q(\alpha)-\epsilon)\right\vert\gt\delta _ {1} / 2\right) \leq \epsilon .
$$

Assume as well that $\bar{n} _ {1}\gt2 / \delta _ {1}$. The inequality $\widehat{q}(\alpha) \geq X _ {(j-1)}$ means that $\widehat{q}(\alpha)\lt q(\alpha)-\epsilon$ implies

$$
    F _ {n}(q(\alpha)-\epsilon) \geq(j-1) / n \geq \alpha-1 / n .
$$

Thus for all $n \geq \bar{n} _ {1}$

$$
    \begin{aligned}
    ℙ\left[\widehat{q}(\alpha)\lt q _ {\alpha}-\epsilon\right] & \leq ℙ\left[F _ {n}(q(\alpha)-\epsilon) \geq \alpha-1 / n\right] \cr
    & =ℙ\left[F _ {n}(q(\alpha)-\epsilon)-F(q(\alpha)-\epsilon) \geq \delta _ {1}-1 / n\right] \cr
    & \leq ℙ\left[\left\vert F _ {n}(q(\alpha)-\epsilon)-F(q(\alpha)-\epsilon)\right\vert\gt\delta _ {1} / 2\right] \leq \epsilon .
    \end{aligned}
$$

Now set $\delta _ {2}=F^{+}\left(q^{+}(\alpha)+\epsilon\right)-F^{+}\left(q^{+}(\alpha)\right)$. Note that $\delta _ {2}\gt0$ by the definition of $q^{+}(\alpha)$ and the assumption $\alpha=F^{+}\left(q^{+}(\alpha)\right)\lt1$. The WLLN implies that

$$
    F _ {n}^{+}(q(\alpha)+\epsilon)-F^{+}(q(\alpha)+\epsilon)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i}\lt q(\alpha)+\epsilon\right\rbrace-𝔼[\mathbb{1}\lbrace X\lt q(\alpha)+\epsilon\rbrace] \underset{p}{\longrightarrow} 0
$$

which means that there is a $\bar{n} _ {2}\lt\infty$ such that for all $n \geq \bar{n} _ {2}$

$$
    ℙ\left[\left\vert F _ {n}^{+}(q(\alpha)+\epsilon)-F^{+}(q(\alpha)+\epsilon)\right\vert\gt\delta _ {2} / 2\right] \leq \epsilon .
$$

Again assume that $\bar{n} _ {2}\gt2 / \delta _ {2}$. The inequality $\widehat{q}(\alpha) \leq X _ {(j+1)}$ means that $\widehat{q}(\alpha)\gt q^{+}(\alpha)+\epsilon$ implies

$$
    F _ {n}^{+}\left(q^{+}(\alpha)+\epsilon\right) \leq j / n \leq \alpha+1 / n .
$$

Thus for all $n \geq \bar{n} _ {2}$

$$
    \begin{aligned}
    ℙ\left[\widehat{q}(\alpha)\gt q^{+}(\alpha)+\epsilon\right] & \leq ℙ\left[F _ {n}^{+}\left(q^{+}(\alpha)+\epsilon\right) \leq \alpha+1 / n\right] \cr
    & \leq ℙ\left[F^{+}\left(q^{+}(\alpha)+\epsilon\right)-F _ {n}^{+}\left(q^{+}(\alpha)+\epsilon\right)\gt\delta _ {2} / 2\right] \cr
    & \leq ℙ\left[\left\vert F _ {n}^{+}(q(\alpha)+\epsilon)-F^{+}(q(\alpha)+\epsilon)\right\vert\gt\delta _ {2} / 2\right] \leq \epsilon .
    \end{aligned}
$$

We have shown that for all $n \geq \max \left[\bar{n} _ {1}, \bar{n} _ {2}\right]$

$$
    ℙ\left[q(\alpha)-\epsilon \leq \widehat{q}(\alpha) \leq q^{+}(\alpha)+\epsilon\right] \geq 1-2 \epsilon
$$

which establishes the result.

**Note (printed slip).** In the upper-tail half of the proof, the WLLN display, the probability bound defining n̄₂, and the final line of the upper-tail inequality chain print q(α) + ε inside Fₙ⁺(·) and F⁺(·); read q⁺(α) + ε throughout, matching δ₂ = F⁺(q⁺(α) + ε) − F⁺(q⁺(α)).

**Note (addendum).** The proof uses α = F(q(α)) and later α = F⁺(q⁺(α)), while the statement allows discrete distributions. An atom can straddle α, in which case the endpoint inequalities defining the quantile interval still hold but the equalities used in the argument can fail.

**Note (addendum).** Mathematical completion (valid proof of Theorem 11.8 for arbitrary distributions): First, for $X _ {(j-1)}$ and $X _ {(j+1)}$ ($j = \lceil n\alpha \rceil$, $\alpha \in (0, 1){}$) to be well-defined order statistics in $\lbrace1, \dots, n\rbrace$, assume $n \gt \max(1/\alpha, 1/(1 - \alpha))$ so $2 \le j \le n - 1$ (or set $X _ {(0)} := -\infty$, $X _ {(n+1)} := +\infty$ for smaller $n$). Second, when a discrete atom straddles $\alpha$, the printed proof's gap constants $\delta _ {1} = F(q(\alpha)) - F(q(\alpha) - \epsilon)$ and $\delta _ {2} = F^{+}(q^{+}(\alpha) + \epsilon) - F^{+}(q^{+}(\alpha))$ make the displayed probability inequalities *strictly false*: for $ℙ[X = 0] = 0.9, ℙ[X = 1] = 0.1$, $\alpha = 0.8$, and $\epsilon = 0.5$, we have $q^{+}(0.8) = 0$ with $F^{+}(0) = 0 \lt 0.8$ and $F^{+}(0.5) = 0.9$, giving $\delta _ {2} = 0.9$ ($\delta _ {2}/2 = 0.45$), so for $n = 10 \gt 2/\delta _ {2}$ we get $ℙ[F _ {n}^{+}(0.5) \le 0.8 + 1/10] \approx 0.6513 \not\le 0.00015 \approx ℙ[F^{+}(0.5) - F _ {n}^{+}(0.5) \gt 0.45]$! *Complete valid proof*: Fix ${\epsilon \gt 0}$ and define instead $\tilde{\delta} _ {1} := \alpha - F(q(\alpha) - \epsilon)$ and $\tilde{\delta} _ {2} := F^{+}(q^{+}(\alpha) + \epsilon) - \alpha$. Because $q(\alpha) - \epsilon \lt q(\alpha) = \inf\lbrace x : F(x) \ge \alpha\rbrace$ and $q^{+}(\alpha) + \epsilon \gt q^{+}(\alpha) = \sup\lbrace x : F^{+}(x) \le \alpha\rbrace$, we strictly have $\tilde{\delta} _ {1} \gt 0$ and $\tilde{\delta} _ {2} \gt 0$ for *every* distribution $F$. On $\lbrace\widehat{q}(\alpha) \lt q(\alpha) - \epsilon\rbrace$, $X _ {(j-1)} \le \widehat{q}(\alpha) \lt q(\alpha) - \epsilon$ implies at least $j - 1$ sample values are $\le q(\alpha) - \epsilon$, so $F _ {n}(q(\alpha) - \epsilon) \ge (j - 1)/n \ge \alpha - 1/n$ and hence $F _ {n}(q(\alpha) - \epsilon) - F(q(\alpha) - \epsilon) \ge \tilde{\delta} _ {1} - 1/n \gt \tilde{\delta} _ {1}/2$ for all $n \gt 2/\tilde{\delta} _ {1}$; by Theorem 7.4, $ℙ[\widehat{q}(\alpha) \lt q(\alpha) - \epsilon] \to 0$. Symmetrically, on $\lbrace\widehat{q}(\alpha) \gt q^{+}(\alpha) + \epsilon\rbrace$, $X _ {(j+1)} \ge \widehat{q}(\alpha) \gt q^{+}(\alpha) + \epsilon$ implies all $n - j$ sample values $X _ {(j+1)}, \dots, X _ {(n)}$ exceed $q^{+}(\alpha) + \epsilon$, leaving at most $j$ values $\lt q^{+}(\alpha) + \epsilon$, so $F _ {n}^{+}(q^{+}(\alpha) + \epsilon) \le j/n \lt \alpha + 1/n$ and hence $F^{+}(q^{+}(\alpha) + \epsilon) - F _ {n}^{+}(q^{+}(\alpha) + \epsilon) \gt \tilde{\delta} _ {2} - 1/n \gt \tilde{\delta} _ {2}/2$ for all $n \gt 2/\tilde{\delta} _ {2}$; by Theorem 7.4 applied to $\mathbb{1}\lbrace X _ {i} \lt q^{+}(\alpha) + \epsilon\rbrace$, $ℙ[\widehat{q}(\alpha) \gt q^{+}(\alpha) + \epsilon] \to 0$. By Boole's union bound (Theorem 1.2), $ℙ[q(\alpha) - \epsilon \le \widehat{q}(\alpha) \le q^{+}(\alpha) + \epsilon] \to 1$ (and Theorem 7.12 strengthens this to $\mathop{\mathrm{dist}}\nolimits(\widehat{q}(\alpha), [q(\alpha), q^{+}(\alpha)]) \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 986-986; proof lines 1020-1082; manuscript p. 244.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L201-L419)

---

### Theorem 11.9

**Depends on:** Definition (11.13 empirical quantile), Definition (11.12 empirical distribution function), Definition 11.2, Theorem 9.2

**Regime.** Univariate quantile with a density positive at the population quantile, using the i.i.d. sample setting of this section.

**Delivers.** Asymptotic normality of the sample quantile with variance F(q)(1−F(q))/f(q)².

**Statement.**
**Theorem 11.9** If $X$ has a density $f(x)$ which is positive at $q(\alpha)$ then

$$
    \sqrt{n}(\widehat{q}(\alpha)-q(\alpha)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{F(q(\alpha))(1-F(q(\alpha)))}{f(q(\alpha))^{2}}\right) .
$$

as $n \rightarrow \infty$.

**Proof.**
Fix $x$. By a Taylor expansion

$$
    \sqrt{n}\left(F\left(q(\alpha)+n^{-1 / 2} x\right)-\alpha\right)=\sqrt{n}\left(F\left(q(\alpha)+n^{-1 / 2} x\right)-F(q(\alpha))\right)=f(q(\alpha)) x+O\left(n^{-1}\right) .
$$

Consider the random variable $U _ {n i}=\mathbb{1}\left\lbrace X _ {i} \leq q(\alpha)+n^{-1 / 2} x\right\rbrace$. It is bounded and has variance

$$
    \mathop{\mathrm{var}}\nolimits\left[U _ {n i}\right]=F\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)^{2} \rightarrow F(q(\alpha))-F(q(\alpha))^{2} .
$$

Therefore by the CLT for heterogeneous random variables (Theorem 9.2),

$$
    \sqrt{n}\left(F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {n i} \underset{d}{\longrightarrow} Z \sim \mathrm{\nobreakspace N}(0, F(q(\alpha))(1-F(q(\alpha)))) .
$$

Then

$$
    \begin{aligned}
    ℙ[\sqrt{n}(\widehat{q}(\alpha)-q(\alpha)) \leq x]
    & =ℙ\left[\widehat{q}(\alpha) \leq q(\alpha)+n^{-1 / 2} x\right] \cr
    & \leq ℙ\left[F _ {n}(\widehat{q}(\alpha)) \leq F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)\right] \cr
    & =ℙ\left[\alpha \leq F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)\right] \cr
    & =ℙ\left[\sqrt{n}\left(\alpha-F\left(q(\alpha)+n^{-1 / 2} x\right)\right) \leq \sqrt{n}\left(F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)\right)\right] \cr
    & =ℙ\left[-f(q(\alpha)) x+O\left(n^{-1}\right) \leq \sqrt{n}\left(F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)\right)\right] \cr
    & \rightarrow ℙ[-f(q(\alpha)) x \leq Z]
    \cr
    & =ℙ[Z / f(q(\alpha)) \leq x] .
    \end{aligned}
    \qquad (11.4)
$$

Replacing the weak inequality $\leq$ in the probability statement in (11.4) with the strict inequality $\lt$ we find that the first two lines can be replaced by

$$
    ℙ[\sqrt{n}(\hat{q}(\alpha)-q(\alpha))\lt x] \geq ℙ\left[F _ {n}(\hat{q}(\alpha)) \leq F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)\right]
$$

which also converges to $ℙ[Z / f(q(\alpha)) \leq x]$. We deduce that

$$
    ℙ[\sqrt{n}(\widehat{q}(\alpha)-q(\alpha)) \leq x] \rightarrow ℙ[Z / f(q(\alpha)) \leq x]
$$

for all $x$.

This means that $\sqrt{n}(\widehat{q}(\alpha)-q(\alpha))$ is asymptotically normal with variance $F(q(\alpha))(1-F(q(\alpha))) / f(q(\alpha))^{2}$ as stated.

**Note (printed slip).** In the opening Taylor expansion of the proof and again in the probability chain following (11.4), √n(F(q(α) + n⁻¹ᐟ²x) − F(q(α))) is printed as f(q(α))x + O(n⁻¹); multiplying the Taylor remainder by √n yields o(1) under differentiability of F at q(α) (and O(n⁻¹ᐟ²), not O(n⁻¹), even for smooth f).

**Note (printed slip).** In the CLT display of the proof, √n(Fₙ(q(α) + n⁻¹ᐟ²x) − F(q(α) + n⁻¹ᐟ²x)) is equated to (1/√n) ∑ᵢ₌₁ⁿ Uₙᵢ; since Uₙᵢ = 𝟙{Xᵢ ≤ q(α) + n⁻¹ᐟ²x} is uncentered, read (1/√n) ∑ᵢ₌₁ⁿ (Uₙᵢ − 𝔼[Uₙᵢ]).

**Note (addendum).** Mathematical completion (valid proof of Theorem 11.9 and Bahadur representation): (1) *Exact hypotheses*: Because a Lebesgue density is defined only up to null sets, assume $X _ {1}, \dots, X _ {n} \in ℝ$ are i.i.d., $\alpha \in (0, 1)$, and $F$ is differentiable at $q(\alpha)$ with strictly positive derivative $f(q(\alpha)) := F^{\prime}(q(\alpha)) \gt 0$ (satisfied whenever $X$ has a density $f$ near $q(\alpha)$ that is *continuous at* $q(\alpha)$ with $f(q(\alpha)) \gt 0$; if $f(q(\alpha)) = 0$, e.g. $f(x) = \frac{3}{2}x^{2}\mathbb{1} _ {[-1, 1]}(x)$ at $\alpha = 0.5$, $\widehat{q}(0.5)$ converges at the non-Gaussian $n^{1/6}$ rate). Differentiability implies continuity of $F$ at $q(\alpha)$, so $F(q(\alpha)) = \alpha$ and the asymptotic variance equals $\frac{\alpha(1 - \alpha)}{f(q(\alpha))^{2}}$ (matching intercept-only quantile regression in `hansen_2022_econometrics :: Theorem 24.4` and `hansen_2022_econometrics :: Result (24.7 simplified asymptotic covariance matrices)`). (2) *Repairing (11.4)*: For the Type 1 empirical quantile $\widehat{q}(\alpha) = \inf\lbrace u : F _ {n}(u) \ge \alpha\rbrace$, van der Vaart (1998, Lemma 21.1) gives the *exact* Galois identity $\lbrace\widehat{q}(\alpha) \le u _ {n}\rbrace = \lbrace\alpha \le F _ {n}(u _ {n})\rbrace$ at $u _ {n} := q(\alpha) + n^{-1/2}x$. More generally, for *any* estimator $\widetilde{q}(\alpha)$ satisfying $X _ {(j-1)} \le \widetilde{q}(\alpha) \le X _ {(j+1)}$ with $j = \lceil n\alpha \rceil$ ($n \gt \max(1/\alpha, 1/(1 - \alpha))$, covering Types 1, 2, 5, and 7), $\lbrace X _ {(r)} \le u _ {n}\rbrace = \lbrace F _ {n}(u _ {n}) \ge r/n\rbrace$ yields $\lbrace F _ {n}(u _ {n}) \ge (j+1)/n\rbrace \subseteq \lbrace\sqrt{n}(\widetilde{q}(\alpha) - q(\alpha)) \le x\rbrace \subseteq \lbrace F _ {n}(u _ {n}) \ge (j-1)/n\rbrace$. For each $r _ {n} \in \lbrace j-1, j, j+1\rbrace$, $\vert r _ {n}/n - \alpha\vert \le 2/n$, and Peano's definition of $F^{\prime}(q(\alpha)) = f(q(\alpha))$ gives $c _ {n} := \sqrt{n}(r _ {n}/n - F(u _ {n})) = -f(q(\alpha))x + o(1)$. Setting $W _ {ni} := \mathbb{1}\lbrace X _ {i} \le u _ {n}\rbrace - F(u _ {n})$, we have $𝔼[W _ {n i}] = 0$, $\vert W _ {ni}\vert \le 1$ (so $\sup _ {n,i}𝔼\vert W _ {ni}\vert^{3} \le 1$), and $\mathop{\mathrm{var}}\nolimits[W _ {ni}] = F(u _ {n})(1 - F(u _ {n})) \to \alpha(1 - \alpha) \gt 0$, so Theorem 9.2 (and Theorem 9.1) gives $Z _ {n} := \frac{1}{\sqrt{n}}\sum _ {i=1}^{n}W _ {ni} \xrightarrow{d} Z \sim \mathrm{N}(0, \alpha(1 - \alpha))$. By Theorem 8.7 and continuity of the nondegenerate Gaussian CDF (Definition 8.1) with $f(q(\alpha)) \gt 0$, both sandwich probabilities $ℙ[Z _ {n} \ge c _ {n}] = ℙ[c _ {n} - Z _ {n} \le 0]$ converge to $ℙ[-f(q(\alpha))x - Z \le 0] = ℙ[Z / f(q(\alpha)) \le x]$. (3) *Bahadur linear representation* (Ghosh (1971, Theorem 1); van der Vaart (1998, Lemma 21.3); van der Vaart (1998, Corollary 21.5)): Under the exact same minimal condition $F^{\prime}(q(\alpha)) = f(q(\alpha)) \gt 0$, $\sqrt{n}(\widetilde{q}(\alpha) - q(\alpha)) = -\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\frac{\mathbb{1}\lbrace X _ {i} \le q(\alpha)\rbrace - \alpha}{f(q(\alpha))} + o _ {p}(1)$ (proved either by the Hadamard functional delta method on $\sqrt{n}(F _ {n} - F)$ in van der Vaart (1998, Corollary 21.5), or elementarily via Ghosh (1971, Theorem 1) since $\sqrt{n}(\widetilde{q}(\alpha) - q(\alpha)) = O _ {p}(1)$ and $\mathop{\mathrm{var}}\nolimits[\sqrt{n}(F _ {n}(q(\alpha) + n^{-1/2}t) - F(q(\alpha) + n^{-1/2}t)) - \sqrt{n}(F _ {n}(q(\alpha)) - \alpha)] \le \vert F(q(\alpha) + n^{-1/2}t) - \alpha\vert \to 0$ for each $t \in ℝ$; under $F^{\prime\prime}$ bounded near $q(\alpha)$, the Bahadur-Kiefer remainder refines $o _ {p}(1)$ to $O _ {p}(n^{-1/4})$ as noted before van der Vaart (1998, Lemma 21.9)).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 992-998; proof lines 1084-1133; manuscript p. 244.

**Note (references).** (1) Ghosh, Jayanta K. (1971): “A new proof of the Bahadur representation of quantiles and an application,” *The Annals of Mathematical Statistics*, 42, 1957-1961. · [DOI 10.1214/aoms/1177693063](https://doi.org/10.1214/aoms/1177693063) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L836-L924). Also: [`theorem_11_9_sandwich`](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L421-L834)

---

### Definition (11.14 interquartile range)

**Depends on:** Definition 11.2, Definition (11.13 empirical quantile)

**Statement.**
For a random variable $X$ with quantile function $q _ {\alpha}$ we define the **interquartile range** as the difference between the 0.75 and 0.25 quantiles, $R=q _ {.75}-q _ {.25}$. A nonparametric estimator of $R$ is the sample interquartile range $\widehat{R}=\widehat{q} _ {.75}-\widehat{q} _ {.25}$.

**Note (addendum).** Mathematical completion: Both $R = q(0.75) - q(0.25) \ge 0$ and $\widehat{R} = \widehat{q}(0.75) - \widehat{q}(0.25) \ge 0$ exist finitely for every univariate distribution without any moment conditions. For i.i.d. $X _ {1}, \dots, X _ {n}$, if $F$ is strictly increasing across ${0.25}$ and ${0.75}$, Theorem 11.7 and Theorem 7.7 give $\widehat{R} \xrightarrow{p} R$; if $F$ is differentiable at $q _ {1} = q(0.25)$ and $q _ {2} = q(0.75)$ with $f(q _ {1}) \gt 0$ and $f(q _ {2}) \gt 0$, stacking the Bahadur linear representations of Theorem 11.9 (van der Vaart (1998, Corollary 21.5)) and applying Theorem 8.5 gives bivariate asymptotic normality of $\sqrt{n}(\widehat{q}(0.25) - q _ {1}, \widehat{q}(0.75) - q _ {2})^{\prime}$ with asymptotic covariance $\frac{\min(0.25, 0.75) - 0.25 \times 0.75}{f(q _ {1})f(q _ {2})} = \frac{1}{16 f(q _ {1})f(q _ {2})}$, whence Theorem 8.6 yields $\sqrt{n}(\widehat{R} - R) \xrightarrow{d} \mathrm{N}(0, \frac{3}{16 f(q _ {1})^{2}} + \frac{3}{16 f(q _ {2})^{2}} - \frac{1}{8 f(q _ {1})f(q _ {2})})$.

**Note.** Section 11.14 Robust Variance Estimation. Source passage: Ch_11/Ch_11.md, lines 1006-1006; manuscript p. 244.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (11.14 robust standard deviation estimator)

**Depends on:** Definition (11.14 interquartile range)

**Statement.**
In general $R$ is proportional to $\sigma$ though the proportionality factor depends on the distribution. When $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ it turns out that $R \simeq 1.35 \sigma$. Hence $\sigma \simeq R / 1.35$. It follws that an estimator of $\sigma$ (valid under normality) is $\widehat{R} / 1.35$. While the estimator is not consistent for $\sigma$ under non-normality the deviation is small for a range of distributions. A further adjustment is to set

$$
    \widetilde{\sigma}=\min (s, \widehat{R} / 1.35) .
$$

By taking the smaller of the conventional estimator and the interquartile estimator, $\widetilde{\sigma}$ is protected against being "too large".

The robust estimator $\widetilde{\sigma}$ is not commonly used in econometrics as a direct estimator of the standard deviation, but is commonly used a robust estimator for bandwidth selection. (See Section 17.9.)

**Note (addendum).** Mathematical completion: Proportionality of $R$ to $\sigma$ holds within a continuous location-scale family $X = \mu + \sigma Z$ (${\sigma \gt 0}$, $\mathop{\mathrm{var}}\nolimits[Z] = 1$), where `Result (11.13 quantile equivariance)` gives $R = \sigma(q _ {Z}(0.75) - q _ {Z}(0.25))$ (outside location-scale families, $R$ can be finite when $\sigma = \infty$, as for Cauchy, or $R = 0$ while ${\sigma \gt 0}$, as when $ℙ[X = 0] = 0.8$ and $ℙ[X = 10] = 0.2$). Under $X \sim \mathrm{N}(\mu, \sigma^{2})$ (${\sigma \gt 0}$), $R = 2\Phi^{-1}(0.75)\sigma$ where $c _ {0} := 2\Phi^{-1}(0.75) \approx 1.34898 \simeq 1.35$ (cf. van der Vaart (1998, Example 21.11)); for i.i.d. observations with $𝔼[X^{2}] \lt \infty$ and unique quartiles ($n \ge 2$), Theorem 7.7 yields $\widetilde{\sigma} = \min(s, \widehat{R}/1.35) \xrightarrow{p} \min(\sigma, R/1.35)$ (and $\min(s, \widehat{R}/c _ {0}) \xrightarrow{p} \sigma$ under normality; used directly in `Definition (17.9 sample reference bandwidth rules)`).

**Note.** At the start of Section 11.14, s denotes the conventional sample standard deviation. Section 11.14 Robust Variance Estimation. Source passage: Ch_11/Ch_11.md, lines 1008-1016; manuscript p. 244.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

[Previous part](part_02.md) · End of [`ch11`](../ch11.md)
