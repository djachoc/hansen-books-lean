[Probability and Statistics: records](../README.md) / [`ch03`](../ch03.md) / part 1 of 3

### Definition (3.1 parametric distribution)

**Depends on:** none

**Statement.**
A **parametric distribution** $F(x \mid \theta)$ is a distribution indexed by a **parameter** $\theta \in \Theta$. For each $\theta$, the function $F(x \mid \theta)$ is a valid distribution function. As $\theta$ varies, the distribution function changes. The set $\Theta$ is called the **parameter space**. We sometimes call $F(x \mid \theta)$ a **family** of distributions.

**Note (addendum).** Mathematical completion: Formally, a parametric family requires a nonempty parameter space $\Theta \ne \varnothing$ (typically $\Theta \subseteq ℝ^{d}$) and, for each $\theta \in \Theta$, a distribution function $x \mapsto F(x \mid \theta)$ on $ℝ$ that is nondecreasing and right-continuous with $\lim _ {x \to -\infty} F(x \mid \theta) = 0$ and $\lim _ {x \to +\infty} F(x \mid \theta) = 1$ (Theorem 2.2; Bass (2024, Proposition 21.1)), uniquely determining a Borel probability measure $P _ {\theta}$ on $(ℝ, ℬ(ℝ))$ via Lebesgue–Stieltjes correspondence ($P _ {\theta}((a, b]) = F(b \mid \theta) - F(a \mid \theta)$ and Skorokhod's quantile construction $X _ {\theta}(\omega) = \sup\lbrace y \in ℝ : F(y \mid \theta) \lt \omega\rbrace$ on $((0, 1), ℬ((0, 1)), \mathrm{Leb})$ in Bass (2024, Proposition 21.2); `MeasureTheory.ProbabilityMeasure` / `ProbabilityTheory.cdf` in `Mathlib`). The prose statement that $F(\cdot \mid \theta)$ changes as $\theta$ varies corresponds to point identifiability ($\theta _ {1} \ne \theta _ {2} \implies F(\cdot \mid \theta _ {1}) \ne F(\cdot \mid \theta _ {2})$, cf. `Definition 4.23`), which holds for the standard one- and two-parameter families below on their restricted parameter domains, whereas general indexed families such as `Definition (3.25 mixture of normals)` are merely maps $\theta \mapsto P _ {\theta}$ unless label-ordering and non-degeneracy constraints are imposed.

**Note.** Section 3.1 Introduction. Source passage: Ch_03/Ch_03.md, lines 7-7; manuscript p. 56.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (3.2 Bernoulli distribution)

**Depends on:** none

**Statement.**
A **Bernoulli** random variable is a two-point distribution. It is typically parameterized as

$$
    \begin{aligned}
    & ℙ[X=0]=1-p \cr
    & ℙ[X=1]=p .
    \end{aligned}
$$

The probability mass function is

$$
    \begin{aligned}
    \pi(x \mid p) & =p^{x}(1-p)^{1-x} \cr
    0 & \lt p\lt1 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: The probability mass function formula $\pi(x \mid p) = p^{x}(1-p)^{1-x}$ applies on the support $x \in \lbrace0, 1\rbrace$, extended by $\pi(x \mid p) = 0$ for $x \in ℝ \setminus \lbrace0, 1\rbrace$ (`ProbabilityTheory.bernoulliMeasure` in `Mathlib`, which replaces the deprecated `PMF.bernoulli`; Johnson, Kemp, and Kotz (2005, Chapter 3)). For $0 \lt p \lt 1$, $\pi(0 \mid p) = 1 - p \gt 0$, $\pi(1 \mid p) = p \gt 0$, and $\sum _ {x=0}^{1} \pi(x \mid p) = (1 - p) + p = 1$, with step-function CDF $F(x \mid p) = 0$ for $x \lt 0$, ${1} - p$ for $0 \le x \lt 1$, and ${1}$ for $x \ge 1$; under the convention $0^{0} = 1$, the formula also extends to the degenerate Dirac boundary cases $p = 0$ ($ℙ[X = 0] = 1$) and $p = 1$ ($ℙ[X = 1] = 1$). Conditional on covariates, this law underpins binary response econometrics in companion `hansen_2022_econometrics :: Definition (25.2 response probability)` and `hansen_2022_econometrics :: Result (25.2 regression representation of binary choice)`.

**Note.** Section 3.2 Bernoulli Distribution. Source passage: Ch_03/Ch_03.md, lines 18-34; manuscript p. 56.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816)

---

### Result (3.2 Bernoulli moments)

**Depends on:** Definition (3.2 Bernoulli distribution)

**Regime.** One Bernoulli variable with $0\lt p\lt1$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =p \cr
    \mathop{\mathrm{var}}\nolimits[X] & =p(1-p) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Bernoulli moments and MGF): Since $X \in \lbrace0, 1\rbrace$ almost surely with $ℙ[X = 0] = 1 - p$ and $ℙ[X = 1] = p$ ($0 \lt p \lt 1$, or $p \in [0, 1]$), idempotence $X^{k} = X$ holds almost surely for every integer $k \ge 1$ (and every real $k \gt 0$), whence $𝔼[X^{k}] = 0^{k}(1 - p) + 1^{k}p = p$ (Bass (2024, Proposition 21.3)). Taking $k = 1$ gives $𝔼[X] = p$, and taking $k = 2$ gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] - (𝔼[X])^{2} = p - p^{2} = p(1 - p) = \frac{1}{4} - (p - \frac{1}{2})^{2} \in (0, \frac{1}{4}]$ for $0 \lt p \lt 1$ (attaining its maximum $\frac{1}{4}$ uniquely at $p = \frac{1}{2}$). By Definition 2.21 and Definition 2.22, the moment generating function and characteristic function are finite for all $t \in ℝ$ and equal $M _ {X}(t) = 𝔼[e^{t X}] = (1 - p)e^{0} + p e^{t} = 1 - p + p e^{t}$ and $C _ {X}(t) = 1 - p + p e^{i t}$.

**Note.** Section 3.2 Bernoulli Distribution. Source passage: Ch_03/Ch_03.md, lines 38-43; manuscript p. 56.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L24-L43)

---

### Definition (3.3 Rademacher distribution)

**Depends on:** none

**Statement.**
A **Rademacher** random variable is a two-point distribution. It is parameterized as

$$
    \begin{aligned}
    ℙ[X=-1] & =1 / 2 \cr
    ℙ[X=1] & =1 / 2 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Setting $\pi(x) = \frac{1}{2}\mathbb{1}\lbrace x \in \lbrace-1, 1\rbrace\rbrace$ (${0}$ for $x \in ℝ \setminus \lbrace-1, 1\rbrace$), we have $\pi(-1) + \pi(1) = \frac{1}{2} + \frac{1}{2} = 1$, exact symmetry $X \stackrel{d}{=} -X$ (`Definition (2.20 symmetric distribution)`), and the affine representation $X \stackrel{d}{=} 2B - 1$ for $B \sim \mathop{\mathrm{Bernoulli}}\nolimits(1/2)$ (`Definition (3.2 Bernoulli distribution)`). Independent Rademacher multipliers drive empirical-process symmetrization and Khinchine's inequality in Boucheron, Lugosi, and Massart (2013, Theorem 15.9) and companion `hansen_2022_econometrics :: Definition (B.4 Rademacher random variable)`, `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`, and `hansen_2022_econometrics :: Result (Khintchine's Inequality B.45)`.

**Note.** Section 3.3 Rademacher Distribution. Source passage: Ch_03/Ch_03.md, lines 47-54; manuscript p. 57.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (3.3 Rademacher moments)

**Depends on:** Definition (3.3 Rademacher distribution)

**Regime.** One Rademacher variable with equal probabilities at $-1$ and ${1}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =1 .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Rademacher moments and MGF): From $ℙ[X = -1] = ℙ[X = 1] = 1/2$, $𝔼[X] = (-1)(1/2) + (1)(1/2) = 0$. Because $X^{2} = 1$ almost surely, $𝔼[X^{2}] = 1$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] - (𝔼[X])^{2} = 1 - 0 = 1$ (more generally, $𝔼[X^{2k}] = 1$ and $𝔼[X^{2k-1}] = 0$ for every integer $k \ge 1$, giving minimal kurtosis $𝔼[X^{4}]/(\mathop{\mathrm{var}}\nolimits[X])^{2} = 1$ and excess kurtosis $-2$). By Definition 2.21 and Definition 2.22, for all $t \in ℝ$ its characteristic function is $C _ {X}(t) = \cos(t)$ and its moment generating function is $M _ {X}(t) = \frac{1}{2}e^{-t} + \frac{1}{2}e^{t} = \cosh(t) = \sum _ {k=0}^{\infty} \frac{t^{2k}}{(2k)!} \le \sum _ {k=0}^{\infty} \frac{t^{2k}}{2^{k}k!} = \exp(t^{2}/2)$ (since $(2k)! \ge 2^{k}k!$ for all $k \ge 0$), establishing exact ${1}$-sub-Gaussianity (companion `hansen_2022_econometrics :: Result (Exponential Inequality B.43)`).

**Note.** Section 3.3 Rademacher Distribution. Source passage: Ch_03/Ch_03.md, lines 56-61; manuscript p. 57.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L66-L80)

---

### Definition (3.4 binomial distribution)

**Depends on:** Definition (3.2 Bernoulli distribution)

**Statement.**
A **Binomial** random variable has support $\lbrace0,1, \ldots, n\rbrace$ and probability mass function

$$
    \begin{aligned}
    \pi(x \mid n, p) & =\binom{n}{x} p^{x}(1-p)^{n-x}, \quad x=0,1, \ldots, n \cr
    0 & \lt p\lt1 .
    \end{aligned}
$$

The binomial random variable equals the outcome of $n$ independent Bernoulli trials.
If you flip a coin $n$ times, the number of heads has a binomial distribution.

**Note (addendum).** Mathematical completion: Requires an integer trial count $n \in \lbrace1, 2, \dots\rbrace$ (extending to $n = 0$ and $p \in [0, 1]$ under $0^{0} = 1$), with $\pi(x \mid n, p) = 0$ for $x \notin \lbrace0, 1, \dots, n\rbrace$ (Johnson, Kemp, and Kotz (2005, Chapter 3)). Nonnegativity $\pi(x \mid n, p) \gt 0$ holds on $\lbrace0, \dots, n\rbrace$ since $\binom{n}{x} \ge 1$ and $0 \lt p \lt 1$, and normalization $\sum _ {x=0}^{n} \binom{n}{x} p^{x}(1-p)^{n-x} = (p + (1-p))^{n} = 1^{n} = 1$ follows from Theorem 1.11. More precisely, $X$ equals the sum $X = \sum _ {i=1}^{n} B _ {i}$ of $n$ mutually independent $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ trials (`Definition (3.2 Bernoulli distribution)`): each binary vector $(b _ {1}, \dots, b _ {n}) \in \lbrace0, 1\rbrace^{n}$ with $\sum _ {i=1}^{n} b _ {i} = x$ has probability $\prod _ {i=1}^{n} p^{b _ {i}}(1-p)^{1-b _ {i}} = p^{x}(1-p)^{n-x}$ by independence, and summing over the $\binom{n}{x}$ such vectors gives $ℙ[X = x] = \binom{n}{x} p^{x}(1-p)^{n-x}$ (whereas sampling $n$ units without replacement from a finite dichotomous population yields the hypergeometric distribution).

**Note.** Section 3.4 Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 65-75; manuscript p. 57.

**Note (references).** (1) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816)

---

### Result (3.4 binomial moments)

**Depends on:** Definition (3.4 binomial distribution)

**Regime.** A count from $n$ independent Bernoulli trials with $0\lt p\lt1$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =n p \cr
    \mathop{\mathrm{var}}\nolimits[X] & =n p(1-p) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of binomial moments, MGF, and convolution): Directly from $\pi(x \mid n, p)$ for integer $n \ge 1$, the factorial identity $x\binom{n}{x} = n\binom{n-1}{x-1}$ ($1 \le x \le n$) and Theorem 1.11 give $𝔼[X] = \sum _ {x=1}^{n} x\binom{n}{x}p^{x}(1-p)^{n-x} = np\sum _ {j=0}^{n-1}\binom{n-1}{j}p^{j}(1-p)^{n-1-j} = np$. Similarly, using $x(x-1)\binom{n}{x} = n(n-1)\binom{n-2}{x-2}$ for $2 \le x \le n$ (and $𝔼[X(X-1)] = 0$ when $n = 1$) gives $𝔼[X(X-1)] = n(n-1)p^{2}$, so $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X(X-1)] + 𝔼[X] - (𝔼[X])^{2} = n(n-1)p^{2} + np - n^{2}p^{2} = np(1-p)$ (equivalently, writing $X = \sum _ {i=1}^{n} B _ {i}$ with i.i.d. $B _ {i} \sim \mathop{\mathrm{Bernoulli}}\nolimits(p)$ and applying `Result (3.2 Bernoulli moments)` gives $𝔼[X] = n𝔼[B _ {1}] = n p$ and $\mathop{\mathrm{var}}\nolimits[X] = n\mathop{\mathrm{var}}\nolimits[B _ {1}] = np(1-p){}$). For all $t \in ℝ$, Definition 2.21 and Theorem 1.11 yield the MGF $M _ {X}(t) = \sum _ {x=0}^{n}\binom{n}{x}(pe^{t})^{x}(1-p)^{n-x} = (1 - p + pe^{t})^{n} \lt \infty$; hence by `Result (2.23 MGF characterizes the distribution)`, independent $X _ {1} \sim \mathop{\mathrm{Binomial}}\nolimits(n _ {1}, p)$ and $X _ {2} \sim \mathop{\mathrm{Binomial}}\nolimits(n _ {2}, p)$ satisfy $X _ {1} + X _ {2} \sim \mathop{\mathrm{Binomial}}\nolimits(n _ {1} + n _ {2}, p)$.

**Note.** Section 3.4 Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 77-82; manuscript p. 57.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L155-L183)

---

### Definition (3.5 multinomial trial)

**Depends on:** none

**Statement.**
The term **multinomial** has two uses in econometrics.

(1) A single **multinomial** random variable or **multinomial trial** is a $K$-point distribution with support $\left\lbrace x _ {1}, \ldots, x _ {K}\right\rbrace$. The probability mass function is

$$
    \begin{aligned}
    \pi\left(x _ {j} \mid p _ {1}, \ldots, p _ {K}\right) & =p _ {j} \cr
    \sum _ {j=1}^{K} p _ {j} & =1 .
    \end{aligned}
$$

This can be written as

$$
    \pi\left(x _ {j} \mid p _ {1}, \ldots, p _ {K}\right)=p _ {1}^{x _ {1}} p _ {2}^{x _ {2}} \cdots p _ {K}^{x _ {K}} .
$$

A multinomial can be used to model categorical outcomes (e.g. car, bicycle, bus, or walk), ordered numerical outcomes (a roll of a $K$-sided die), or numerical outcomes on any set of support points. This is the most common usage of the term “multinomial” in econometrics.

**Note (addendum).** The product form $p _ 1^{x _ 1}p _ 2^{x _ 2}\cdots p _ K^{x _ K}$ printed for $\pi(x _ j\mid p _ 1,\ldots,p _ K)$ does not equal $p _ j$ if its exponents are the support points $x _ 1,\ldots,x _ K$ defined just before it. It equals $p _ j$ when the exponents are read as category indicators: one for the realised category $j$ and zero for the others.

**Note (addendum).** Mathematical completion: Well-posedness requires an integer $K \ge 1$, distinct support points $x _ {1}, \dots, x _ {K}$ (if $x _ {j} = x _ {\ell}$ for $j \ne \ell$ with $p _ {j} \ne p _ {\ell}$, $\pi(x _ {j} \mid p _ {1}, \dots, p _ {K}) = p _ {j}$ is not well-defined as a function of the outcome), and nonnegativity $p _ {j} \ge 0$ for every $j \in \lbrace1, \dots, K\rbrace$ ($p _ {j} \gt 0$ so all $K$ points belong to the support), since $\sum _ {j=1}^{K} p _ {j} = 1$ alone permits negative weights. Writing $d _ {k} = \mathbb{1}\lbrace X = x _ {k}\rbrace \in \lbrace0, 1\rbrace$ ($\sum _ {k=1}^{K} d _ {k} = 1$), the indicator product representation $ℙ[X = x _ {j}] = \prod _ {k=1}^{K} p _ {k}^{d _ {k}}$ holds on the probability simplex $\lbrace(p _ {1}, \dots, p _ {K}) : p _ {k} \ge 0,\thinspace \sum _ {k=1}^{K} p _ {k} = 1\rbrace$ under $0^{0} = 1$, forming the single-observation likelihood in companion `hansen_2022_econometrics :: Definition (26.2 multinomial response and response probability)` and `hansen_2022_econometrics :: Definition (26.3 simple multinomial logit)`; note also that purely categorical outcomes must be numerically encoded ($x _ {j} \in ℝ$) before expectations or variances can be formed.

**Note.** Section 3.5 Multinomial Distribution. Source passage: Ch_03/Ch_03.md, lines 96-113; manuscript p. 58.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (3.5 multinomial trial moments)

**Depends on:** Definition (3.5 multinomial trial)

**Regime.** One multinomial trial on $K$ support points with probabilities summing to one.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\sum _ {j=1}^{K} p _ {j} x _ {j} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\sum _ {j=1}^{K} p _ {j} x _ {j}^{2}-\left(\sum _ {j=1}^{K} p _ {j} x _ {j}\right)^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of multinomial trial moments and MGF): Assuming distinct real support points $x _ {1}, \dots, x _ {K} \in ℝ$ and $p _ {j} \ge 0$ with $\sum _ {j=1}^{K} p _ {j} = 1$, finite support guarantees that all moments and the MGF exist (Bass (2024, Proposition 21.3)): $𝔼[X] = \sum _ {j=1}^{K} x _ {j}ℙ[X = x _ {j}] = \sum _ {j=1}^{K} p _ {j}x _ {j}$ and $𝔼[X^{2}] = \sum _ {j=1}^{K} p _ {j}x _ {j}^{2}$. Setting $\mu = 𝔼[X]$, linearity of finite sums gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - \mu)^{2}] = \sum _ {j=1}^{K} p _ {j}(x _ {j} - \mu)^{2} = \sum _ {j=1}^{K} p _ {j}x _ {j}^{2} - 2\mu\sum _ {j=1}^{K} p _ {j}x _ {j} + \mu^{2}\sum _ {j=1}^{K} p _ {j} = \sum _ {j=1}^{K} p _ {j}x _ {j}^{2} - (\sum _ {j=1}^{K} p _ {j}x _ {j})^{2} \ge 0$ (with equality if and only if $p _ {j _ {0}} = 1$ at a single point $x _ {j _ {0}}$, cf. `Result (2.16 variance and degeneracy)`), and Definition 2.21 gives $M _ {X}(t) = \sum _ {j=1}^{K} p _ {j}e^{tx _ {j}} \lt \infty$ for all $t \in ℝ$.

**Note.** Section 3.5 Multinomial Distribution. Source passage: Ch_03/Ch_03.md, lines 115-120; manuscript p. 58.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L187-L216)

---

### Definition (3.5 multinomial counts)

**Depends on:** Definition (3.5 multinomial trial)

**Statement.**
(2) A **multinomial** is the set of outcomes from $n$ independent single multinomial trials. It is the sum of outcomes for each category, and is thus a set $\left(X _ {1}, \ldots, X _ {K}\right)$ of random variables satisfying $\sum _ {j=1}^{K} X _ {k}=n$. The probability mass function is

$$
    \begin{aligned}
    ℙ\left[X _ {1}=x _ {1}, \ldots, X _ {K}=x _ {k} \mid n, p _ {1}, \ldots, p _ {K}\right] & =\frac{n!}{x _ {1}!\cdots x _ {K}!} p _ {1}^{x _ {1}} p _ {2}^{x _ {2}} \cdots p _ {K}^{x _ {K}} \cr
    \sum _ {j=1}^{K} x _ {k} & =n \cr
    \sum _ {j=1}^{K} p _ {j} & =1 .
    \end{aligned}
$$

**Note (printed slip).** Three subscripts are printed with a lower-case $k$: the constraint on the counts reads $\sum _ {j=1}^{K} X _ {k}=n$, the event in the mass function ends with $X _ {K}=x _ {k}$, and the constraint on its arguments reads $\sum _ {j=1}^{K} x _ {k}=n$. Read $\sum _ {j=1}^{K} X _ {j}=n$, $X _ {K}=x _ {K}$ and $\sum _ {j=1}^{K} x _ {j}=n$.

**Note (addendum).** Mathematical completion: Requires integers $K \ge 1$ and $n \ge 1$ (or $n \ge 0$), probabilities $p _ {j} \ge 0$ with $\sum _ {j=1}^{K} p _ {j} = 1$ (using $0^{0} = 1$), and count vectors $(x _ {1}, \dots, x _ {K}) \in 𝒮 _ {n,K} := \lbrace(x _ {1}, \dots, x _ {K}) \in \lbrace0, 1, \dots, n\rbrace^{K} : \sum _ {j=1}^{K} x _ {j} = n\rbrace$ (with zero mass outside $𝒮 _ {n,K}$; Johnson, Kotz, and Balakrishnan (1997, Chapter 35)). In $n$ independent trials, each ordered sequence having $x _ {j}$ outcomes in category $j$ has probability $\prod _ {j=1}^{K} p _ {j}^{x _ {j}}$, and partitioning $\lbrace1, \dots, n\rbrace$ into $K$ labeled subsets of sizes $x _ {1}, \dots, x _ {K}$ yields $\binom{n}{x _ {1}}\binom{n-x _ {1}}{x _ {2}}\cdots\binom{x _ {K}}{x _ {K}} = \frac{n!}{x _ {1}!\cdots x _ {K}!}$ such sequences; inducting on $K$ via Theorem 1.11 (summing first over $(x _ {1}, \dots, x _ {K-1}) \in 𝒮 _ {n-x _ {K}, K-1}$ at fixed $x _ {K} \in \lbrace0, \dots, n\rbrace$ to obtain $(p _ {1} + \dots + p _ {K-1})^{n-x _ {K}}$, then summing over $x _ {K}$) gives the Multinomial Theorem $\sum _ {(x _ {1},\dots,x _ {K}) \in 𝒮 _ {n,K}} \frac{n!}{x _ {1}!\cdots x _ {K}!} p _ {1}^{x _ {1}}\cdots p _ {K}^{x _ {K}} = (p _ {1} + \dots + p _ {K})^{n} = 1$. Writing $X _ {j} = \sum _ {i=1}^{n} D _ {ij}$ where $D _ {ij} \in \lbrace0, 1\rbrace$ indicates category $j$ on trial $i$ shows that $X _ {j} \sim \mathop{\mathrm{Binomial}}\nolimits(n, p _ {j})$ with $𝔼[X _ {j}] = n p _ {j}$, $\mathop{\mathrm{var}}\nolimits[X _ {j}] = np _ {j}(1-p _ {j})$, $\mathop{\mathrm{cov}}\nolimits(X _ {j}, X _ {\ell}) = n(𝔼[D _ {1j}D _ {1\ell}] - p _ {j}p _ {\ell}) = -np _ {j}p _ {\ell}$ for $j \ne \ell$ (singular covariance matrix $n(\mathop{\mathrm{diag}}\nolimits(𝒑) - 𝒑𝒑^{\prime})$ because $𝟏^{\prime}X = n$), and joint MGF $M _ {X}(t _ {1}, \dots, t _ {K}) = 𝔼[\exp(\sum _ {j=1}^{K} t _ {j}X _ {j})] = (\sum _ {j=1}^{K} p _ {j}e^{t _ {j}})^{n}$ for all $(t _ {1}, \dots, t _ {K}) \in ℝ^{K}$.

**Note.** Section 3.5 Multinomial Distribution. Source passage: Ch_03/Ch_03.md, lines 122-130; manuscript p. 58.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1997): *Discrete Multivariate Distributions*, Wiley. · [ISBN 0-471-12844-9](https://openlibrary.org/isbn/0471128449)

---

### Definition (3.6 Poisson distribution)

**Depends on:** none

**Statement.**
A **Poisson** random variable has support on the non-negative integers.

$$
    \begin{aligned}
    \pi(x \mid \lambda) & =\frac{e^{-\lambda} \lambda^{x}}{x!}, \quad x=0,1,2 \ldots, \cr
    \lambda & \gt0 .
    \end{aligned}
$$

The parameter $\lambda$ indexes the mean and spread. In economics the Poisson distribution is often used for arrival times. Econometricians use it for count (integer-valued) data.

**Note (addendum).** The text describes the Poisson distribution as a model for arrival times. In a Poisson process this distribution describes the number of arrivals in an interval, while the time between arrivals is exponential.

**Note (addendum).** Mathematical completion: Setting $\pi(x \mid \lambda) = 0$ for $x \notin ℕ _ {0} := \lbrace0, 1, 2, \dots\rbrace$, for every ${\lambda \gt 0}$ (and $\lambda = 0$ under $0^{0} = 1$, giving unit mass at ${0}$) we have $\pi(x \mid \lambda) \gt 0$ on $ℕ _ {0}$ and $\sum _ {x=0}^{\infty} \pi(x \mid \lambda) = e^{-\lambda}\sum _ {x=0}^{\infty} \frac{\lambda^{x}}{x!} = e^{-\lambda}e^{\lambda} = 1$ from the Maclaurin series of $\exp(\lambda)$ (`Definition A.10`; Johnson, Kemp, and Kotz (2005, Chapter 4)). The Poisson law arises as the rare-event limit of `Definition (3.4 binomial distribution)` (Bass (2024, Proposition 21.47)): if $X _ {n} \sim \mathop{\mathrm{Binomial}}\nolimits(n, p _ {n})$ with $np _ {n} \to \lambda \gt 0$, then for each fixed $x \in ℕ _ {0}$, $\pi(x \mid n, p _ {n}) = \frac{(np _ {n})^{x}}{x!}\prod _ {j=0}^{x-1}(1 - \frac{j}{n})(1 - p _ {n})^{-x}(1 - p _ {n})^{n} \to \frac{e^{-\lambda}\lambda^{x}}{x!}$ as $n \to \infty$ since $(1 - p _ {n})^{n} = \exp(n\log(1 - p _ {n})) \to e^{-\lambda}$ (cf. part 2 of Theorem A.7), and is uniquely characterized on $ℕ _ {0}$ by the Stein–Chen identity $𝔼[\lambda g(X+1) - Xg(X)] = 0$ for bounded $g$ (Ross (2011, Lemma 4.1)). In econometrics, conditional Poisson laws define count-data regression and pseudo-maximum likelihood in companion `hansen_2022_econometrics :: Definition (26.11 count data and Poisson regression)` and `hansen_2022_econometrics :: Result (26.11 Poisson QMLE under CEF specification)`.

**Note.** Section 3.6 Poisson Distribution. Source passage: Ch_03/Ch_03.md, lines 134-143; manuscript p. 58.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816) (4) Ross, N. (2011), "Fundamentals of Stein's method", Probability Surveys 8, 210-293. · [DOI 10.1214/11-PS182](https://doi.org/10.1214/11-PS182)

---

### Result (3.6 Poisson moments)

**Depends on:** Definition (3.6 Poisson distribution)

**Regime.** One Poisson count with ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\lambda \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\lambda .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Poisson moments, MGF, and convolution): For ${\lambda \gt 0}$, all series below have nonnegative terms (Bass (2024, Proposition 7.6)). Re-indexing with $j = x - 1$ gives $𝔼[X] = \sum _ {x=1}^{\infty} x\frac{e^{-\lambda}\lambda^{x}}{x!} = \lambda e^{-\lambda}\sum _ {j=0}^{\infty} \frac{\lambda^{j}}{j!} = \lambda e^{-\lambda}e^{\lambda} = \lambda$. Similarly, re-indexing with $j = x - 2$ gives the second factorial moment $𝔼[X(X-1)] = \sum _ {x=2}^{\infty} x(x-1)\frac{e^{-\lambda}\lambda^{x}}{x!} = \lambda^{2}e^{-\lambda}\sum _ {j=0}^{\infty} \frac{\lambda^{j}}{j!} = \lambda^{2}$ (more generally, $𝔼[X(X-1)\cdots(X-k+1)] = \lambda^{k}$ for every integer $k \ge 1$), so $𝔼[X^{2}] = 𝔼[X(X-1)] + 𝔼[X] = \lambda^{2} + \lambda$ and $\mathop{\mathrm{var}}\nolimits[X] = (\lambda^{2} + \lambda) - \lambda^{2} = \lambda$ (equidispersion $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X]$). For every $t \in ℝ$, Definition 2.21 gives $M _ {X}(t) = \sum _ {x=0}^{\infty} e^{tx}\frac{e^{-\lambda}\lambda^{x}}{x!} = e^{-\lambda}\sum _ {x=0}^{\infty} \frac{(\lambda e^{t})^{x}}{x!} = \exp(\lambda(e^{t} - 1)) \lt \infty$, with cumulant generating function $\log M _ {X}(t) = \lambda(e^{t} - 1) = \sum _ {k=1}^{\infty} \lambda\frac{t^{k}}{k!}$ (`Definition (2.24 cumulant generating function)`, so every cumulant equals $\lambda$); consequently, by `Result (2.23 MGF characterizes the distribution)`, independent $X _ {1} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda _ {1})$ and $X _ {2} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda _ {2})$ satisfy $X _ {1} + X _ {2} \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda _ {1} + \lambda _ {2})$.

**Note.** Section 3.6 Poisson Distribution. Source passage: Ch_03/Ch_03.md, lines 145-150; manuscript p. 58.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L296-L318)

---

### Definition (3.7 negative binomial distribution)

**Depends on:** none

**Statement.**
A limitation of the Poisson model for count data is that the single parameter $\lambda$ controls both the mean and variance. An alternative is the **Negative Binomial**.

$$
    \begin{aligned}
    \pi(x \mid r, p) & =\binom{x+r-1}{x} p^{x}(1-p)^{r}, \quad x=0,1,2 \ldots, \cr
    0 & \lt p\lt1 \cr
    r & \gt0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $r \gt 0$ may be any positive real number (not merely an integer), the coefficient $\binom{x+r-1}{x}$ for $x \in ℕ _ {0}$ is defined via the rising factorial / gamma function (Definition A.20 and part 2 of Theorem A.28) as $\binom{x+r-1}{x} := \frac{\prod _ {j=0}^{x-1}(r+j)}{x!} = \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)}$ (equal to ${1}$ at $x = 0$, with $\pi(x \mid r, p) = 0$ for $x \notin ℕ _ {0}$; Johnson, Kemp, and Kotz (2005, Chapter 5)). For $r \gt 0$ and $0 \lt p \lt 1$, $\pi(x \mid r, p) \gt 0$ on $ℕ _ {0}$ and normalization $\sum _ {x=0}^{\infty} \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} p^{x}(1-p)^{r} = (1-p)^{-r}(1-p)^{r} = 1$ follows either from Newton's binomial series $(1-p)^{-r} = \sum _ {x=0}^{\infty} \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)}p^{x}$ on $\vert p\vert \lt 1$, or probabilistically as a Poisson–Gamma mixture: if $\Lambda \sim \mathop{\mathrm{gamma}}\nolimits(r, \frac{1-p}{p})$ (`Definition (3.17 gamma distribution)`) and $X \mid \Lambda \sim \mathop{\mathrm{Poisson}}\nolimits(\Lambda)$ (`Definition (3.6 Poisson distribution)`), part 3 of Theorem A.28 gives $ℙ[X = x] = \int _ {0}^{\infty} \frac{e^{-\lambda}\lambda^{x}}{x!}\frac{((1-p)/p)^{r}}{\Gamma(r)}\lambda^{r-1}e^{-\lambda(1-p)/p}\thinspace d\lambda = \frac{((1-p)/p)^{r}}{x!\thinspace\Gamma(r)}\int _ {0}^{\infty} \lambda^{(x+r)-1}e^{-\lambda/p}\thinspace d\lambda = \frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)}p^{x}(1-p)^{r}$, and summing over $x \in ℕ _ {0}$ via Tonelli's Theorem (Bass (2024, Theorem 11.3); equivalently `Theorem A.25` applied to the increasing partial sums) yields ${1}$, directly underlying companion `hansen_2022_econometrics :: Definition (26.11 negative binomial regression model)`. Note the parameterization convention: for integer $r \ge 1$, $X \in \lbrace0, 1, 2, \dots\rbrace$ counts $\text{probability-}p$ events before the $r$-th $\text{probability-}(1-p)$ event; at $r = 1$ this gives the geometric distribution $\pi(x \mid 1, p) = p^{x}(1-p)$ on ${\lbrace0, 1, 2, \dots\rbrace}$ (whereas the trial-number geometric convention $Y = X + 1$ on ${\lbrace1, 2, \dots\rbrace}$ has PMF $p^{y-1}(1-p)$, mean ${1}/(1-p)$, and the same variance $p/(1-p)^{2}$).

**Note.** Section 3.7 Negative Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 156-164; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816)

---

### Result (3.7 negative binomial moments)

**Depends on:** Definition (3.7 negative binomial distribution)

**Regime.** One negative binomial count with $0\lt p\lt1$ and $r\gt0$.

**Delivers.** Mean and variance.

**Statement.**
The distribution has two parameters, so the mean and variance are freely varying.

$$
    \begin{aligned}
    𝔼[X] & =\frac{p r}{1-p} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{p r}{(1-p)^{2}} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** The text describes the mean and variance as freely varying. The displayed variance is the displayed mean divided by ${1}-p$, so it must exceed the mean for the parameter range given.

**Note (addendum).** Mathematical completion (omitted proof of negative binomial moments, MGF, and convolution): For $r \gt 0$ and $0 \lt p \lt 1$, part 2 of Theorem A.28 gives $x\frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} = r\frac{\Gamma((x-1)+(r+1))}{(x-1)!\thinspace\Gamma(r+1)}$ for $x \ge 1$. Summing this nonnegative series (Bass (2024, Proposition 7.6)) and applying PMF normalization at $(r+1, p)$ yields $𝔼[X] = \frac{pr}{1-p}\sum _ {j=0}^{\infty} \binom{j+r}{j}p^{j}(1-p)^{r+1} = \frac{pr}{1-p}$. Likewise, $x(x-1)\frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} = r(r+1)\binom{(x-2)+r+1}{x-2}$ for $x \ge 2$ gives $𝔼[X(X-1)] = \frac{p^{2}r(r+1)}{(1-p)^{2}}$, whence $\mathop{\mathrm{var}}\nolimits[X] = \frac{p^{2}r(r+1)}{(1-p)^{2}} + \frac{pr}{1-p} - \frac{p^{2}r^{2}}{(1-p)^{2}} = \frac{pr}{(1-p)^{2}}$ (equivalently, under the Poisson–Gamma mixture $X \mid \Lambda \sim \mathop{\mathrm{Poisson}}\nolimits(\Lambda)$ with $\Lambda \sim \mathop{\mathrm{gamma}}\nolimits(r, \frac{1-p}{p})$, Theorem 4.13 and Theorem 4.14 give $𝔼[X] = 𝔼[\Lambda] = \frac{pr}{1-p}$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[\Lambda] + \mathop{\mathrm{var}}\nolimits[\Lambda] = \frac{pr}{1-p} + \frac{p^{2}r}{(1-p)^{2}} = \frac{pr}{(1-p)^{2}}$, attaining every overdispersed pair $(\mu, \sigma^{2})$ with $\sigma^{2} \gt \mu \gt 0$ uniquely via $p = 1 - \mu/\sigma^{2} \in (0, 1)$ and $r = \mu^{2}/(\sigma^{2} - \mu) \gt 0$, cf. companion `hansen_2022_econometrics :: Definition (26.11 negative binomial regression model)`). By Definition 2.21, $M _ {X}(t) = \sum _ {x=0}^{\infty} \binom{x+r-1}{x}(pe^{t})^{x}(1-p)^{r}$ converges if and only if $pe^{t} \lt 1$, i.e., $t \lt -\log p$, where $M _ {X}(t) = \left(\frac{1-p}{1-pe^{t}}\right)^{r}$, whereas for $t \ge -\log p$ ($pe^{t} \ge 1$), Stirling's Approximation (part 8 of Theorem A.28) gives $\frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} \sim \frac{x^{r-1}}{\Gamma(r)}$ as $x \to \infty$ and $\sum _ {x=1}^{\infty} x^{r-1} = +\infty$ for every $r \gt 0$, forcing $M _ {X}(t) = +\infty$; on $t \lt -\log p$, `Result (2.23 MGF characterizes the distribution)` shows independent $\mathop{\mathrm{NegBin}}\nolimits(r _ {1}, p)$ and $\mathop{\mathrm{NegBin}}\nolimits(r _ {2}, p)$ variables sum to $\mathop{\mathrm{NegBin}}\nolimits(r _ {1} + r _ {2}, p)$.

**Note.** Section 3.7 Negative Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 166-173; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L530-L572). Also: [`result_3_7_negative_binomial_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L574-L582)

---

### Definition (3.8 uniform distribution)

**Depends on:** none

**Statement.**
A **Uniform** random variable, typically written $U[a, b]$, has density

$$
    \begin{gathered}
    f(x \mid a, b)=\frac{1}{b-a}, \quad a \leq x \leq b
    \end{gathered}
$$

**Note (addendum).** Mathematical completion: Requires finite real endpoints satisfying $-\infty \lt a \lt b \lt \infty$ (if $a = b$ the denominator $b - a$ vanishes and the limit law is the Dirac point mass at $a$ with no Lebesgue density, while if $a \gt b$ then $f(x \mid a, b) \lt 0$ violates Theorem 2.3), together with $f(x \mid a, b) = 0$ for $x \notin [a, b]$ (Johnson, Kotz, and Balakrishnan (1995, Chapter 26)). Under $a \lt b$, $f(x \mid a, b) \ge 0$ everywhere and $\int _ {-\infty}^{\infty} f(x \mid a, b)\thinspace dx = \int _ {a}^{b} \frac{1}{b-a}\thinspace dx = 1$, with continuous CDF $F(x \mid a, b) = 0$ for $x \lt a$, $(x - a)/(b - a)$ for $a \le x \le b$, and ${1}$ for $x \gt b$ (including or excluding the Lebesgue-null endpoints $\lbrace a, b\rbrace$ defines the identical probability measure, and for $U \sim U[0, 1]$ and any CDF $G$, $G^{-1}(U) := \sup\lbrace y : G(y) \lt U\rbrace$ has law $G$ by Bass (2024, Proposition 21.2)).

**Note.** Section 3.8 Uniform Distribution. Source passage: Ch_03/Ch_03.md, lines 177-183; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

### Result (3.8 uniform moments)

**Depends on:** Definition (3.8 uniform distribution)

**Regime.** One $U[a,b]$ variable.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{gathered}
    𝔼[X]=\frac{b+a}{2} \cr
    \mathop{\mathrm{var}}\nolimits[X]=\frac{(b-a)^{2}}{12} .
    \end{gathered}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of uniform moments and MGF): Assuming $-\infty \lt a \lt b \lt \infty$, compact support $[a, b]$ ensures that all moments and the MGF are finite. Integrating directly gives $𝔼[X^{k}] = \frac{1}{b-a}\int _ {a}^{b} x^{k}\thinspace dx = \frac{b^{k+1} - a^{k+1}}{(k+1)(b-a)}$ for every integer $k \ge 0$; at $k = 1$, $𝔼[X] = \frac{b^{2} - a^{2}}{2(b-a)} = \frac{b+a}{2}$. Setting $\mu = (a+b)/2$ and $u = x - \mu \in [-(b-a)/2, (b-a)/2]$, odd central moments vanish and even central moments equal $𝔼[(X - \mu)^{2m}] = \frac{1}{b-a}\int _ {-(b-a)/2}^{(b-a)/2} u^{2m}\thinspace du = \frac{(b-a)^{2m}}{(2m+1)2^{2m}}$, yielding $\mathop{\mathrm{var}}\nolimits[X] = \frac{(b-a)^{2}}{12}$ at $m = 1$ (and kurtosis ${9}/5$, excess kurtosis $-6/5$, at $m = 2$). By Definition 2.21, for all $t \in ℝ$, $M _ {X}(t) = \frac{e^{tb} - e^{ta}}{t(b-a)}$ for $t \ne 0$ and $M _ {X}(0) = 1$.

**Note.** Section 3.8 Uniform Distribution. Source passage: Ch_03/Ch_03.md, lines 185-190; manuscript p. 59.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L25-L65)

---

### Definition (3.9 exponential distribution)

**Depends on:** none

**Statement.**
An **Exponential** random variable has density

$$
    \begin{aligned}
    f(x \mid \lambda) & =\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right), \quad x \geq 0 \cr
    \lambda & \gt0 .
    \end{aligned}
$$

**Note (printed slip).** The text says the exponential density is displayed in Figure 3.2(b) for $\lambda=1$. In Figure 3.2 the exponential density is panel (a); panel (b) is the double exponential.

**Note (addendum).** Mathematical completion: Setting $f(x \mid \lambda) = 0$ for $x \lt 0$, note that ${\lambda \gt 0}$ here is a **scale** parameter (inverse rate), whereas much of probability theory and `Example (10.5 exponential rate transformation)` parameterize the exponential law by its **rate** $\theta = 1/\lambda \gt 0$ with density $\theta e^{-\theta x}$ (Ross (2011, Definition 5.1); `ProbabilityTheory.expMeasure` in `Mathlib`; Johnson, Kotz, and Balakrishnan (1994, Chapter 19)). On $[0, \infty)$, $f(x \mid \lambda) \gt 0$ and $\int _ {-\infty}^{\infty} f(x \mid \lambda)\thinspace dx = \int _ {0}^{\infty} \lambda^{-1}e^{-x/\lambda}\thinspace dx = \lim _ {R \to \infty}(1 - e^{-R/\lambda}) = 1$, with CDF $F(x \mid \lambda) = (1 - e^{-x/\lambda})\mathbb{1}\lbrace x \ge 0\rbrace$, constant hazard rate $\frac{f(x \mid \lambda)}{1 - F(x \mid \lambda)} = \frac{1}{\lambda}$ on $[0, \infty)$, and the characterizing memoryless property $ℙ[X \gt s + t \mid X \gt s] = e^{-(s+t)/\lambda}/e^{-s/\lambda} = e^{-t/\lambda} = ℙ[X \gt t]$ for all $s, t \ge 0$.

**Note.** Section 3.9 Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 194-201; manuscript p. 59.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Ross, N. (2011), "Fundamentals of Stein's method", Probability Surveys 8, 210-293. · [DOI 10.1214/11-PS182](https://doi.org/10.1214/11-PS182)

---

### Result (3.9 exponential moments)

**Depends on:** Definition (3.9 exponential distribution)

**Regime.** One exponential variable with scale ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\lambda \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\lambda^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of exponential moments and MGF): For ${\lambda \gt 0}$ and real $p \in ℝ$, substituting $u = x/\lambda$ ($dx = \lambda\thinspace du$) and applying Definition A.20 shows that $𝔼[X^{p}] = \lambda^{p}\int _ {0}^{\infty} u^{p}e^{-u}\thinspace du$ converges if and only if $p \gt -1$, where $𝔼[X^{p}] = \lambda^{p}\Gamma(p+1)$ (and $𝔼[X^{p}] = +\infty$ for $p \le -1$); for integers $k \ge 0$, part 1 of Theorem A.28 gives $𝔼[X^{k}] = k!\thinspace\lambda^{k}$ (matching the integrated-tail identity $𝔼[X^{k}] = \int _ {0}^{\infty} kx^{k-1}e^{-x/\lambda}\thinspace dx$ of Bass (2024, Proposition 21.4)). Setting $k = 1$ and $k = 2$ yields $𝔼[X] = \lambda$ and $𝔼[X^{2}] = 2\lambda^{2}$, whence $\mathop{\mathrm{var}}\nolimits[X] = 2\lambda^{2} - \lambda^{2} = \lambda^{2}$ (skewness ${2}$, excess kurtosis ${6}$). By Definition 2.21, $M _ {X}(t) = \int _ {0}^{\infty} \lambda^{-1}\exp(-x(\lambda^{-1} - t))\thinspace dx$ converges if and only if $t \lt 1/\lambda$, where $M _ {X}(t) = (1 - \lambda t)^{-1}$, and equals $+\infty$ for $t \ge 1/\lambda$ (since $\exp(-x(\lambda^{-1} - t)) \ge 1$ on $[0, \infty)$ when $t \ge 1/\lambda$).

**Note.** Section 3.9 Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 205-210; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L69-L91)

---

### Result (3.9 negative log of a uniform variable)

**Depends on:** Definition (3.8 uniform distribution), Definition (3.9 exponential distribution)

**Regime.** One $U[0,1]$ variable.

**Delivers.** Unit-scale exponential distribution.

**Statement.**
If $U \sim U[0,1]$ then $X=-\log U \sim \mathop{\mathrm{exponential}}\nolimits(1)$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $-\log U \sim \mathop{\mathrm{exponential}}\nolimits(1){}$): Because $U \sim U[0, 1]$ (`Definition (3.8 uniform distribution)`) satisfies $ℙ[U = 0] = 0$, we have $U \in (0, 1]$ almost surely, so $X = -\log U \in [0, \infty)$ is well-defined almost surely. For $x \lt 0$, $e^{-x} \gt 1$ implies $ℙ[X \le x] = ℙ[U \ge e^{-x}] = 0$; for $x \ge 0$, $e^{-x} \in (0, 1]$ and strict decrease of $-\log$ on $(0, 1]$ give $ℙ[X \le x] = ℙ[U \ge e^{-x}] = 1 - e^{-x}$ (since $ℙ[U = e^{-x}] = 0$). Differentiating $F _ {X}(x) = (1 - e^{-x})\mathbb{1}\lbrace x \ge 0\rbrace$ on $(0, \infty)$ yields $f _ {X}(x) = e^{-x}$, the $\mathop{\mathrm{exponential}}\nolimits(1)$ density of `Definition (3.9 exponential distribution)` (more generally, $-\lambda\log U = F _ {\lambda}^{-1}(1 - U) \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ for ${\lambda \gt 0}$, cf. Bass (2024, Proposition 21.2)).

**Note.** Section 3.9 Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 212-212; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L93-L150)

---

### Definition (3.10 double exponential distribution)

**Depends on:** none

**Statement.**
A **Double Exponential** or **Laplace** random variable has density

$$
    \begin{aligned}
    f(x \mid \lambda) & =\frac{1}{2 \lambda} \exp \left(-\frac{\vert x\vert}{\lambda}\right), \quad x \in ℝ \cr
    \lambda & \gt0 .
    \end{aligned}
$$

**Note (printed slip).** The text says the double exponential density is displayed in Figure 3.2(c) for $\lambda=2$. Figure 3.2 has no panel (c); the double exponential density is panel (b).

**Note (addendum).** Mathematical completion: For ${\lambda \gt 0}$, $f(x \mid \lambda) \gt 0$ on $ℝ$ is symmetric ($f(-x \mid \lambda) = f(x \mid \lambda){}$) and satisfies $\int _ {-\infty}^{\infty} f(x \mid \lambda)\thinspace dx = 2\int _ {0}^{\infty} \frac{1}{2\lambda}e^{-x/\lambda}\thinspace dx = 1$, with continuous CDF $F(x \mid \lambda) = \frac{1}{2}e^{x/\lambda}$ for $x \lt 0$ and $1 - \frac{1}{2}e^{-x/\lambda}$ for $x \ge 0$ (unique median ${0}$; Johnson, Kotz, and Balakrishnan (1995, Chapter 24)). Stochastically, $X \stackrel{d}{=} SY$ for independent Rademacher $S$ (`Definition (3.3 Rademacher distribution)`) and $Y \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$, and $X \stackrel{d}{=} Y _ {1} - Y _ {2}$ for independent $Y _ {1}, Y _ {2} \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ (by Theorem 4.25, $\int _ {\max(0,-x)}^{\infty} \lambda^{-2}e^{-(x+2y)/\lambda}\thinspace dy = \frac{1}{2\lambda}e^{-\vert x\vert/\lambda}$). In econometrics, the Laplace log-likelihood $-n\log(2\lambda) - \lambda^{-1}\sum _ {i=1}^{n} \vert Y _ {i} - X _ {i}^{\prime}\beta\vert$ makes the Least Absolute Deviations (LAD) median regression estimator the exact maximum likelihood estimator (and asymmetric Laplace check-loss yields $\tau$-quantile regression; see companion `hansen_2022_econometrics :: Theorem 24.1`, `hansen_2022_econometrics :: Definition (24.3 LAD estimator)`, and `hansen_2022_econometrics :: Theorem 24.2`).

**Note.** Section 3.10 Double Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 225-232; manuscript p. 60.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

### Result (3.10 double exponential moments)

**Depends on:** Definition (3.10 double exponential distribution)

**Regime.** One double exponential variable with ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =2 \lambda^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of double exponential moments and MGF): For ${\lambda \gt 0}$ and real $p \gt -1$, evenness of $\vert x\vert^{p}f(x \mid \lambda)$ and `Result (3.9 exponential moments)` give $𝔼[\vert X\vert^{p}] = 2\int _ {0}^{\infty} x^{p}\frac{1}{2\lambda}e^{-x/\lambda}\thinspace dx = \int _ {0}^{\infty} x^{p}\lambda^{-1}e^{-x/\lambda}\thinspace dx = \lambda^{p}\Gamma(p+1) \lt \infty$ ($k!\thinspace\lambda^{k}$ for integers $k \ge 0$). Because $𝔼\vert X\vert = \lambda \lt \infty$ and $f(\cdot \mid \lambda)$ is symmetric about ${0}$, Theorem 2.16 gives $𝔼[X] = 0$; taking $k = 2$ and $k = 4$ gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] = 2!\thinspace\lambda^{2} = 2\lambda^{2}$ and kurtosis $𝔼[X^{4}]/(\mathop{\mathrm{var}}\nolimits[X])^{2} = 24\lambda^{4}/(4\lambda^{4}) = 6$ (excess kurtosis ${3}$). By Definition 2.21, splitting $M _ {X}(t) = \frac{1}{2\lambda}\int _ {-\infty}^{0} e^{x(t + 1/\lambda)}\thinspace dx + \frac{1}{2\lambda}\int _ {0}^{\infty} e^{-x(1/\lambda - t)}\thinspace dx$ shows that both half-line integrals converge simultaneously if and only if $t + 1/\lambda \gt 0$ and $1/\lambda - t \gt 0$, i.e., $\vert t\vert \lt 1/\lambda$, yielding $M _ {X}(t) = \frac{1}{2(1 + \lambda t)} + \frac{1}{2(1 - \lambda t)} = \frac{1}{1 - \lambda^{2}t^{2}}$ for $\vert t\vert \lt 1/\lambda$ and $M _ {X}(t) = +\infty$ for $\vert t\vert \ge 1/\lambda$ (while Definition 2.22 gives $C _ {X}(t) = (1 + \lambda^{2}t^{2})^{-1}$ for all $t \in ℝ$).

**Note.** Section 3.10 Double Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 236-241; manuscript p. 60.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L292-L374). Also: [`result_3_10_double_exponential_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L376-L384)

---

[Next part](part_02.md)
