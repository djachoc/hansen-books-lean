[Probability and Statistics: records](../README.md) / [`ch10`](../ch10.md) / part 1 of 3

### Definition (10.2 parametric model and parameter space)

**Depends on:** none

**Statement.**
A **parametric model** for $X$ is a complete probability function depending on an unknown parameter vector $\theta$. (In many of the examples of this chapter the parameter $\theta$ will be scalar but in most actual applications the parameter will be a vector.) In the discrete case, we can write a parametric model as a probability mass function $\pi(X \mid \theta)$. In the continuous case, we can write it as a density function $f(x \mid \theta)$. The parameter $\theta$ belongs to a set $\Theta$ which is called the **parameter space**.

A parametric model specifies that the population distribution is a member of a specific collection of distributions. We often call the collection a **parametric family**.

**Note (addendum).** Mathematical completion: In measure-theoretic (`Mathlib` / `StatLean`) form, let $(𝒳, ℬ)$ be a measurable sample space, $\Theta \subseteq ℝ^{m}$ ($m \ge 1$) a non-empty parameter space, and $\mu$ a fixed $\sigma$-finite dominating measure on $(𝒳, ℬ)$—counting measure in the discrete case, Lebesgue measure in the continuous case, or a sum of singular and Lebesgue measures for mixed/censored laws (Bass (2024, Definition 13.1), Bass (2024, Theorem 13.4)). A dominated parametric statistical model is a family of probability measures $\lbrace P _ {\theta} : \theta \in \Theta\rbrace$ with $P _ {\theta} \ll \mu$ and Radon–Nikodym densities $p _ {\theta}(x) = \frac{dP _ {\theta}}{d\mu}(x) \ge 0$ such that $x \mapsto p _ {\theta}(x)$ is $ℬ$-measurable and $\int _ {𝒳} p _ {\theta}(x)\thinspace d\mu(x) = 1$ for all $\theta \in \Theta$, unifying discrete mass functions $\pi(x \mid \theta)$ (printed as $\pi(X \mid \theta)$ in the text), continuous densities $f(x \mid \theta)$, and mixed econometric likelihoods such as `hansen_2022_econometrics :: Definition (27.5 Tobit maximum likelihood estimator)`.

**Note.** The passage introduces the model, its parameter space and the parametric family together. Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 11-13; manuscript p. 192.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 10.1

**Depends on:** Definition (10.2 parametric model and parameter space)

**Statement.**
**Definition 10.1** A **model** for a random sample is the assumption that $X _ {i}, i=1, \ldots, n$, are i.i.d. with known density function $f(x \mid \theta)$ or mass function $\pi(x \mid \theta)$ with unknown parameter $\theta \in \Theta$.

**Note (addendum).** Mathematical completion: On the $n$-fold product measurable space $(𝒳^{n}, ℬ^{\otimes n})$ ($n \ge 1$), an i.i.d. random sample $(X _ {1}, \dots, X _ {n})$ from a dominated model $\lbrace P _ {\theta} : \theta \in \Theta\rbrace$ with $dP _ {\theta}/d\mu = p _ {\theta}$ induces the product probability measure $P _ {\theta}^{\otimes n}$, which is dominated by the $\sigma$-finite product measure $\mu^{\otimes n}$ (Bass (2024, Definition (product measure)), Bass (2024, Theorem 11.3)).

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 27-27; manuscript p. 192.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 10.2

**Depends on:** Definition 10.1

**Statement.**
**Definition 10.2** A model is **correctly specified** when there is a unique parameter value $\theta _ {0} \in \Theta$ such that $f\left(x \mid \theta _ {0}\right)=f(x)$, the true data distribution. This parameter value $\theta _ {0}$ is called the **true parameter value**. The parameter $\theta _ {0}$ is **unique** if there is no other $\theta$ such that $f\left(x \mid \theta _ {0}\right)=f(x \mid \theta)$. A model is **mis-specified** if there is no parameter value $\theta \in \Theta$ such that $f(x \mid \theta)=f(x)$.

**Note (addendum).** Mathematical completion: Relative to a $\sigma$-finite dominating measure $\mu$ on $(𝒳, ℬ)$ with true distribution $P _ {0} \ll \mu$ ($dP _ {0}/d\mu = f$), equality of distributions $P _ {\theta} = P _ {0}$ means $f(x \mid \theta) = f(x)$ $\mu$-almost everywhere (Bass (2024, Theorem 13.4)) rather than pointwise at every $x \in 𝒳$, since modifying a density on a $\mu$-null set leaves $P _ {\theta}$ unchanged. Likewise, uniqueness of $\theta _ {0}$ is point identification of the parameterization $\theta \mapsto P _ {\theta}$ at $\theta _ {0}$ (Newey and McFadden (1994, Lemma 2.2)): $P _ {\theta} = P _ {\theta _ {0}}$ ($f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e.) implies $\theta = \theta _ {0}$; compare `hansen_2022_econometrics :: Definition (22.3 population criterion and identification)`. Note also the logical trichotomy between the two printed sentences: when $P _ {0} = P _ {\theta _ {0}}$ for some $\theta _ {0} \in \Theta$ that is not unique ($\exists \theta _ {1} \ne \theta _ {0}$ with $P _ {\theta _ {1}} = P _ {0}$, as in `Example (10.2 normal mixture identification)`), the model is distributionally correctly specified ($P _ {0} \in \lbrace P _ {\theta} : \theta \in \Theta\rbrace$) yet fails point identification, falling strictly between the two stated clauses.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 31-31; manuscript p. 193.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition 10.3

**Depends on:** Definition 10.1

**Statement.**
**Definition 10.3** The **likelihood function** is

$$
    L _ {n}(\theta) \equiv f\left(X _ {1}, \ldots, X _ {n} \mid \theta\right)=\prod _ {i=1}^{n} f\left(X _ {i} \mid \theta\right)
$$

for continuous random variables and

$$
    L _ {n}(\theta) \equiv \prod _ {i=1}^{n} \pi\left(X _ {i} \mid \theta\right)
$$

for discrete random variables.

**Note (addendum).** Mathematical completion: By Tonelli's theorem (Bass (2024, Theorem 11.3)) and Radon–Nikodym uniqueness (Bass (2024, Theorem 13.4)), for any fixed $\theta \in \Theta$ the product density $f _ {n}(x _ {1}, \dots, x _ {n} \mid \theta) = \prod _ {i=1}^{n} p _ {\theta}(x _ {i})$ is a valid Radon–Nikodym derivative $\frac{dP _ {\theta}^{\otimes n}}{d\mu^{\otimes n}}$ integrating to ${1}$ over $𝒳^{n}$. Because $L _ {n}(\theta)$ evaluates $p _ {\theta}(X _ {i})$ across all $\theta \in \Theta$ at a single realization $(X _ {1}, \dots, X _ {n})$—and modifying each $p _ {\theta}$ on a $\theta$-dependent $\mu$-null set $N _ {\theta}$ can alter $\sup _ {\theta \in \Theta} L _ {n}(\theta)$ when $\Theta$ is uncountable—formalization requires fixing a concrete version $(x, \theta) \mapsto p _ {\theta}(x)$ (for instance, continuous in $\theta$ for each $x$) before forming $L _ {n}(\theta)$; see van der Vaart (1998, Example 5.3) and `hansen_2022_econometrics :: Definition (5.5 likelihood)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 51-63; manuscript p. 193.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 10.4

**Depends on:** Definition 10.3

**Statement.**
**Definition 10.4** The **maximum likelihood estimator** $\widehat{\theta}$ of $\theta$ is the value which maximizes $L _ {n}(\theta)$ :

$$
    \widehat{\theta}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} L _ {n}(\theta) .
$$

**Note (addendum).** Mathematical completion: In general $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta) = \lbrace\theta^{\ast} \in \Theta : \forall \theta \in \Theta,\thinspace L _ {n}(\theta^{\ast}) \ge L _ {n}(\theta)\rbrace$ is a subset of $\Theta$ that may be empty (for instance on an open parameter space $\Theta = (0, 1)$ in the Bernoulli model when $\bar{X} _ {n} \in \lbrace0, 1\rbrace$, or in an unconstrained two-component normal mixture with unequal variances where $L _ {n}(\mu _ {1}, \sigma _ {1}^{2}, \dots) \to +\infty$ as $\mu _ {1} = X _ {1}$ and $\sigma _ {1}^{2} \downarrow 0$, as in van der Vaart (1998, Example 5.51)) or multi-valued (as for even $n$ in `Example (10.6 double exponential location)`). Formalizing $\widehat{\theta}$ as a random vector further requires a measurable selector $\widehat{\theta} : 𝒳^{n} \to \Theta$, which exists whenever $\Theta \subseteq ℝ^{m}$ is compact and $(x, \theta) \mapsto f(x \mid \theta)$ is a Carathéodory function (measurable in $x$ and continuous in $\theta$) by the Measurable Maximum Theorem (Jennrich (1969, Lemma 2), Aliprantis and Border (2006, Theorem 18.19)); compare Newey and McFadden (1994, Definition (the maximum likelihood estimator)) and `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 69-73; manuscript p. 194.

**Note (references).** (1) Aliprantis, Charalambos D. and Kim C. Border (2006): *Infinite Dimensional Analysis: A Hitchhiker’s Guide*, Third Edition, Springer. · [DOI 10.1007/3-540-29587-9](https://doi.org/10.1007/3-540-29587-9) · [ISBN 978-3-540-32696-0](https://openlibrary.org/books/OL9056336M) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 10.5

**Depends on:** Definition 10.3

**Statement.**
**Definition 10.5** The **log-likelihood function** is

$$
    \ell _ {n}(\theta) \equiv \log L _ {n}(\theta)=\sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right) .
$$

**Note (addendum).** Mathematical completion: To ensure $\ell _ {n} : \Theta \to [-\infty, \infty)$ is everywhere defined even when $f(X _ {i} \mid \theta) = 0$ for some $i$ (as in `Example (10.6 uniform upper endpoint)` when $\theta \lt \max _ {i \le n} X _ {i}$; see van der Vaart (1998, Example 5.3)), adopt the extended-real convention $\log 0 := -\infty$ with $a + (-\infty) = -\infty$ for $a \lt +\infty$ (and in discrete models $0^{0} := 1$, equivalently $0 \log 0 := 0$, when $X _ {i}$ and a boundary parameter coincide). Since $0 \le f(X _ {i} \mid \theta) \lt \infty$ for all $i = 1, \dots, n$, $\log L _ {n}(\theta) = \sum _ {i=1}^{n} \log f(X _ {i} \mid \theta)$ holds identically in $[-\infty, \infty)$ without $\infty - \infty$ indeterminacies.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 97-101; manuscript p. 194.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 10.1

**Depends on:** Definition 10.4, Definition 10.5

**Regime.** Deterministic likelihood maximization with a monotone logarithm, no moment condition.

**Delivers.** The likelihood and log-likelihood have the same maximizer.

**Statement.**
**Theorem 10.1** $\widehat{\theta}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\theta)$.

**Proof.**
The maximizer of the likelihood and log-likelihood function are the same, since the logarithm is a monotonically increasing function.

**Note (addendum).** Mathematical completion: Extending $\log : [0, \infty) \to [-\infty, \infty)$ via $\log 0 := -\infty$ gives a strictly increasing order isomorphism (`Theorem A.8` on $(0, \infty)$ extended by $-\infty \lt \log v$ for all $v \gt 0$), meaning $u \le v \iff \log u \le \log v$ for all $u, v \in [0, \infty)$. Because $0 \le f(X _ {i} \mid \theta) \lt \infty$ ensures $L _ {n}(\theta) \in [0, \infty)$ and $\ell _ {n}(\theta) = \log L _ {n}(\theta)$ in $[-\infty, \infty)$ for every $\theta \in \Theta$, the maximizer sets $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)$ and $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta)$ coincide identically as subsets of $\Theta$ for every sample realization (including when both are empty or multi-valued).

**Note.** The sentence immediately before the theorem gives the monotonicity argument. Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 124-124; proof lines 122-122; manuscript p. 195.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L183-L190). Also: [`theorem_10_1_argmax`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L192-L199)

---

### Definition (10.4 expected log density)

**Depends on:** Definition 10.1

**Statement.**
Define the **expected log density** function

$$
    \ell(\theta)=𝔼[\log f(X \mid \theta)]
$$

which is a function of the parameter $\theta$.

**Note (addendum).** Mathematical completion: With $\log 0 := -\infty$, the Lebesgue expectation $\ell(\theta) = 𝔼[\log f(X \mid \theta)] = 𝔼[(\log f(X \mid \theta)) _ {+}] - 𝔼[(\log f(X \mid \theta)) _ {-}] \in [-\infty, \infty)$ is well-defined whenever $𝔼[(\log f(X \mid \theta)) _ {+}] \lt \infty$ (avoiding $\infty - \infty$), and finite when $𝔼\vert\log f(X \mid \theta)\vert \lt \infty$. Under correct specification ($X \sim P _ {\theta _ {0}}$) with $𝔼 _ {\theta _ {0}}[(\log f(X \mid \theta _ {0})) _ {+}] \lt \infty$, the elementary bound $\log u \le u - 1$ ($u \gt 0$) yields $(\log f(X \mid \theta)) _ {+} \le (\log f(X \mid \theta _ {0})) _ {+} + (f(X \mid \theta)/f(X \mid \theta _ {0}) - 1) _ {+} \in L^{1}(P _ {\theta _ {0}})$, so $\ell(\theta) \in [-\infty, \infty)$ is well-defined for every $\theta \in \Theta$ (and equals $-\infty$ whenever $P _ {\theta _ {0}}(\lbrace x : f(x \mid \theta) = 0\rbrace) \gt 0$).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 158-164; manuscript p. 196.

---

### Theorem 10.2

**Depends on:** Definition 10.2, Definition (10.4 expected log density), Theorem 2.9

**Regime.** Correctly specified parametric model with a unique true parameter, no separate moment condition stated.

**Delivers.** The true parameter maximizes the expected log density.

**Statement.**
**Theorem 10.2** When the model is correctly specified the true parameter $\theta _ {0}$ maximizes the expected log density $\ell(\theta)$.

$$
    \theta _ {0}=\underset{\boldsymbol{\theta} \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\theta) .
$$

**Proof.**
Take any $\theta \neq \theta _ {0}$. Since the difference of logs is the log of the ratio

$$
    \ell(\theta)-\ell\left(\theta _ {0}\right)=𝔼\left[\log (f(X \mid \theta))-\log(f(X \mid \theta _ {0})\right]=𝔼\left[\log \left(\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right)\right]\lt\log \left(𝔼\left[\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right) .
$$

The inequality is Jensen's inequality (Theorem 2.9) since the logarithm is a concave function. The inequality is strict since $f(X \mid \theta) \neq f\left(X \mid \theta _ {0}\right)$ with positive probability. Let $f(x)=f\left(x \mid \theta _ {0}\right)$ be the true density. The right-hand-side equals

$$
    \begin{aligned}
    \log \left(\int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f(x) d x\right) & =\log \left(\int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f\left(x \mid \theta _ {0}\right) d x\right) \cr
    & =\log \left(\int f(x \mid \theta) d x\right) \cr
    & =\log (1) \cr
    & =0 .
    \end{aligned}
$$

The third equality is the fact that any valid density integrates to one. We have shown that for any $\theta \neq \theta _ {0}$

$$
    \ell(\theta)=𝔼\left[\log(f(X \mid \theta)\right]\lt\log\big(f(X \mid \theta _ {0}) .
$$

This proves that $\theta _ {0}$ maximizes $\ell(\theta)$ as claimed.

**Note (printed slip).** In the final displayed inequality of the proof, the right-hand side prints log(f(X ∣ θ₀) without the expectation operator (and both sides omit a closing parenthesis); read E[log(f(X ∣ θ))] < E[log(f(X ∣ θ₀))] = ℓ(θ₀).

**Note (addendum).** Mathematical completion (valid proof of $\lbrace\theta _ {0}\rbrace = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell(\theta){}$): Assume a common $\sigma$-finite dominating measure $\mu$ on $(𝒳, ℬ)$, correct specification with point identification (`Definition 10.2`: $f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e. implies $\theta = \theta _ {0}$), and finite true log-likelihood $𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta _ {0})\vert \lt \infty$ (without finite $\ell(\theta _ {0})$, for the heavy-tailed location family $f(x \mid \theta) = [2(\vert x - \theta\vert + e)(\log(\vert x - \theta\vert + e))^{2}]^{-1}$ on $ℝ$, $\ell(\theta) = -\infty$ for *every* $\theta \in ℝ$, so uniqueness of the maximizer of $\ell$ fails even though $𝔼 _ {\theta _ {0}}[\log(f(X \mid \theta)/f(X \mid \theta _ {0}))] \lt 0$ for $\theta \ne \theta _ {0}$!). Moreover, two intermediate steps in the printed proof fail literally when the support varies with $\theta$: for $X \sim \mathrm{Uniform}(0, \theta _ {0})$ with $\theta _ {0} = 1$ and $\theta = 2$, on $S _ {0} = \lbrace x : f(x \mid \theta _ {0}) \gt 0\rbrace = (0, 1)$ the ratio $W = f(X \mid 2)/f(X \mid 1) \equiv 1/2$ is constant $P _ {\theta _ {0}}$-a.s., so Jensen's inequality is an *equality* ($𝔼 _ {\theta _ {0}}[\log W] = \log(1/2) = \log 𝔼 _ {\theta _ {0}}[W]$, not $\lt$) and $𝔼 _ {\theta _ {0}}[W] = \int _ {S _ {0}} f(x \mid \theta)\thinspace d\mu(x) = P _ {\theta}(S _ {0}) = 1/2 \lt 1$ (so $\log 𝔼 _ {\theta _ {0}}[W] = -\log 2 \ne 0$). A complete proof valid simultaneously for discrete, continuous, and moving-support models (van der Vaart (1998, Lemma 5.35); Newey and McFadden (1994, Lemma 2.2) only when $𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta)\vert \lt \infty$ for every $\theta$) fixes any $\theta \ne \theta _ {0}$: if $P _ {\theta _ {0}}(\lbrace x : f(x \mid \theta) = 0\rbrace) \gt 0$, then $(\log(f(X \mid \theta)/f(X \mid \theta _ {0}))) _ {+} \le f(X \mid \theta)/f(X \mid \theta _ {0}) \in L^{1}(P _ {\theta _ {0}})$ gives $\ell(\theta) - \ell(\theta _ {0}) = -\infty \lt 0$; otherwise $f(X \mid \theta) \gt 0$ $P _ {\theta _ {0}}$-a.s., and applying $\log u \le u - 1$ ($u \gt 0$, with equality iff $u = 1$) on $S _ {0}$ yields $\ell(\theta) - \ell(\theta _ {0}) = \int _ {S _ {0}} \log\negthinspace\left(\frac{f(x \mid \theta)}{f(x \mid \theta _ {0})}\right) f(x \mid \theta _ {0})\thinspace d\mu(x) \le \int _ {S _ {0}} (f(x \mid \theta) - f(x \mid \theta _ {0}))\thinspace d\mu(x) = P _ {\theta}(S _ {0}) - 1 \le 0$ (or via $2\log u \le 2(u - 1)$ applied to $u = \sqrt{f(x \mid \theta)/f(x \mid \theta _ {0})}$, $\ell(\theta) - \ell(\theta _ {0}) \le -\int _ {𝒳}(\sqrt{f(x \mid \theta)} - \sqrt{f(x \mid \theta _ {0})})^{2}\thinspace d\mu(x){}$). Equality $\ell(\theta) = \ell(\theta _ {0})$ holds iff both $P _ {\theta}(S _ {0}) = 1$ (forcing $f(x \mid \theta) = 0$ $\mu$-a.e. on $S _ {0}^{c}$) and $f(x \mid \theta)/f(x \mid \theta _ {0}) = 1$ $\mu$-a.e. on $S _ {0}$, i.e., $f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e. (Bass (2024, Theorem 13.4)), which is ruled out for $\theta \ne \theta _ {0}$ by point identification.

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 166-170; proof lines 1116-1139; manuscript p. 196.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L221-L280). Also: [`theorem_10_2_gibbs_diff`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L201-L219)

---

### Definition (10.4 average log likelihood)

**Depends on:** Definition 10.5, Definition (10.4 expected log density), Definition 10.4

**Statement.**
The sample analog of $\ell(\theta)$ is the average log-likelihood

$$
    \bar{\ell} _ {n}(\theta)=\frac{1}{n} \ell _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right)
$$

which has maximizer $\widehat{\theta}$, because normalizing by $n^{-1}$ does not alter the maximizer.

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 175-181; manuscript p. 196.

---

### Result (10.4 likelihood analog principle)

**Depends on:** Theorem 10.2, Theorem 10.1, Definition (10.4 average log likelihood)

**Regime.** Correctly specified i.i.d. model, inherited: Theorem 10.2.

**Delivers.** The MLE is the sample analog of the population maximizer.

**Statement.**
In this sense the MLE $\widehat{\theta}$ is an analog estimator of $\theta _ {0}$ as $\theta _ {0}$ maximizes $\ell(\theta)$ and $\widehat{\theta}$ maximizes the sample analog $\bar{\ell} _ {n}(\theta)$.

**Proof.**
This shows that that the true parameter $\theta _ {0}$ maximizes the expectation of the log density.
The sample analog of $\ell(\theta)$ is the average log-likelihood

$$
    \bar{\ell} _ {n}(\theta)=\frac{1}{n} \ell _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right)
$$

which has maximizer $\widehat{\theta}$, because normalizing by $n^{-1}$ does not alter the maximizer.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ (so $u \mapsto n^{-1}u$ is strictly increasing on $[-\infty, \infty)$ and $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \bar{\ell} _ {n}(\theta) = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta){}$), non-emptiness of the sample argmax set, and the hypotheses of `Theorem 10.2` ($𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta _ {0})\vert \lt \infty$ and point identification $P _ {\theta} = P _ {\theta _ {0}} \implies \theta = \theta _ {0}$) so $\theta _ {0}$ uniquely maximizes $\ell(\theta)$; equivalently, setting $\rho(X, \theta) = -\log f(X \mid \theta)$ casts the MLE as an M-estimator in Newey and McFadden (1994, Definition (the extremum estimator)) and `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`.

**Note.** The argument after Theorem 10.2 includes the definition of the average log-likelihood and explains why dividing by n preserves its maximizer. Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 182-182; proof lines 174-181; manuscript p. 196.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L282-L313)

---

### Theorem 10.3

**Depends on:** Definition 10.4

**Regime.** Deterministic likelihood maximization under a transformation of a finite-dimensional parameter, no moment condition.

**Delivers.** The MLE of a transformed parameter is the transformation of the MLE.

**Statement.**
**Theorem 10.3** If $\widehat{\theta}$ is the MLE of $\theta \in ℝ^{m}$ then for any transformation $\beta=h(\theta) \in ℝ^{\ell}$ the MLE of $\beta$ is $\widehat{\beta}=$ $h(\widehat{\theta})$.

**Proof.**
We can write the likelihood for the transformed parameter as

$$
    L _ {n}^{\ast}(\beta)=\max _ {h(\theta)=\beta} L _ {n}(\theta) .
$$

The MLE for $\beta$ maximizes $L _ {n}^{\ast}(\beta)$. Evaluating $L _ {n}^{\ast}(\beta)$ at $h(\widehat{\theta})$ we find

$$
    L _ {n}^{\ast}(h(\widehat{\theta}))=\max _ {h(\theta)=h(\widehat{\theta})} L _ {n}(\theta)=L _ {n}(\widehat{\theta}) .
$$

The final equality holds because $\theta=\widehat{\theta}$ satisfies $h(\theta)=h(\widehat{\theta})$ and maximizes $L _ {n}(\widehat{\theta})$ so is the solution. This shows that $L _ {n}^{\ast}(h(\widehat{\theta}))$ achieves the maximized likelihood. This means that $h(\widehat{\theta})=\widehat{\beta}$ is the MLE for $\beta$.

**Note (printed slip).** The proof says θ̂ maximizes Lₙ(θ̂), where the objective as a function of its argument is Lₙ(θ).

**Note (addendum).** Mathematical completion: Let $h : \Theta \to ℬ := h(\Theta) \subseteq ℝ^{\ell}$ be any map onto its image $ℬ$ (so every fiber $h^{-1}(\lbrace\beta\rbrace) = \lbrace\theta \in \Theta : h(\theta) = \beta\rbrace$ is non-empty for $\beta \in ℬ$). When $h$ is bijective, $L _ {n}^{\ast}(\beta) = L _ {n}(h^{-1}(\beta))$ is the genuine reparameterized likelihood; when $h$ is non-injective, $P _ {\theta}$ is not determined by $\beta = h(\theta)$ alone, and Zehna's induced (profile) likelihood (Zehna (1966, Theorem 1)) replaces $\max$ by the supremum $L _ {n}^{\ast}(\beta) := \sup _ {\theta \in \Theta : h(\theta) = \beta} L _ {n}(\theta) \in [0, \infty]$ because a non-compact fiber need not attain its maximum. Assuming $\widehat{\theta} \in \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)$ exists, $\widehat{\theta} \in h^{-1}(\lbrace h(\widehat{\theta})\rbrace)$ gives $L _ {n}^{\ast}(h(\widehat{\theta})) \ge L _ {n}(\widehat{\theta})$, while $L _ {n}(\theta) \le L _ {n}(\widehat{\theta})$ for all $\theta \in \Theta$ gives both $L _ {n}^{\ast}(h(\widehat{\theta})) \le L _ {n}(\widehat{\theta})$ (hence $L _ {n}^{\ast}(h(\widehat{\theta})) = L _ {n}(\widehat{\theta}){}$) and—supplying the global comparison across $\beta \in ℬ$ omitted in the printed proof—for every $\beta \in ℬ$, $L _ {n}^{\ast}(\beta) = \sup _ {\theta \in h^{-1}(\lbrace\beta\rbrace)} L _ {n}(\theta) \le L _ {n}(\widehat{\theta}) = L _ {n}^{\ast}(h(\widehat{\theta}))$, proving $h(\widehat{\theta}) \in \mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℬ} L _ {n}^{\ast}(\beta)$ (in fact $h(\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)) \subseteq \mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℬ} L _ {n}^{\ast}(\beta)$, with set equality whenever $L _ {n}$ attains its supremum on every fiber, e.g., when $\Theta$ is compact, $L _ {n}$ is upper semicontinuous, and $h$ is continuous, or whenever $h$ is injective; on non-compact fibers another $\beta _ {1} \ne h(\widehat{\theta})$ can tie $L _ {n}^{\ast}(\beta _ {1}) = L _ {n}(\widehat{\theta})$ via an unattained supremum at infinity).

**Note.** Section 10.5 Invariance Property. Source passage: Ch_10/Ch_10.md, lines 230-230; proof lines 1141-1153; manuscript p. 197.

**Note (references).** (1) Zehna, Peter W. (1966): “Invariance of maximum likelihood estimators,” *The Annals of Mathematical Statistics*, 37, 744. · [DOI 10.1214/aoms/1177699475](https://doi.org/10.1214/aoms/1177699475)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L315-L339). Also: [`theorem_10_3_image_argmax`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L384-L418)

---

### Procedure (10.6 maximum likelihood estimation)

**Depends on:** Definition 10.5, Theorem 10.1

**Statement.**
To find the MLE we take the following steps:

1. Construct $f(x \mid \theta)$ as a function of $x$ and $\theta$.
2. Take the logarithm $\log f(x \mid \theta)$.
3. Evaluate at $x=X _ {i}$ and sum over $i: \ell _ {n}(\theta)=\sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right)$.
4. If possible, solve the first order condition (F.O.C.) to find the maximum.
5. Check the second order condition (S.O.C.) to verify that it is a maximum.
6. If solving the F.O.C. is not possible use numerical methods to maximize $\ell _ {n}(\theta)$.

**Note (addendum).** Mathematical completion: Steps 4 and 5 ($\nabla \ell _ {n}(\widehat{\theta}) = 0$ and negative-definite $\nabla^{2}\ell _ {n}(\widehat{\theta}) \lt 0$, i.e., $ℋ _ {n}(\widehat{\theta}) \gt 0$) certify only a strict *local* interior maximum on $\mathop{\mathrm{int}}\nolimits(\Theta)$. To establish that a candidate is the global MLE over $\Theta$, one must also compare all roots of the F.O.C. when $\ell _ {n}$ is multi-modal (as in the Cauchy location model of `Exercise 10.4` and van der Vaart (1998, Example 5.50)), check boundary values on $\partial\Theta$ and asymptotic behavior as $\Vert\theta\Vert \to \infty$, and inspect points where $\ell _ {n}$ is discontinuous or non-differentiable (`Example (10.6 uniform upper endpoint)` and `Example (10.6 double exponential location)`). Conversely, if $\Theta$ is convex and $\ell _ {n}$ is globally strictly concave on $\Theta$ (as in canonical exponential families and probit/logit/Poisson models, cf. `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)` and `hansen_2022_econometrics :: Result (26.11 global concavity of Poisson log-likelihood)`), any interior root of $\nabla\ell _ {n}(\widehat{\theta}) = 0$ is automatically the unique global maximizer on $\Theta$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 246-253; manuscript p. 197.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (10.7 likelihood score)

**Depends on:** Definition 10.5

**Statement.**
Assume that $f(x \mid \theta)$ is differentiable with respect to $\theta$. The **likelihood score** is the derivative of the likelihood function. When $\theta$ is a vector the score is a vector of partial derivatives:

$$
    S _ {n}(\theta)=\frac{\partial}{\partial \theta} \ell _ {n}(\theta)=\sum _ {i=1}^{n} \frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \theta\right) .
$$

**Note (printed slip).** The prose defines the likelihood score as 'the derivative of the likelihood function'; as the display shows, read 'the derivative of the log-likelihood function'.

**Note (addendum).** Mathematical completion: Well-definedness of $S _ {n}(\theta) \in ℝ^{m}$ at $\theta$ requires $\theta \in \mathop{\mathrm{int}}\nolimits(\Theta) \subseteq ℝ^{m}$, strict positivity $f(X _ {i} \mid \theta) \gt 0$ for all $i = 1, \dots, n$, and partial (or Fréchet) differentiability of $\theta \mapsto f(X _ {i} \mid \theta)$ at $\theta$, under which the chain rule gives the $m \times 1$ column vector $S _ {n}(\theta) = \sum _ {i=1}^{n} f(X _ {i} \mid \theta)^{-1}\frac{\partial}{\partial \theta}f(X _ {i} \mid \theta)$; compare `hansen_2022_econometrics :: Definition (5.14 likelihood scores)` and `hansen_2022_econometrics :: Definition (22.6 score functions)`.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 431-435; manuscript p. 202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (10.7 score at an interior maximum)

**Depends on:** Definition 10.4, Definition (10.7 likelihood score)

**Regime.** Differentiable log-likelihood with an interior maximizer, no moment condition.

**Delivers.** The likelihood score vanishes at an interior MLE.

**Statement.**
A property of the score is that it is algebraically zero at the MLE, $S _ {n}(\widehat{\theta})=0$, when $\widehat{\theta}$ is an interior solution.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $S _ {n}(\widehat{\theta}) = 0$): Assume $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta) \subseteq ℝ^{m}$ maximizes $\ell _ {n}$ over $\Theta$, $f(X _ {i} \mid \widehat{\theta}) \gt 0$ for every $i = 1, \dots, n$, and each $\theta \mapsto f(X _ {i} \mid \theta)$ admits partial derivatives at $\widehat{\theta}$ (note that $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ alone without differentiability of $\ell _ {n}$ at $\widehat{\theta}$ is insufficient, as shown by `Example (10.6 uniform upper endpoint)` on $(0, \infty)$ and `Example (10.6 double exponential location)` on $ℝ$). Fix any coordinate $j \in \lbrace1, \dots, m\rbrace$ with standard basis vector $e _ {j} \in ℝ^{m}$. Because $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $t \mapsto f(X _ {i} \mid \widehat{\theta} + t e _ {j})$ is differentiable—hence continuous—at $t = 0$ with $f(X _ {i} \mid \widehat{\theta}) \gt 0$ for each $i = 1, \dots, n$, there exists $r _ {j} \gt 0$ such that $\widehat{\theta} + t e _ {j} \in \Theta$ and $f(X _ {i} \mid \widehat{\theta} + t e _ {j}) \gt 0$ for all $\vert t\vert \lt r _ {j}$ and $i = 1, \dots, n$. For every $t \in (0, r _ {j})$, global maximization gives $\ell _ {n}(\widehat{\theta} + t e _ {j}) - \ell _ {n}(\widehat{\theta}) \le 0$ and $\ell _ {n}(\widehat{\theta} - t e _ {j}) - \ell _ {n}(\widehat{\theta}) \le 0$. Dividing the first inequality by $t \gt 0$ and letting $t \downarrow 0$ yields $[S _ {n}(\widehat{\theta})] _ {j} = \lim _ {t \downarrow 0} t^{-1}(\ell _ {n}(\widehat{\theta} + t e _ {j}) - \ell _ {n}(\widehat{\theta})) \le 0$, whereas dividing the second by $-t \lt 0$ and letting $t \downarrow 0$ yields $[S _ {n}(\widehat{\theta})] _ {j} = \lim _ {t \downarrow 0} (-t)^{-1}(\ell _ {n}(\widehat{\theta} - t e _ {j}) - \ell _ {n}(\widehat{\theta})) \ge 0$. Thus $[S _ {n}(\widehat{\theta})] _ {j} = 0$ for each $j = 1, \dots, m$, so $S _ {n}(\widehat{\theta}) = 0$ (`Definition A.13` coordinatewise).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 438-438; manuscript p. 202.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L341-L352). Also: [`result_10_7_score_at_interior_maximum_gradient`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L354-L363)

---

### Definition (10.7 likelihood Hessian)

**Depends on:** Definition 10.5

**Statement.**
The **likelihood Hessian** is the negative second derivative of the likelihood function (when it exists). When $\theta$ is a vector the Hessian is a matrix of second partial derivatives

$$
    ℋ _ {n}(\theta)=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\theta)=-\sum _ {i=1}^{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \theta\right) .
$$

**Note (printed slip).** The prose defines the likelihood Hessian as 'the negative second derivative of the likelihood function'; as the display shows, read 'the negative second derivative of the log-likelihood function'.

**Note (addendum).** Mathematical completion: Requires $\theta \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $f(X _ {i} \mid \theta) \gt 0$ for all $i = 1, \dots, n$, and twice differentiability of $\theta \mapsto f(X _ {i} \mid \theta)$ at $\theta$, producing the $m \times m$ matrix $[ℋ _ {n}(\theta)] _ {jk} = -\frac{\partial^{2}}{\partial \theta _ {j}\partial \theta _ {k}}\ell _ {n}(\theta)$. When $\theta \mapsto f(X _ {i} \mid \theta)$ is $C^{2}$ in a neighborhood of $\theta$, Schwarz's theorem ensures $ℋ _ {n}(\theta)$ is symmetric, and at any interior maximizer $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ the second-order necessary condition implies $ℋ _ {n}(\widehat{\theta}) \ge 0$ (positive semidefinite: for every $v \in ℝ^{m}$, $0 \ge \left.\frac{d^{2}}{dt^{2}}\ell _ {n}(\widehat{\theta} + tv)\right\vert _ {t=0} = -v'ℋ _ {n}(\widehat{\theta})v$).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 445-449; manuscript p. 203.

---

### Definition (10.7 efficient score)

**Depends on:** Definition 10.2, Definition (10.7 likelihood score)

**Statement.**
The **efficient score** is the derivative of the log-likelihood for a single observation, evaluated at the random vector $X$ and the true parameter vector

$$
    S=\frac{\partial}{\partial \theta} \log f\left(X \mid \theta _ {0}\right) .
$$

**Note (addendum).** Mathematical completion: Requires $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $P _ {\theta _ {0}}$-almost sure differentiability of $\theta \mapsto f(X \mid \theta)$ at $\theta _ {0}$ (strict positivity $f(X \mid \theta _ {0}) \gt 0$ holds $P _ {\theta _ {0}}$-almost surely automatically since $\int _ {\lbrace x : f(x \mid \theta _ {0}) = 0\rbrace} f(x \mid \theta _ {0})\thinspace d\mu(x) = 0$). If $(x, \theta) \mapsto f(x \mid \theta)$ is $ℬ$-measurable in $x$ and differentiable in $\theta$ near $\theta _ {0}$, $S$ is $ℬ$-measurable as a pointwise limit of measurable rational difference quotients (Bass (2024, Proposition 5.8)). Under mis-specification in Sections 10.18–10.19, the same formula $S = \frac{\partial}{\partial \theta}\log f(X \mid \theta _ {0})$ is evaluated at the pseudo-true parameter $\theta _ {0}$, requiring $P _ {0}(\lbrace x : f(x \mid \theta _ {0}) \gt 0\rbrace) = 1$.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 453-457; manuscript p. 203.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Theorem 10.4

**Depends on:** Definition 10.2, Definition (10.7 efficient score), Theorem 10.2, Theorem A.22

**Regime.** Correctly specified differentiable model with parameter-independent support and an interior true parameter.

**Delivers.** The efficient score has expectation zero.

**Statement.**
**Theorem 10.4** Assume that the model is correctly specified, the support of $X$ does not depend on $\theta$, and $\theta _ {0}$ lies in the interior of $\Theta$. Then the efficient score $S$ satisfies $𝔼[S]=0$.

**Proof.**
By the Leibniz Rule (Theorem A.22) for interchange of integration and differentiation

$$
    \begin{aligned}
    𝔼[S] & =𝔼\left[\frac{\partial}{\partial \theta} \log f\left(X \mid \theta _ {0}\right)\right] \cr
    & =\frac{\partial}{\partial \theta} 𝔼\left[\log f\left(X \mid \theta _ {0}\right)\right] \cr
    & =\frac{\partial}{\partial \theta} \ell\left(\theta _ {0}\right) \cr
    & =0 .
    \end{aligned}
$$

The final equality holds because $\theta _ {0}$ maximizes $\ell(\theta)$ at an interior point. $\ell(\theta)$ is differentiable because $f(x \mid \theta)$ is differentiable.

**Note (addendum).** Mathematical completion: Pointwise differentiability of $f(x \mid \theta)$ and parameter-independent support do not by themselves justify interchanging $\frac{\partial}{\partial \theta}$ and $𝔼[\cdot]$ (nor does Appendix A's finite-interval 1D Riemann `Theorem A.22` cover unbounded domains, discrete/mixed measures, or $\theta \in ℝ^{m}$); dominated integrability (`Theorem A.26`; Bass (2024, Theorem 7.9); Newey and McFadden (1994, Lemma 3.6)) or quadratic-mean differentiability (van der Vaart (1998, Theorem 7.2)) is required. Let $\mu$ be a $\sigma$-finite dominating measure and $U = B(\theta _ {0}, r) \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ an open ball on which $𝒮 = \lbrace x \in 𝒳 : f(x \mid \theta) \gt 0\rbrace$ does not depend on $\theta$. (1) *Direct normalization proof*: Assume $\theta \mapsto f(x \mid \theta)$ is differentiable on $U$ for $\mu$-a.e. $x \in 𝒮$ with $\sup _ {\theta \in U} \Vert\nabla _ {\theta} f(x \mid \theta)\Vert \le g _ {1}(x) \in L^{1}(\mu)$. Then $𝔼 _ {\theta _ {0}}\Vert S\Vert = \int _ {𝒮} \Vert\nabla _ {\theta} f(x \mid \theta _ {0})\Vert\thinspace d\mu(x) \le \int _ {𝒳} g _ {1}\thinspace d\mu \lt \infty$, and for each coordinate $j$ and $0 \lt \vert h\vert \lt r$, `Theorem A.14` gives $\vert h^{-1}(f(x \mid \theta _ {0} + h e _ {j}) - f(x \mid \theta _ {0}))\vert \le g _ {1}(x) \in L^{1}(\mu)$, so `Theorem A.26` yields $𝔼 _ {\theta _ {0}}[S] = \int _ {𝒳} \nabla _ {\theta} f(x \mid \theta _ {0})\thinspace d\mu(x) = \left.\nabla _ {\theta}\int _ {𝒳} f(x \mid \theta)\thinspace d\mu(x)\right\vert _ {\theta=\theta _ {0}} = \nabla _ {\theta}(1) = 0$ without needing finite $\ell(\theta)$. (2) *Population-optimality proof (printed route, also valid under mis-specification at an interior pseudo-true maximizer* $\theta _ {0}$): Assume $𝔼\vert\log f(X \mid \theta _ {0})\vert \lt \infty$ and $\sup _ {\theta \in U} \Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert \le G _ {1}(X) \in L^{1}(P _ {0})$; then `Theorem A.14` and `Theorem A.26` imply $\ell$ is differentiable on $U$ with $\nabla _ {\theta}\ell(\theta _ {0}) = 𝔼[S] = 0$ because $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ maximizes $\ell$ (`Theorem 10.2`). (3) *DQM proof without* $L^{1}(\mu)$ *envelopes*: Under differentiability in quadratic mean $\int(\sqrt{f(x \mid \theta _ {0}+h)} - \sqrt{f(x \mid \theta _ {0})} - \frac{1}{2}h'S(x)\sqrt{f(x \mid \theta _ {0})})^{2}\thinspace d\mu(x) = o(\Vert h\Vert^{2})$, expanding $0 = \int(f(x \mid \theta _ {0}+h) - f(x \mid \theta _ {0}))\thinspace d\mu(x)$ directly yields $𝔼 _ {\theta _ {0}}[S] = 0$ and $𝔼 _ {\theta _ {0}}\Vert S\Vert^{2} \lt \infty$ (van der Vaart (1998, Theorem 7.2)). Omitting parameter-independent support makes the theorem false: for $X \sim \mathrm{Uniform}(0, \theta)$ ($\theta _ {0} \gt 0$), $S = -1/\theta _ {0}$ on $(0, \theta _ {0})$ has $𝔼 _ {\theta _ {0}}[S] = -1/\theta _ {0} \ne 0$ due to the boundary term $f(\theta _ {0} \mid \theta _ {0}) = 1/\theta _ {0}$ in `Theorem A.22` (van der Vaart (1998, Counterexample 7.9)).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 461-461; proof lines 463-474; manuscript p. 203.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L420-L490). Also: [`theorem_10_4`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L365-L382)

---

### Definition (10.7 regularity and non-regular models)

**Depends on:** Definition 10.1

**Statement.**
The assumptions that the support of $X$ does not depend on $\theta$ and that $\theta _ {0}$ lies in the interior of $\Theta$ are examples of **regularity conditions** ${ }^{1}$. The assumption that the support does not depend on the parameter is needed for interchange of integration and differentiation. The assumption that $\theta _ {0}$ lies in the interior of $\Theta$ is needed to ensure that the expected log-likelihood $\ell(\theta)$ satisfies a first-order-condition. In contrast, if the maximum occurs on the boundary then the first-order-condition may not hold.

Most econometric models satisfy the conditions of Theorem 10.4 but some do not. The latter models are called **non-regular**.

**Note (addendum).** Mathematical completion: In modern Hájek–Le Cam asymptotic theory (Bickel, Klaassen, Ritov, and Wellner (1993, Definition 2.1.1), van der Vaart (1998, Lemma 7.6)), a dominated parametric model $\lbrace P _ {\theta} : \theta \in \Theta\rbrace$ is *regular* at $\theta _ {0}$ when (i) $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, (ii) the root-density map $\theta \mapsto \sqrt{p _ {\theta}} \in L^{2}(\mu)$ is Fréchet differentiable at $\theta _ {0}$ (differentiability in quadratic mean, DQM) with score $S \in L^{2}(P _ {\theta _ {0}})$, and (iii) the Fisher information matrix $ℐ _ {\theta} = 𝔼 _ {\theta _ {0}}[SS']$ is nonsingular ($ℐ _ {\theta} \gt 0$). Sufficient $C^{1}$ conditions for DQM are that $\theta \mapsto \sqrt{p _ {\theta}(x)}$ is continuously differentiable near $\theta _ {0}$ for $\mu$-a.e. $x$ and $\theta \mapsto ℐ _ {\theta}(\theta) = \int (\nabla _ {\theta}p _ {\theta}/p _ {\theta})(\nabla _ {\theta}p _ {\theta}/p _ {\theta})'p _ {\theta}\thinspace d\mu$ is continuous at $\theta _ {0}$ (van der Vaart (1998, Lemma 7.6)). Crucially, DQM explains why models with isolated kinks in $x$—such as the Laplace location family (`Example (10.8 double exponential information)`, van der Vaart (1998, Example 7.8))—are still regular with $\sqrt{n}$-normal MLEs, whereas moving-support models like $\mathrm{Uniform}[0, \theta]$ fail the necessary condition $P _ {\theta _ {0}+h}(p _ {\theta _ {0}}(X) = 0) = o(\Vert h\Vert^{2})$ since $P _ {\theta _ {0}+h}(X \in (\theta _ {0}, \theta _ {0}+h]) = h/(\theta _ {0}+h) = O(h)$ (van der Vaart (1998, Counterexample 7.9)).

**Note.** Footnote 1 describes regularity conditions as sufficient assumptions for typical sampling behavior. Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 476-478; manuscript p. 204.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 10.6

**Depends on:** Definition (10.7 efficient score)

**Statement.**
**Definition 10.6** The **Fisher information** is the variance of the efficient score:

$$
    ℐ _ {\theta}=𝔼\left[S S^{\prime}\right] .
$$

**Note (addendum).** Mathematical completion: Finiteness of $ℐ _ {\theta} = 𝔼[SS'] \in ℝ^{m \times m}$ requires $𝔼\Vert S\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(ℐ _ {\theta}) \lt \infty$ (by `Theorem 4.11`, $\vert 𝔼[S _ {j}S _ {k}]\vert \le (𝔼[S _ {j}^{2}]𝔼[S _ {k}^{2}])^{1/2} \le 𝔼\Vert S\Vert^{2}$), under which $ℐ _ {\theta}$ is symmetric positive semidefinite ($𝒂'ℐ _ {\theta}𝒂 = 𝔼[(𝒂'S)^{2}] \ge 0$ for all $𝒂 \in ℝ^{m}$, and strictly positive definite iff $ℙ(𝒂'S = 0) \lt 1$ for every $𝒂 \ne 0$). Note that the outer-product definition $𝔼[S S']$ equals $\mathop{\mathrm{var}}\nolimits[S] = 𝔼[SS'] - 𝔼[S]𝔼[S]'$ if and only if $𝔼[S] = 0$: equality holds under the regularity conditions of `Theorem 10.4` (and at an interior pseudo-true maximizer under dominated differentiation, matching `hansen_2022_econometrics :: Definition (22.6 score covariance matrix)`), whereas in non-regular models with $𝔼[S] \ne 0$ (such as $U[0, \theta]$, where $𝔼[S] = -1/\theta _ {0}$, $𝔼[S^{2}] = 1/\theta _ {0}^{2}$, and $\mathop{\mathrm{var}}\nolimits[S] = 0$) the two matrices differ.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 481-485; manuscript p. 204.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 10.7

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Definition 10.7** The **expected Hessian** is

$$
    ℋ _ {\theta}=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell\left(\theta _ {0}\right) .
$$

**Note (addendum).** Mathematical completion: Well-definedness of $ℋ _ {\theta} = -\frac{\partial^{2}}{\partial \theta \partial \theta'}\ell(\theta _ {0}) \in ℝ^{m \times m}$ requires $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$ to be finite on an open neighborhood of $\theta _ {0}$ and twice differentiable at $\theta _ {0}$ (matching $𝑸 = \frac{\partial^{2}}{\partial\theta\partial\theta'}S(\theta _ {0})$ for $S(\theta) = -\ell(\theta)$ in `hansen_2022_econometrics :: Definition (22.6 expected Hessian matrix)`). Note that $\ell(\theta)$ can be $C^{2}$ even when $x \mapsto \log f(x \mid \theta)$ is not twice differentiable everywhere (`Example (10.8 double exponential information)`). Whenever $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ maximizes $\ell$ and $\ell$ is $C^{2}$ near $\theta _ {0}$, $ℋ _ {\theta}$ is symmetric positive semidefinite ($ℋ _ {\theta} \ge 0$).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 487-491; manuscript p. 204.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (10.7 expected single-observation Hessian)

**Depends on:** Definition (10.7 likelihood Hessian), Definition 10.7

**Regime.** Twice differentiable model density and parameter-independent support, no separate moment condition stated.

**Delivers.** The negative Hessian of the expected log density equals the expectation of the negative single-observation log-density Hessian.

**Statement.**
When $f(x \mid \theta)$ is twice differentiable in $\theta$ and the support of $X$ does not depend on $\theta$ the expected Hessian equals the expectation of the likelihood Hessian for a single observation:

$$
    ℋ _ {\theta}=-𝔼\left[\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X \mid \theta _ {0}\right)\right] .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $ℋ _ {\theta} = -𝔼[\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0})]$): Assume $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, an open convex ball $U = B(\theta _ {0}, r) \subseteq \Theta$ such that $P _ {0}(\lbrace x : \forall \theta \in U,\thinspace f(x \mid \theta) \gt 0\rbrace) = 1$, $𝔼\vert\log f(X \mid \theta _ {0})\vert \lt \infty$, twice differentiability of $\theta \mapsto \log f(X \mid \theta)$ on $U$ $P _ {0}$-almost surely, and $P _ {0}$-integrable envelopes $G _ {1}, G _ {2} \in L^{1}(P _ {0})$ satisfying $\sup _ {\theta \in U} \Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert \le G _ {1}(X)$ and $\sup _ {\theta \in U} \Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert \le G _ {2}(X)$ $P _ {0}$-a.s. (Newey and McFadden (1994, Lemma 3.6)). First, for all $\theta \in U$, `Theorem A.14` gives $\vert\log f(X \mid \theta)\vert \le \vert\log f(X \mid \theta _ {0})\vert + r G _ {1}(X) \in L^{1}(P _ {0})$, and for each coordinate $k \in \lbrace1, \dots, m\rbrace$ and small $h \ne 0$, $\vert h^{-1}(\log f(X \mid \theta + h e _ {k}) - \log f(X \mid \theta))\vert \le G _ {1}(X) \in L^{1}(P _ {0})$, so `Theorem A.26` (Bass (2024, Theorem 7.9)) yields $\partial _ {\theta _ {k}}\ell(\theta) = 𝔼[\partial _ {\theta _ {k}}\log f(X \mid \theta)]$ on $U$. Second, for each $j \in \lbrace1, \dots, m\rbrace$ and small $h \ne 0$, `Theorem A.14` gives $\vert h^{-1}(\partial _ {\theta _ {k}}\log f(X \mid \theta _ {0} + h e _ {j}) - \partial _ {\theta _ {k}}\log f(X \mid \theta _ {0}))\vert \le G _ {2}(X) \in L^{1}(P _ {0})$, so a second application of `Theorem A.26` yields $\frac{\partial^{2}}{\partial \theta _ {j}\partial \theta _ {k}}\ell(\theta _ {0}) = 𝔼[\frac{\partial^{2}}{\partial \theta _ {j}\partial \theta _ {k}}\log f(X \mid \theta _ {0})]$, and negating gives the stated matrix identity (under either correct specification or mis-specification). Note that $P _ {0}$-almost sure twice differentiability at $\theta _ {0}$ *without* differentiability across $U$ is false: in `Example (10.8 double exponential information)`, $\frac{d^{2}}{d\theta^{2}}\log f(X \mid \theta _ {0}) = 0$ $P _ {\theta _ {0}}$-a.s., giving $-𝔼[\frac{d^{2}}{d\theta^{2}}\log f(X \mid \theta _ {0})] = 0 \ne 1 = ℋ _ {\theta}$.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 493-497; manuscript p. 204.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L403-L482)

---

### Theorem 10.5

**Depends on:** Definition 10.2, Definition (10.7 efficient score), Definition 10.6, Definition 10.7, Theorem A.22

**Regime.** Correctly specified model with parameter-independent support, no separate moment condition stated.

**Delivers.** The efficient score variance equals the expected Hessian.

**Statement.**
**Theorem 10.5** **Information Matrix Equality**. Assume that the model is correctly specified and the support of $X$ does not depend on $\theta$. Then the Fisher information equals the expected Hessian: $ℐ _ {\theta}=ℋ _ {\theta}$.

**Proof.**
The expected Hessian equals

$$
    \begin{aligned}
    ℋ _ {\theta} & =-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼\left[\log f\left(X \mid \theta _ {0}\right)\right] \cr
    & =-\left.\frac{\partial}{\partial \theta} 𝔼\left[\frac{\frac{\partial}{\partial \theta^{\prime}} f(X \mid \theta)}{f(X \mid \theta)}\right]\right\vert _ {\theta=\theta _ {0}} \cr
    & =-\left.\frac{\partial}{\partial \theta} 𝔼\left[\frac{\frac{\partial}{\partial \theta^{\prime}} f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right\vert _ {\theta=\theta _ {0}}  \qquad (10.3)
    \end{aligned}
$$

$$
    \begin{aligned}
    & +𝔼\left[\frac{\frac{\partial}{\partial \theta} f\left(X \mid \theta _ {0}\right) \frac{\partial}{\partial \theta^{\prime}} f\left(X \mid \theta _ {0}\right)}{f\left(X \mid \theta _ {0}\right)^{2}}\right] . \qquad (10.4)
    \end{aligned}
$$

The second equality uses the Leibniz Rule to bring one of the derivatives inside the expectation. The third applies the product rule of differentiation. The outer derivative is applied first to the numerator of the second line (this is (10.3)) and applied second to the denominator of the second line (this is (10.4)).

Using the Leibniz Rule (Theorem A.22) to bring the derivative outside the expectation, (10.3) equals

$$
    \begin{aligned}
    -\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼\left[\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right\vert _ {\theta=\theta _ {0}} & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f\left(x \mid \theta _ {0}\right) d x\right\vert _ {\theta=\theta _ {0}} \cr
    & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int f(x \mid \theta) d x\right\vert _ {\theta=\theta _ {0}}  \qquad (10.5)\cr
    & =-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 1 \cr
    & =0 .
    \end{aligned}
$$

The first equality writes the expectation as an integral with respect to the true density $f\left(x \mid \theta _ {0}\right)$ under correct specification. The densities cancel in the second line due to the assumption of correct specification. The third equality uses the fact that $f(x \mid \theta)$ is a valid model so integrates to one.

Using the definition of the efficient score $S$, (10.4) equals $𝔼\left[S S^{\prime}\right]=ℐ _ {\theta}$. Together we have shown that $ℋ _ {\theta}=ℐ _ {\theta}$ as claimed.

**Note (addendum).** Mathematical completion: Both the statement and proof omit interiority $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, smoothness, and dominated-differentiation envelopes (and in the first line of the proof, read $-\left.\frac{\partial^{2}}{\partial \theta \partial \theta'}𝔼 _ {\theta _ {0}}[\log f(X \mid \theta)]\right\vert _ {\theta=\theta _ {0}}$, where $X \sim P _ {\theta _ {0}}$ is held fixed while $\theta$ varies). (1) *Classical* $C^{2}$ *dominated proof* (Newey and McFadden (1994, Theorem 3.3), Newey and McFadden (1994, Lemma 3.6)): Let $\mu$ be a $\sigma$-finite dominating measure, $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, and $U = B(\theta _ {0}, r) \subseteq \Theta$ an open ball on which $𝒮 = \lbrace x \in 𝒳 : f(x \mid \theta) \gt 0\rbrace$ is independent of $\theta$ and $\theta \mapsto f(x \mid \theta)$ is $C^{2}$ for $\mu$-a.e. $x \in 𝒮$, with $𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta _ {0})\vert \lt \infty$, $\sup _ {\theta \in U}(\Vert\nabla _ {\theta} f(x \mid \theta)\Vert + \Vert\nabla _ {\theta}^{2} f(x \mid \theta)\Vert) \le g(x) \in L^{1}(\mu)$, and $\sup _ {\theta \in U}(\Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert + \Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert) \le G(X) \in L^{1}(P _ {\theta _ {0}})$. By `Result (10.7 expected single-observation Hessian)`, $ℋ _ {\theta} = -𝔼 _ {\theta _ {0}}[\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0})]$. On $𝒮$, the matrix quotient rule applied to $\nabla _ {\theta}\log f(x \mid \theta) = f(x \mid \theta)^{-1}\nabla _ {\theta} f(x \mid \theta)$ at $\theta _ {0}$ gives $-\nabla _ {\theta}^{2}\log f(x \mid \theta _ {0}) = -f(x \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(x \mid \theta _ {0}) + S(x)S(x)'$. Because $\Vert\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0})\Vert \le G(X) \in L^{1}(P _ {\theta _ {0}})$ and $𝔼 _ {\theta _ {0}}[f(X \mid \theta _ {0})^{-1}\Vert\nabla _ {\theta}^{2} f(X \mid \theta _ {0})\Vert] = \int _ {𝒮} \Vert\nabla _ {\theta}^{2} f(x \mid \theta _ {0})\Vert\thinspace d\mu(x) \le \int _ {𝒳} g\thinspace d\mu \lt \infty$, we obtain $𝔼 _ {\theta _ {0}}\Vert S\Vert^{2} = \mathop{\mathrm{tr}}\nolimits 𝔼 _ {\theta _ {0}}[SS'] \lt \infty$; two applications of `Theorem A.14` and `Theorem A.26` (Bass (2024, Theorem 7.9)) under $g \in L^{1}(\mu)$ yield $𝔼 _ {\theta _ {0}}[f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0})] = \int _ {𝒳} \nabla _ {\theta}^{2} f(x \mid \theta _ {0})\thinspace d\mu(x) = \left.\nabla _ {\theta}^{2}\int _ {𝒳} f(x \mid \theta)\thinspace d\mu(x)\right\vert _ {\theta=\theta _ {0}} = \nabla _ {\theta}^{2}(1) = 0$, leaving $ℋ _ {\theta} = 𝔼 _ {\theta _ {0}}[SS'] = ℐ _ {\theta}$. (2) *Smoothness-free DQM curvature*: Even when $\log f(x \mid \theta)$ is not twice differentiable in $\theta$ (as in `Example (10.8 double exponential information)`), van der Vaart (1998, Theorem 5.39) shows that DQM at $\theta _ {0}$ together with local domination of $\vert\log f(X \mid \theta) - \log f(X \mid \theta _ {0})\vert$ implies $\ell(\theta) - \ell(\theta _ {0}) = -\frac{1}{2}(\theta - \theta _ {0})'ℐ _ {\theta}(\theta - \theta _ {0}) + o(\Vert\theta - \theta _ {0}\Vert^{2})$, so $ℋ _ {\theta} = ℐ _ {\theta}$ still holds; see also Newey and McFadden (1994, Result (the generalized information matrix equality)) and `hansen_2022_econometrics :: Theorem 28.4` (where $ℐ _ {\theta} = ℋ _ {\theta}$ collapses Takeuchi's TIC penalty $2\mathop{\mathrm{tr}}\nolimits(ℋ _ {\theta}^{-1}ℐ _ {\theta})$ to Akaike's ${2}K$). For $X \sim \mathrm{Uniform}(0, \theta)$ ($\theta _ {0} \gt 0$), moving support breaks the theorem: $ℐ _ {\theta} = 1/\theta _ {0}^{2}$ while $-𝔼 _ {\theta _ {0}}[\frac{\partial^{2}}{\partial \theta^{2}}\log f(X \mid \theta _ {0})] = -1/\theta _ {0}^{2}$ and $\ell(\theta)$ has a kink at $\theta _ {0}$.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 499-499; proof lines 1155-1186; manuscript p. 204.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L791-L866). Also: [`theorem_10_5`](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L629-L684)

---

[Next part](part_02.md)
