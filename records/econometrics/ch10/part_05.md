[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 5 of 7

### Result (10.17 asymptotic BC coverage)

**Depends on:** Theorem 10.13, Definition (10.17 bias-corrected percentile interval)

**Regime.** Common continuous symmetric limit; inherited: Theorem 10.13.

**Delivers.** Asymptotic nominal coverage of the BC interval.

**Statement.**
Furthermore, under the assumptions of Theorem 10.13, the BC interval has asymptotic coverage probability $1-\alpha$,
since the bias correction is asymptotically negligible.

**Proof.**
since the bias correction is asymptotically negligible.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.17 asymptotic BC coverage)`): Supplying the full proof under the hypotheses of `Theorem 10.13` (with $F _ \xi$ continuous, symmetric around ${0}$, and strictly increasing at $\xi _ {\alpha/2}$ and $\xi _ {1-\alpha/2}$ (as in `Theorem 10.13`; nothing more is needed), and $B = B _ n \to \infty$): first, continuity and symmetry $F _ \xi(-x) = 1 - F _ \xi(x)$ at $x = 0$ imply $F _ \xi(0) = 1/2$; by (10.19) at the continuity point ${0}$ and conditional DKW (Massart (1990, Theorem 1)), $p^\ast = \frac{1}{B}\sum _ {b=1}^B \mathbb{1}\lbrace a _ n(\widehat{\theta} _ b^\ast - \widehat{\theta}) \le 0\rbrace = G _ n^\ast(0) + O _ {p^\ast}(B^{-1/2}) \xrightarrow{p^\ast} F _ \xi(0) = 1/2$. By `Theorem 10.3` applied to the continuous function $p \mapsto \Phi(z _ \beta + 2\Phi^{-1}(p))$ on $(0, 1)$, $z _ 0^\ast = \Phi^{-1}(p^\ast) \xrightarrow{p^\ast} \Phi^{-1}(1/2) = 0$, whence $x _ n^\ast(\beta) = \Phi(z _ \beta + 2 z _ 0^\ast) \xrightarrow{p^\ast} \Phi(z _ \beta) = \beta$ for both $\beta = \alpha/2$ and $\beta = 1 - \alpha/2$. Next, for any ${\epsilon \gt 0}$, strict increase at $\xi _ \beta$ gives $F _ \xi(\xi _ \beta - \epsilon) \lt \beta \lt F _ \xi(\xi _ \beta + \epsilon)$, so choose ${\delta \gt 0}$ with $F _ \xi(\xi _ \beta - \epsilon) \lt \beta - 2\delta \lt \beta + 2\delta \lt F _ \xi(\xi _ \beta + \epsilon)$; on the high-probability event $\lbrace\vert x _ n^\ast(\beta) - \beta\vert \lt \delta,\thinspace \vert G _ n^\ast(\xi _ \beta \pm \epsilon) - F _ \xi(\xi _ \beta \pm \epsilon)\vert \lt \delta,\thinspace \sup _ u \vert\widehat{G} _ {n,B}^\ast(u) - G _ n^\ast(u)\vert \lt \delta\rbrace$, monotonicity of quantiles gives $\xi _ \beta - \epsilon \le a _ n(q _ {x _ n^\ast(\beta)}^\ast - \widehat{\theta}) \le \xi _ \beta + \epsilon$, proving $a _ n(q _ {x _ n^\ast(\alpha/2)}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \xi _ {\alpha/2}$ and $a _ n(q _ {x _ n^\ast(1-\alpha/2)}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \xi _ {1-\alpha/2}$; repeating the final Slutsky step of `Theorem 10.13` yields $ℙ(\theta \in C^{\mathrm{bc}}) \to F _ \xi(-\xi _ {\alpha/2}) - F _ \xi(-\xi _ {1-\alpha/2}) = 1 - \alpha$.

**Note.** The argument is in the running text on working-copy line 925. Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 924-925; proof lines 925-925; manuscript p. 281.

**Note (references).** (1) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1080-L1153)

---

### Result (10.17 BC transformation equivariance)

**Depends on:** Definition (10.17 bias-corrected percentile interval)

**Regime.** Monotone transformation in the quantile-equivariance argument.

**Delivers.** Transformation-respecting bias-corrected interval.

**Statement.**
An important property of the BC percentile interval is that it is transformation-respecting (like the percentile interval).

**Proof.**
To see this, observe that $p^{\ast}$ is invariant to transformations because it is a probability, and thus $z _ {0}^{\ast}$ and $x(\alpha)$ are invariant. Since the interval is constructed from the $x(\alpha / 2)$ and $x(1-\alpha / 2)$ quantiles, the quantile equivariance property shows that the interval is transformation-respecting.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.17 BC transformation equivariance)`): Let $m : I \to ℝ$ be **strictly increasing and continuous** on an interval $I \subset ℝ$ containing $\lbrace\widehat{\theta}\rbrace \cup \lbrace\widehat{\theta} _ b^\ast\rbrace _ {b=1}^B$ (and assume $0 \lt p^\ast \lt 1$ so $z _ 0^\ast$ is finite). Because a strictly increasing function is order-embedding ($u \le v \iff m(u) \le m(v)$, even when ties $\widehat{\theta} _ b^\ast = \widehat{\theta}$ occur!), every indicator in (10.22) satisfies $\mathbb{1}\lbrace m(\widehat{\theta} _ b^\ast) \le m(\widehat{\theta})\rbrace = \mathbb{1}\lbrace\widehat{\theta} _ b^\ast \le \widehat{\theta}\rbrace$ identically, so $p _ {m(\theta)}^\ast = p _ \theta^\ast$, $z _ {0,m(\theta)}^\ast = \Phi^{-1}(p _ {m(\theta)}^\ast) = z _ {0,\theta}^\ast$, and $x _ {m(\theta)}(\alpha) = x _ \theta(\alpha)$ identically in finite samples; applying `Result (10.8 transformation-respecting percentile interval)` at quantile levels $x(\alpha/2)$ and $x(1 - \alpha/2)$ (with non-interpolated order-statistic or generalized-inverse quantiles) gives $C _ {m(\theta)}^{\mathrm{bc}} = [m(q _ {x(\alpha/2)}^\ast), m(q _ {x(1-\alpha/2)}^\ast)]$. Note that if $m$ is merely *non-decreasing* (with flat segments), ties $m(\widehat{\theta} _ b^\ast) = m(\widehat{\theta})$ can arise when $\widehat{\theta} _ b^\ast \gt \widehat{\theta}$, increasing $p^\ast$ and breaking exact invariance; if $m$ is strictly *decreasing*, one has $\mathbb{1}\lbrace m(\widehat{\theta} _ b^\ast) \lt m(\widehat{\theta})\rbrace = \mathbb{1}\lbrace\widehat{\theta} _ b^\ast \gt \widehat{\theta}\rbrace$, reversing the bias sign $z _ 0 \mapsto -z _ 0$ (up to tie atoms at $\widehat{\theta}$) and swapping the endpoints.

**Note.** The argument is in the running text on working-copy line 928. Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 927-927; proof lines 928-928; manuscript p. 281.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L598-L625)

---

### Definition (10.18 accelerated bias-corrected percentile interval)

**Depends on:** Definition (10.17 bias-corrected percentile interval), Definition (10.1 jackknife)

**Statement.**
A further improvement on the BC interval was made by Efron (1987) to account for the skewness in the sampling distribution, which can be modeled by specifying that the variance of the estimator depends on the parameter. The resulting **bootstrap accelerated bias-corrected percentile interval** $\left(\mathrm{BC} _ {a}\right)$ has improved performance on the BC interval, but requires a bit more computation and is less intuitive to understand.

The construction is a generalization of that for the BC intervals. The assumption is that there is an unknown but strictly increasing transformation $\psi(\theta)$ and unknown constants $a$ and $z _ {0}$ such that

$$
    Z=\frac{\psi(\widehat{\theta})-\psi(\theta)}{1+a \psi(\theta)}+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.28)
$$

(As before, the assumption that $Z$ is normal could be replaced by any known symmetric and invertible distribution.)

The constant $z _ {0}$ is estimated by (10.23) just as for the BC interval. There are several possible estimators of $a$. Efron's suggestion is a scaled jackknife estimator of the skewness of $\widehat{\theta}$ :

$$
    \begin{aligned}
    \widehat{a} & =\frac{\sum _ {i=1}^{n}\left(\bar{\theta}-\widehat{\theta} _ {(-i)}\right)^{3}}{6\left(\sum _ {i=1}^{n}\left(\bar{\theta}-\widehat{\theta} _ {(-i)}\right)^{2}\right)^{3 / 2}} \cr
    \bar{\theta} & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{\theta} _ {(-i)} .
    \end{aligned}
$$

The jackknife estimator of $\widehat{a}$ makes the $\mathrm{BC} _ {a}$ interval more computationally costly than other intervals.

Define for any $\alpha$ the adjusted version

$$
    x(\alpha)=\Phi\left(z _ {0}+\frac{z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right) .
$$

The $\mathrm{BC} _ {a}$ percentile interval is

$$
    C^{\mathrm{bca}}=\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right] .
$$

Note that $x(\alpha)$ simplifies to (10.24) and $C^{\mathrm{bca}}$ simplies to $C^{\mathrm{bc}}$ when $a=0$. While $C^{\mathrm{bc}}$ improves on $C^{\mathrm{pc}}$ by correcting the median bias, $C^{\mathrm{bca}}$ makes a further correction for skewness.

The $\mathrm{BC} _ {a}$ interval is only well-defined for values of $\alpha$ such that $a\left(z _ {\alpha}+z _ {0}\right)\lt1$. (Or equivalently, if $\alpha\lt\Phi\left(a^{-1}-z _ {0}\right)$ for $a\gt0$ and $\alpha\gt\Phi\left(a^{-1}-z _ {0}\right)$ for $a\lt0$.)

**Referenced equations:**

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

$$
    x(\alpha)=\Phi\left(z _ {\alpha}+2 z _ {0}\right) . \qquad (10.24)
$$

**Note (addendum).** Mathematical completion: Well-posedness of Efron's jackknife acceleration estimator $\widehat{a}$ and adjusted quantile levels $x(\alpha)$ requires three finite-sample conditions: (i) every leave-one-out estimate $\widehat{\theta} _ {(-i)}$ ($i = 1, \dots, n$) exists and is not constant across $i$, so $\sum _ {i=1}^n (\bar{\theta} - \widehat{\theta} _ {(-i)})^2 \gt 0$ (otherwise ${0}/0$ arises; setting $\widehat{a} = 0$ reduces $C^{\mathrm{bca}}$ to $C^{\mathrm{bc}}$); (ii) $0 \lt p^\ast \lt 1$ so $z _ 0 = \Phi^{-1}(p^\ast) \in ℝ$ is finite; and (iii) the denominator condition $\widehat{a}(z _ {\alpha/2} + z _ 0) \lt 1$ and $\widehat{a}(z _ {1-\alpha/2} + z _ 0) \lt 1$ holds (under the smooth function model of `Theorem 10.7` with $𝔼[\Vert h(Y _ 1)\Vert^3] \lt \infty$ and $\sigma _ \theta^2 = 𝑮'\Sigma 𝑮 \gt 0$, $\bar{\theta} - \widehat{\theta} _ {(-i)} = \frac{1}{n-1}\psi _ i + o _ p(n^{-1})$ where $\psi _ i = 𝑮'(h(Y _ i) - \mu)$ is the influence function, so $\widehat{a} = \frac{1}{6 n^{1/2}} \frac{n^{-1}\sum _ {i=1}^n \psi _ i^3}{(n^{-1}\sum _ {i=1}^n \psi _ i^2)^{3/2}} + o _ p(n^{-1/2}) = O _ p(n^{-1/2}) \xrightarrow{p} 0$ while $z _ 0 = O _ p(n^{-1/2})$, guaranteeing $\widehat{a}(z _ \beta + z _ 0) \xrightarrow{p} 0 \lt 1$ for any fixed $\beta \in (0, 1){}$).

**Note.** Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 936-971; manuscript p. 281-282.

**Note (references).** (1) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410)

---

### Result (10.18 accelerated interval equivariance)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval), Result (10.8 transformation-respecting percentile interval)

**Regime.** Monotone transformation of the parameter under the stated quantile construction.

**Delivers.** Transformed accelerated percentile endpoints.

**Statement.**
The $\mathrm{BC} _ {a}$ interval, like the BC and percentile intervals, is transformation-respecting. Thus if $\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right]$ is the $\mathrm{BC} _ {a}$ interval for $\theta$, then $\left[m\left(q _ {x(\alpha / 2)}^{\ast}\right), m\left(q _ {x(1-\alpha / 2)}^{\ast}\right)\right]$ is the $\mathrm{BC} _ {\alpha}$ interval for $\phi=m(\theta)$ when $m(\theta)$ is monotone.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.18 accelerated interval equivariance)`): A crucial Lean-4 distinction separates **known / analytical-influence $a$** from **finite-difference jackknife $\widehat{a}$**! (1) When $a$ is either known from the transformation model (10.28) (Efron (1987, Lemma 1)) or estimated via analytical nonparametric delta-method derivatives $\widehat{g} _ i = \nabla (m \circ g)(\bar{h})'(h _ i - \bar{h}) = m'(g(\bar{h})) \nabla g(\bar{h})'(h _ i - \bar{h})$ (Hall (1992, Section 3.10.4)), any strictly increasing $C^1$ transformation $\phi = m(\theta)$ with $m'(\widehat{\theta}) \gt 0$ leaves the model (10.28) invariant under $\widetilde{\psi} = \psi \circ m^{-1}$ with the *identical* constants $(z _ 0, a)$ because $\widetilde{\psi}(\widehat{\phi}) = \psi(\widehat{\theta})$, $\widetilde{\psi}(\phi) = \psi(\theta)$, and in the analytical skewness ratio $m'(\widehat{\theta})^3 \gt 0$ factors out of both numerator $\sum _ {i=1}^n \widehat{g} _ i^3$ and denominator $6(\sum _ {i=1}^n \widehat{g} _ i^2)^{3/2}$ and cancels identically; since $p^\ast$ and $z _ 0^\ast$ are also invariant (`Result (10.17 BC transformation equivariance)`), $x(\alpha/2)$ and $x(1 - \alpha/2)$ are **identically invariant in finite samples** and quantile equivariance yields $C _ {m(\theta)}^{\mathrm{bca}} = [m(q _ {x(\alpha/2)}^\ast), m(q _ {x(1-\alpha/2)}^\ast)]$. (2) By contrast, if $\widehat{a}$ is computed from **finite-sample jackknife leave-one-out differences** $\bar{\theta} - \widehat{\theta} _ {(-i)}$, exact finite-sample invariance of $\widehat{a}$ holds for all positive affine maps $m(\theta) = c _ 0 + c _ 1\theta$ ($c _ 1 \gt 0$), whereas for nonlinear strictly increasing $m$ (e.g. $m(\theta) = e^\theta$ on $n = 3$ with $\widehat{\theta} _ {(-i)} = (0, 1, 2)$, where $\widehat{a} _ \theta = 0$ while $\widehat{a} _ {e^\theta} \neq 0$) it holds **asymptotically up to $O _ p(n^{-3/2})$**: Taylor expansion $m(\widehat{\theta} _ {(-i)}) - \overline{m(\widehat{\theta})} = m'(\widehat{\theta})(\widehat{\theta} _ {(-i)} - \bar{\theta}) + O _ p(n^{-2})$ yields $\widehat{a} _ {m(\theta)} = \widehat{a} _ \theta + O _ p(n^{-3/2})$, so $x _ {m(\theta)}(\beta) - x _ \theta(\beta) = O _ p(n^{-3/2})$ and the endpoints agree to third order $O _ p(n^{-2})$.

**Note.** Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 973-973; manuscript p. 282.

**Note (references).** (1) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L661-L702)

---

### Result (10.18 exact accelerated interval coverage)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval)

**Regime.** Increasing transformation satisfying (10.28) with known acceleration and admissible quantiles.

**Delivers.** Exact coverage of the accelerated bias-corrected interval.

**Statement.**
This shows that the $\mathrm{BC} _ {a}$ interval $C^{\text {bca }}$ has exact coverage under the assumption (10.28) with $a$ known.

**Referenced equations:**

$$
    Z=\frac{\psi(\widehat{\theta})-\psi(\theta)}{1+a \psi(\theta)}+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.28)
$$

$$
    z _ {0}=\Phi^{-1}\left(ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \widehat{\theta}\right]\right) \qquad (10.27)
$$

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

**Proof.**
We now give a justification for the $\mathrm{BC} _ {a}$ interval. The most difficult feature to understand is the estimator $\widehat{a}$ for $a$. This involves higher-order approximations which are too advanced for our treatment, so we instead refer readers to Chapter 4.1.4 of Shao and Tu (1995) and simply assume that $a$ is known.

We now show that assumption (10.28) with $a$ known implies that $C^{\text {bca }}$ has exact coverage. The argument is essentially the same as that given in the previous section. Assumption (10.28) implies that the bootstrap distribution satisfies

$$
    ℙ^{\ast}\left[\frac{\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})}{1+a \psi(\widehat{\theta})}+z _ {0} \leq x\right]=\Phi(x) . \qquad (10.29)
$$

Evaluating at $x=z _ {0}$ and inverting we obtain (10.27) which is the same as for the BC interval. Thus the estimator (10.23) is consistent as $B \rightarrow \infty$ and we can treat $z _ {0}$ as if it were known.

From (10.29) we deduce that

$$
    \begin{aligned}
    x(\alpha) & =ℙ^{\ast}\left[\frac{\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})}{1+a \psi(\widehat{\theta})} \leq \frac{z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right] \cr
    & =ℙ^{\ast}\left[\widehat{\theta}^{\ast} \leq \psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right)\right] .
    \end{aligned}
$$

This shows that $\psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right)$ equals the $x(\alpha)^{th}$ bootstrap quantile. Hence we can write $C^{\text {bca }}$ as

$$
    C^{\mathrm{bca}}=\left[\psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha / 2}+z _ {0}}{1-a\left(z _ {\alpha / 2}+z _ {0}\right)}\right), \quad \psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {1-\alpha / 2}+z _ {0}}{1-a\left(z _ {1-\alpha / 2}+z _ {0}\right)}\right)\right] .
$$

It has coverage probability

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{bca}}\right] & =ℙ\left[\psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {\alpha / 2}+z _ {0}}{1-a\left(z _ {\alpha / 2}+z _ {0}\right)}\right) \leq \theta \leq \psi^{-1}\left(\frac{\psi(\widehat{\theta})+z _ {1-\alpha / 2}+z _ {0}}{1-a\left(z _ {1-\alpha / 2}+z _ {0}\right)}\right)\right] \cr
    & =ℙ\left[\frac{\psi(\widehat{\theta})+z _ {\alpha / 2}+z _ {0}}{1-a\left(z _ {\alpha / 2}+z _ {0}\right)} \leq \psi(\theta) \leq \frac{\psi(\widehat{\theta})+z _ {1-\alpha / 2}+z _ {0}}{1-a\left(z _ {1-\alpha / 2}+z _ {0}\right)}\right] \cr
    & =ℙ\left[-z _ {\alpha / 2} \geq \frac{\psi(\widehat{\theta})-\psi(\theta)}{1+a \psi(\theta)}+z _ {0} \geq-z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[z _ {1-\alpha / 2} \geq Z \geq z _ {\alpha / 2}\right] \cr
    & =1-\alpha .
    \end{aligned}
$$

The second equality applies the transformation $\psi(\theta)$. The fourth equality uses the model (10.28) and the fact $z _ {\alpha}=-z _ {1-\alpha}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.18 exact accelerated interval coverage)`): Beyond parametric-bootstrap exactness (`Result (10.17 exact BC coverage)`) and the stated inequality $a(z _ \beta + z _ 0) \lt 1$ for $\beta \in \lbrace\alpha/2, 1 - \alpha/2\rbrace$, two **omitted domain/positivity hypotheses** are essential for the proof steps in (10.29) and the subsequent displays to be valid (Efron (1987, Lemma 1)): (i) the scale factor in (10.28) must be **strictly positive across the parameter space**, i.e. $1 + a\psi(\theta) \gt 0$ for all $\theta \in \Theta$ and $1 + a\psi(\widehat{\theta}) \gt 0$ almost surely—otherwise multiplying $\frac{\psi(\widehat{\theta}^\ast) - \psi(\widehat{\theta})}{1 + a\psi(\widehat{\theta})} \le \frac{z _ \alpha + z _ 0}{1 - a(z _ \alpha + z _ 0)}$ by $1 + a\psi(\widehat{\theta})$ or dividing $\psi(\widehat{\theta}) - \psi(\theta) \le -(1 + a\psi(\theta))(z _ {\alpha/2} + z _ 0)$ by $1 + a\psi(\theta)$ reverses the inequality!—and (ii) the image $\psi(\Theta)$ must equal the open half-line $J _ a = \lbrace u \in ℝ : 1 + a u \gt 0\rbrace$ (which is $ℝ$ when $a = 0$, $(-1/a, \infty)$ when $a \gt 0$, and $(-\infty, -1/a)$ when $a \lt 0$). Check that under (i)–(ii) and $1 - a(z _ \beta + z _ 0) \gt 0$, the argument of $\psi^{-1}$ automatically lies in $J _ a = \psi(\Theta)$: indeed $1 + a \frac{\psi(\widehat{\theta}) + z _ \beta + z _ 0}{1 - a(z _ \beta + z _ 0)} = \frac{1 + a\psi(\widehat{\theta})}{1 - a(z _ \beta + z _ 0)} \gt 0$! Moreover, writing $1 + a\psi(\widehat{\theta}) = (1 + a\psi(\theta))(1 + a(Z - z _ 0))$, exact finite-sample positivity $1 + a\psi(\widehat{\theta}) \gt 0$ a.s. holds iff $Z$ is supported on $\lbrace z \in ℝ : 1 + a(z - z _ 0) \gt 0\rbrace$ (so for $a \neq 0$ the hypotheses contradict $Z \sim \mathrm{N}(0, 1)$: under (ii), $\widehat{\theta} \in \Theta$ gives $1 + a\psi(\widehat{\theta}) \gt 0$ surely, hence $1 + a(Z - z _ 0) \gt 0$ surely, while $ℙ(1 + a(Z - z _ 0) \le 0)$ equals $\Phi(z _ 0 - a^{-1}) \gt 0$ for $a \gt 0$ and $1 - \Phi(z _ 0 - a^{-1}) \gt 0$ for $a \lt 0$; with $\mathrm{N}(0, 1)$ the exact result holds only for $a = 0$, which is `Result (10.17 exact BC coverage)`. For $a \neq 0$ it holds when $\mathrm{N}(0, 1)$ is replaced throughout, in $z _ \beta$, $x(\alpha)$ and (10.23), by a continuous law $H$ symmetric about ${0}$ with support inside $\lbrace z : 1 + a(z - z _ 0) \gt 0\rbrace$ and strictly increasing at $z _ 0$ and at $z _ 0 + (z _ \beta + z _ 0)/(1 - a(z _ \beta + z _ 0))$, for example $H = \mathrm{Uniform}[-1, 1]$ with $a = 1/4$, $z _ 0 = 0$, $\alpha = 1/2$; truncating $\mathrm{N}(0, 1)$ to the half-line alone does not work, because that law is not symmetric about ${0}$. Condition (ii) is not needed for the coverage identity: the endpoints are bootstrap quantiles, so they lie in $\Theta$).

**Note.** The argument is in the running text on working-copy lines 975–1012. Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 1013-1013; proof lines 975-1012; manuscript p. 283.

**Note (references).** (1) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410) (2) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L335-L450). Added: the reference law is a continuous symmetric law, with conditions that keep the pivot inside its range. Under the book's assumptions the pivot is bounded on one side, so it cannot be normal unless the acceleration constant is zero. Also: [`result_10_18_exact_accelerated_interval_coverage_gaussian_a_eq_zero`](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L475-L540)

---

### Definition (10.19 bootstrap t-ratio)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
In many cases we can obtain improvement in accuracy by bootstrapping a studentized statistic such as a t-ratio. Let $\widehat{\theta}$ be an estimator of a scalar parameter $\theta$ and $s(\widehat{\theta})$ a standard error. The sample t-ratio is

$$
    T=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} .
$$

The bootstrap t-ratio is

$$
    T^{\ast}=\frac{\widehat{\theta}^{\ast}-\widehat{\theta}}{s\left(\widehat{\theta}^{\ast}\right)}
$$

where $s\left(\widehat{\theta}^{\ast}\right)$ is the standard error calculated on the bootstrap sample. Notice that the bootstrap t-ratio is centered at the parameter estimator $\widehat{\theta}$. This is because $\widehat{\theta}$ is the "true value" in the bootstrap universe.

**Note (addendum).** Mathematical completion: Well-posedness of $T^\ast = (\widehat{\theta}^\ast - \widehat{\theta})/s(\widehat{\theta}^\ast)$ on $(\Omega \times \Omega^\ast, ℱ \otimes ℱ^\ast)$ requires $s(\widehat{\theta}^\ast) \gt 0$ on the bootstrap draw; because finite-sample resamples include degenerate atoms such as $Y _ 1^\ast = \dots = Y _ n^\ast = Y _ 1$ (with conditional mass $\ge n^{-(n-1)} \gt 0$) on which $s(\widehat{\theta}^\ast) = 0$, in Lean 4 one defines $T^\ast = (\widehat{\theta}^\ast - \widehat{\theta})/s(\widehat{\theta}^\ast)$ on $\lbrace s(\widehat{\theta}^\ast) \gt 0\rbrace$ and $T^\ast = 0$ on $\lbrace s(\widehat{\theta}^\ast) \le 0\rbrace$ (under `Result (10.19 bootstrap t-ratio normal limit)`, $ℙ^\ast(s(\widehat{\theta}^\ast) \gt 0) \xrightarrow{p} 1$, so the convention on $\lbrace s(\widehat{\theta}^\ast) = 0\rbrace$ is asymptotically negligible). Notice that $T^\ast$ MUST be centered at the full-sample estimate $\widehat{\theta}$—the true parameter of the bootstrap population $F _ n$—and studentized by the **recomputed** bootstrap standard error $s(\widehat{\theta}^\ast)$ rather than $s(\widehat{\theta})$ (`Exercise 10.6`).

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1021-1033; manuscript p. 283.

---

### Definition (10.19 percentile-t interval)

**Depends on:** Definition (10.19 bootstrap t-ratio)

**Statement.**
The percentile-t interval is formed using the distribution of $T^{\ast}$. This can be calculated via the bootstrap algorithm. On each bootstrap sample the estimator $\widehat{\theta}^{\ast}$ and its standard error $s\left(\widehat{\theta}^{\ast}\right)$ are calculated, and the t-ratio $T^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) / s\left(\widehat{\theta}^{\ast}\right)$ calculated and stored. This is repeated $B$ times. The $\alpha^{th}$ quantile $q _ {\alpha}^{\ast}$ is estimated by the $\alpha^{th}$ empirical quantile (or any quantile estimator) from the $B$ bootstrap draws of $T^{\ast}$.

The bootstrap percentile-t confidence interval is defined as

$$
    C^{\mathrm{pt}}=\left[\widehat{\theta}-s(\widehat{\theta}) q _ {1-\alpha / 2}^{\ast}, \widehat{\theta}-s(\widehat{\theta}) q _ {\alpha / 2}^{\ast}\right] .
$$

**Note (addendum).** Mathematical completion: Pay close attention to the **reversed quantile reflection** in (10.30): starting from the approximate pivot statement $1 - \alpha \approx ℙ(q _ {\alpha/2}^\ast \le \frac{\widehat{\theta} - \theta}{s(\widehat{\theta})} \le q _ {1-\alpha/2}^\ast)$ (assuming $s(\widehat{\theta}) \gt 0$), multiplying by $s(\widehat{\theta}) \gt 0$ and solving for $\theta$ reverses the inequalities to $\widehat{\theta} - s(\widehat{\theta}) q _ {1-\alpha/2}^\ast \le \theta \le \widehat{\theta} - s(\widehat{\theta}) q _ {\alpha/2}^\ast$, so the *upper* quantile $q _ {1-\alpha/2}^\ast$ enters the *lower* endpoint and the *lower* quantile $q _ {\alpha/2}^\ast$ enters the *upper* endpoint (Hall (1992, Section 3.2)): if $T^\ast$ is positively skewed ($q _ {1-\alpha/2}^\ast \gt -q _ {\alpha/2}^\ast \gt 0$), $C^{\mathrm{pt}}$ extends further to the *left* of $\widehat{\theta}$ to compensate for upward skewness of $\widehat{\theta}$, whereas Efron's percentile interval $C^{\mathrm{pc}}$ extends further to the *right* (Hall (1988)). Unlike $C^{\mathrm{pc}}$, $C^{\mathrm{bc}}$, and $C^{\mathrm{bca}}$, $C^{\mathrm{pt}}$ is equivariant under positive affine transformations $\phi = a + c\theta$ ($c \gt 0$, when $s(a + c\widehat{\theta}) = c s(\widehat{\theta}){}$) but is *not* transformation-respecting under nonlinear monotone transformations $m(\theta)$.

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1035-1041; manuscript p. 283.

**Note (references).** (1) Hall, Peter (1988): “Theoretical comparison of bootstrap confidence intervals,” *The Annals of Statistics*, 16, 927-953. · [DOI 10.1214/aos/1176350933](https://doi.org/10.1214/aos/1176350933) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

---

### Procedure (10.19 nested bootstrap)

**Depends on:** Definition (10.7 bootstrap standard error), Definition (10.19 percentile-t interval)

**Statement.**
Furthermore, percentile-t intervals can be constructed using bootstrap standard errors. That is, the statistics $T$ and $T^{\ast}$ can be computed using bootstrap standard errors $s _ {\widehat{\theta}}^{\text {boot }}$. This is computationally costly as it requires what we call a "nested bootstrap". Specifically, for each bootstrap replication, a random sample is drawn, the bootstrap estimate $\widehat{\theta}^{\ast}$ computed, and then $B$ additional bootstrap sub-samples drawn from the bootstrap sample to compute the bootstrap standard error for the bootstrap estimate $\widehat{\theta}^{\ast}$. Effectively $B^{2}$ bootstrap samples are drawn and estimated, which increases the computational requirement by an order of magnitude.

**Note (addendum).** Mathematical completion: Formally (Beran (1988); Hall (1992, Section 3.11)), conditional on $𝒳 _ n$, the outer loop draws $B _ 1$ independent resamples $𝒳 _ {n,b}^\ast$ ($b = 1, \dots, B _ 1$) from $F _ n$, and for each $b$ the inner loop draws $B _ 2$ conditionally independent second-level resamples $𝒳 _ {n,b,c}^{\ast\ast}$ ($c = 1, \dots, B _ 2$) from the empirical distribution $F _ {n,b}^\ast$ of $𝒳 _ {n,b}^\ast$, computing $s _ {B _ 2}(\widehat{\theta} _ b^\ast) = \left(\frac{1}{B _ 2 - 1}\sum _ {c=1}^{B _ 2} (\widehat{\theta} _ {b,c}^{\ast\ast} - \bar{\theta} _ b^{\ast\ast})^2\right)^{1/2}$ at total computational cost $O(B _ 1 B _ 2 n)$. For first-order validity (`Theorem 10.14`) one requires $B _ 1 \to \infty$, $B _ 2 \to \infty$, and conditional uniform square integrability in probability of $a _ n(\widehat{\theta}^{\ast\ast} - \widehat{\theta}^\ast)$ given $𝒳 _ n^\ast$ (`Theorem 10.9`, or inner-loop variance trimming as in `Theorem 10.12` so rare heavy-tailed inner draws do not inflate $s _ {B _ 2}(\widehat{\theta} _ b^\ast){}$), while higher-order Edgeworth refinement (`Theorem 10.15`) requires $B _ 2 / n \to \infty$ so inner Monte Carlo variance error $O _ {p^\ast}(B _ 2^{-1/2})$ does not dominate the $O _ p(n^{-1/2})$ studentization polynomial (Hall (1986)).

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1053-1053; manuscript p. 284.

**Note (references).** (1) Beran, Rudolf (1988): “Prepivoting test statistics: A bootstrap view of asymptotic refinements,” *Journal of the American Statistical Association*, 83, 687-697. · [DOI 10.1080/01621459.1988.10478649](https://doi.org/10.1080/01621459.1988.10478649) (2) Hall, Peter (1986): “On the number of bootstrap simulations required to construct a confidence interval,” *The Annals of Statistics*, 14, 1453-1462. · [DOI 10.1214/aos/1176350169](https://doi.org/10.1214/aos/1176350169) (3) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

---

### Result (10.19 bootstrap t-ratio normal limit)

**Depends on:** Definition (10.19 bootstrap t-ratio), Theorem 10.7, Theorem 10.8, Theorem 6.10

**Regime.** i.i.d. smooth-function model with plug-in standard errors; inherited: Theorems 6.10, 10.7 and 10.8.

**Delivers.** Original and bootstrap studentized roots have the same standard normal limit.

**Statement.**
This shows that the sample and bootstrap t-ratios have the same asymptotic distribution.

**Proof.**
First, consider the smooth function model, where $\widehat{\theta}=g(\widehat{\mu})$ and $s(\widehat{\theta})=\sqrt{\frac{1}{n} \widehat{𝑮}^{\prime} \widehat{𝑽} \widehat{𝑮}}$ with bootstrap analogs $\widehat{\theta}^{\ast}=g\left(\widehat{\mu}^{\ast}\right)$ and $s\left(\widehat{\theta}^{\ast}\right)=\sqrt{\frac{1}{n} \widehat{𝑮}^{\ast \prime} \widehat{𝑽}^{\ast} \widehat{𝑮}^{\ast}}$. From Theorems 6.10, 10.7, and 10.8

$$
    T=\frac{\sqrt{n}(\widehat{\theta}-\theta)}{\sqrt{\widehat{𝑮}^{\prime} \widehat{𝑽} \widehat{𝑮}}} \underset{d}{\longrightarrow} Z
$$

and

$$
    T^{\ast}=\frac{\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right)}{\sqrt{\widehat{𝑮}^{\ast \prime} \widehat{𝑽}^{\ast} \widehat{𝑮}^{\ast}}} \underset{d^{\ast}}{\longrightarrow} Z
$$

where $Z \sim \mathrm{\nobreakspace N}(0,1)$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.19 bootstrap t-ratio normal limit)`): In the scalar smooth function model ($k = 1$) under the hypotheses of `Theorem 10.7` ($𝔼[\Vert h(Y _ 1)\Vert^2] \lt \infty$, $g$ $C^1$ on an open neighborhood of $\mu$) **together with the non-degeneracy condition $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$**, `Theorem 10.7` gives $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \mathrm{N}(0, V _ \theta)$ and `Theorem 10.8` gives $\widehat{V} _ \theta^\ast \xrightarrow{p^\ast} V _ \theta \gt 0$. Since $v \mapsto v^{-1/2}$ is continuous on $(0, \infty)$ and $V _ \theta \in (0, \infty)$, `Theorem 10.3` yields $(\widehat{V} _ \theta^\ast)^{-1/2} \xrightarrow{p^\ast} V _ \theta^{-1/2}$ (with $ℙ^\ast(\widehat{V} _ \theta^\ast \gt 0) \xrightarrow{p} 1$); applying Bootstrap Slutsky (`Definition 10.2`) to $T^\ast = (\widehat{V} _ \theta^\ast)^{-1/2}\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta})$ (up to $o _ {p^\ast}(1)$ on $\lbrace\widehat{V} _ \theta^\ast = 0\rbrace$) proves $T^\ast \xrightarrow{d^\ast} V _ \theta^{-1/2}\mathrm{N}(0, V _ \theta) \stackrel{d}{=} \mathrm{N}(0, 1)$, and uniform convergence $\sup _ {x \in ℝ} \vert ℙ^\ast(T^\ast \le x) - \Phi(x)\vert \xrightarrow{p} 0$ follows by Bootstrap Pólya (`Definition 10.2`). Dropping $V _ \theta \gt 0$ falsifies the normal limit: if $Y _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ and $g(y) = y^2$ at $\mu = 0$ ($G = 2\mu = 0$, $V _ \theta = 0$), then $\sqrt{n} g'(\bar{Y}) = 2\sqrt{n}\bar{Y} \xrightarrow{d} 2Z$ so $T^\ast = \frac{n((\bar{Y}^\ast)^2 - \bar{Y}^2)}{2\vert\sqrt{n}\bar{Y}^\ast\vert\widehat{\sigma}^\ast} \Rightarrow \frac{2 Z Z^\ast + Z^{\ast2}}{2\vert Z + Z^\ast\vert} \neq \mathrm{N}(0, 1)$.

**Note.** The argument is in the running text on working-copy lines 1057–1069. Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1070-1070; proof lines 1057-1069; manuscript p. 284.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1405-L1494)

---

### Theorem 10.14

**Depends on:** Definition (10.19 percentile-t interval), Definition 10.2

**Regime.** Studentized sample and bootstrap statistics converge to the same continuous limit in (10.30) and (10.31).

**Delivers.** Asymptotic nominal coverage of the percentile-t interval.

**Statement.**
**Theorem 10.14** If (10.30) and (10.31) hold where $\xi$ is continuously distributed, then $ℙ\left[\theta \in C^{\mathrm{pt}}\right] \rightarrow 1-\alpha$ as $n \rightarrow \infty$.

**Proof.**
This motivates considering the broader situation where the sample and bootstrap t-ratios have the same asymptotic distribution but not necessarily normal. Thus assume that

$$
    \begin{gathered}
    T \underset{d}{\longrightarrow} \xi  \qquad (10.30)
    \end{gathered}
$$

$$
    \begin{gathered}
    T^{\ast} \underset{d^{\ast}}{\longrightarrow} \xi \qquad (10.31)
    \end{gathered}
$$

for some continuous distribution $\xi$. (10.31) implies that the quantiles of $T^{\ast}$ converge in probability to those of $\xi$, that is $q _ {\alpha}^{\ast} \xrightarrow[p]{ } q _ {\alpha}$ where $q _ {\alpha}$ is the $\alpha^{th}$ quantile of $\xi$. This and (10.30) imply

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pt}}\right] & =ℙ\left[\widehat{\theta}-s(\widehat{\theta}) q _ {1-\alpha / 2}^{\ast} \leq \theta \leq \widehat{\theta}-s(\widehat{\theta}) q _ {\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq T \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & \rightarrow ℙ\left[q _ {\alpha / 2} \leq \xi \leq q _ {1-\alpha / 2}\right] \cr
    & =1-\alpha .
    \end{aligned}
$$

Thus the percentile-t is asymptotically valid.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.14`): In addition to $T \xrightarrow{d} \xi$ and $T^\ast \xrightarrow{d^\ast} \xi$ with continuous CDF $F _ \xi(x) = ℙ(\xi \le x)$, assume: (i) $F _ \xi$ is **strictly increasing at $\xi _ {\alpha/2}$ and $\xi _ {1-\alpha/2}$** (van der Vaart (1998, Lemma 21.2)), (ii) $ℙ(s(\widehat{\theta}) \gt 0) \to 1$ (the bootstrap analogue $ℙ^\ast(s(\widehat{\theta}^\ast) \gt 0) \xrightarrow{p} 1$ is not needed once (10.31) is assumed), and (iii) $B = B _ n \to \infty$ if empirical quantiles over $B$ replications are used. Notice a major advantage of `Theorem 10.14` over `Theorem 10.13`: **$F _ \xi$ does NOT need to be symmetric around zero!** Indeed, by quantile consistency (van der Vaart (1998, Lemma 21.2) plus conditional DKW Massart (1990, Theorem 1) when $B _ n \to \infty$), $q _ {\alpha/2}^\ast \xrightarrow{p^\ast} \xi _ {\alpha/2}$ and $q _ {1-\alpha/2}^\ast \xrightarrow{p^\ast} \xi _ {1-\alpha/2}$; on the event $\lbrace s(\widehat{\theta}) \gt 0\rbrace$ (whose probability tends to ${1}$), $\theta \in C^{\mathrm{pt}} \iff \widehat{\theta} - s(\widehat{\theta})q _ {1-\alpha/2}^\ast \le \theta \le \widehat{\theta} - s(\widehat{\theta})q _ {\alpha/2}^\ast \iff q _ {\alpha/2}^\ast \le T \le q _ {1-\alpha/2}^\ast$, so ordinary Slutsky's theorem on $(T - q _ {\alpha/2}^\ast, T - q _ {1-\alpha/2}^\ast) \xrightarrow{d} (\xi - \xi _ {\alpha/2}, \xi - \xi _ {1-\alpha/2})$ and continuity of $F _ \xi$ give $ℙ(\theta \in C^{\mathrm{pt}}) \to ℙ(\xi _ {\alpha/2} \le \xi \le \xi _ {1-\alpha/2}) = F _ \xi(\xi _ {1-\alpha/2}) - F _ \xi(\xi _ {\alpha/2}) = (1 - \alpha/2) - \alpha/2 = 1 - \alpha$ for *any* continuous limit $\xi$ with strictly increasing quantiles.

**Note.** The argument is in the running text on working-copy lines 1072–1097. Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1099-1099; proof lines 1072-1097; manuscript p. 285.

**Note (references).** (1) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1190-L1275)

---

### Result (10.20 bootstrap quantile accuracy)

**Depends on:** Definition (10.19 bootstrap t-ratio), hansen_2022_probabilitystatistics :: Theorem 9.13

**Regime.** Smooth-function studentized statistic with the stated Cornish–Fisher expansion and consistently estimated coefficients.

**Delivers.** Bootstrap quantiles approximate the exact quantiles to order n⁻¹ in probability.

**Statement.**
This shows that the bootstrap quantiles $q _ {\alpha}^{\ast}$ of the studentized t-ratio are within $O _ {p}\left(n^{-1}\right)$ of the exact quantiles $q _ {\alpha}$.

**Proof.**
Theorem 9.13 of *Probability and Statistics for Economists* showed that the Cornish-Fisher expansion for the quantile $q _ {\alpha}$ of a t-ratio $T$ in the smooth function model takes the form

$$
    q _ {\alpha}=z _ {\alpha}+n^{-1 / 2} p _ {11}\left(z _ {\alpha}\right)+O\left(n^{-1}\right)
$$

where $p _ {11}(x)$ is an even polynomial of order 2 with coefficients depending on the moments up to order 8. The bootstrap quantile $q _ {\alpha}^{\ast}$ has a similar Cornish-Fisher expansion

$$
    q _ {\alpha}^{\ast}=z _ {\alpha}+n^{-1 / 2} p _ {11}^{\ast}\left(z _ {\alpha}\right)+O _ {p}\left(n^{-1}\right)
$$

where $p _ {11}^{\ast}(x)$ is the same as $p _ {11}(x)$ except that the population moments are replaced by the corresponding sample moments. Sample moments are estimated at the rate $n^{-1 / 2}$. Thus we can replace $p _ {11}^{\ast}$ with $p _ {11}$ without affecting the order of this expansion:

$$
    q _ {\alpha}^{\ast}=z _ {\alpha}+n^{-1 / 2} p _ {11}\left(z _ {\alpha}\right)+O _ {p}\left(n^{-1}\right)=q _ {\alpha}+O _ {p}\left(n^{-1}\right) .
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.20 bootstrap quantile accuracy)`): Note first the companion-book theorem numbering: Hansen (2022, printed Theorem 9.11 and Theorem 9.13 of *Probability and Statistics for Economists*) correspond in the knowledge base to `hansen_2022_probabilitystatistics :: Theorem 9.12` (studentized smooth-function Edgeworth expansion) and `hansen_2022_probabilitystatistics :: Theorem 9.14` (Cornish–Fisher quantile expansion). Rigorous validity of both the population expansion $q _ \alpha = z _ \alpha + n^{-1/2} p _ {11}(z _ \alpha) + O(n^{-1})$ and its conditional bootstrap counterpart $q _ \alpha^\ast = z _ \alpha + n^{-1/2} p _ {11}^\ast(z _ \alpha) + O _ p(n^{-1})$ (Hall (1992, Theorem 5.1 and Theorem 5.2)) requires in the smooth function model $\widehat{\theta} = g(\bar{h})$ ($k = 1$): (i) i.i.d. observations with $𝔼[\Vert h(Y _ 1)\Vert^{l}] \lt \infty$ for a sufficiently large $l$ (Hall leaves $l$ unspecified), (ii) $g \in C^3$ (or $C^4$) near $\mu = 𝔼[h(Y _ 1)]$ with asymptotic variance $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$, and (iii) **Cramér's non-lattice condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ on the stacked moment vector $\widetilde{h}(Y _ 1)$ entering $\widehat{\theta}$ and $s(\widehat{\theta})$! Even though $F _ n$ itself is discrete, Singh (1981, Theorem 1.1) and Hall (1992, Theorem 5.1) prove via characteristic-function smoothing and lattice separation that when the *population* law of $\widetilde{h}(Y _ 1)$ satisfies Cramér's condition, the discrete jumps of $G _ n^\ast(x) = ℙ^\ast(T^\ast \le x)$ are uniformly $o _ p(n^{-1/2})$ (in fact $O _ p(n^{-1}){}$), yielding $\sup _ {x \in ℝ} \vert G _ n^\ast(x) - \Phi(x) - n^{-1/2}\widehat{p} _ 1(x)\phi(x)\vert = o _ p(n^{-1/2})$ and hence $q _ \alpha^\ast = z _ \alpha + n^{-1/2}p _ {11}^\ast(z _ \alpha) + o _ p(n^{-1/2})$ where $p _ {11}^\ast(z _ \alpha) = -\widehat{p} _ 1(z _ \alpha)$ replaces population moments up to order ${3}$ by sample moments; since $p _ {11}^\ast - p _ {11} = O _ p(n^{-1/2})$ by the delta method, **asymptotic pivotality** (cancellation of the parameter-free leading normal quantile $z _ \alpha$) gives $q _ \alpha^\ast - q _ \alpha = n^{-1/2}(p _ {11}^\ast(z _ \alpha) - p _ {11}(z _ \alpha)) + o _ p(n^{-1/2}) = o _ p(n^{-1/2})$ (and $O _ p(n^{-1})$ under 8th moments). Dropping Cramér's condition falsifies this accuracy: for i.i.d. Bernoulli($p$) data (Singh (1981, Theorem 1.2)), lattice jumps of height $\asymp n^{-1/2}$ make $\limsup _ {n \to \infty} n^{1/2}\sup _ x \vert G _ n^\ast(x) - G _ n(x)\vert \gt 0$ a.s., leaving $q _ \alpha^\ast - q _ \alpha = O _ p(n^{-1/2})$.

**Note.** The argument is in the running text on working-copy lines 1109–1125. Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1127-1127; proof lines 1109-1125; manuscript p. 285.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Singh, Kesar (1981): “On the asymptotic accuracy of Efron’s bootstrap,” *The Annals of Statistics*, 9, 1187-1195. · [DOI 10.1214/aos/1176345636](https://doi.org/10.1214/aos/1176345636)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L2169-L2313). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions.

---

### Theorem 10.15

**Depends on:** Definition (10.19 percentile-t interval), Result (10.20 bootstrap quantile accuracy), hansen_2022_probabilitystatistics :: Theorem 9.11, hansen_2022_probabilitystatistics :: Theorem 9.12, hansen_2022_probabilitystatistics :: Theorem 9.13

**Regime.** i.i.d. smooth-function model and expansion conditions; inherited: Theorem 9.11 of the companion volume.

**Delivers.** Percentile-t coverage error of order n⁻¹.

**Statement.**
**Theorem 10.15** Under the assumptions of Theorem 9.11 of *Probability and Statistics for Economists*, $ℙ\left[\theta \in C^{\mathrm{pt}}\right]=1-\alpha+O\left(n^{-1}\right)$.

**Proof.**
Theorem 9.13 of *Probability and Statistics for Economists* showed that the Cornish-Fisher expansion for the quantile $q _ {\alpha}$ of a t-ratio $T$ in the smooth function model takes the form

$$
    q _ {\alpha}=z _ {\alpha}+n^{-1 / 2} p _ {11}\left(z _ {\alpha}\right)+O\left(n^{-1}\right)
$$

where $p _ {11}(x)$ is an even polynomial of order 2 with coefficients depending on the moments up to order 8. The bootstrap quantile $q _ {\alpha}^{\ast}$ has a similar Cornish-Fisher expansion

$$
    q _ {\alpha}^{\ast}=z _ {\alpha}+n^{-1 / 2} p _ {11}^{\ast}\left(z _ {\alpha}\right)+O _ {p}\left(n^{-1}\right)
$$

where $p _ {11}^{\ast}(x)$ is the same as $p _ {11}(x)$ except that the population moments are replaced by the corresponding sample moments. Sample moments are estimated at the rate $n^{-1 / 2}$. Thus we can replace $p _ {11}^{\ast}$ with $p _ {11}$ without affecting the order of this expansion:

$$
    q _ {\alpha}^{\ast}=z _ {\alpha}+n^{-1 / 2} p _ {11}\left(z _ {\alpha}\right)+O _ {p}\left(n^{-1}\right)=q _ {\alpha}+O _ {p}\left(n^{-1}\right) .
$$

This shows that the bootstrap quantiles $q _ {\alpha}^{\ast}$ of the studentized t-ratio are within $O _ {p}\left(n^{-1}\right)$ of the exact quantiles $q _ {\alpha}$.

By the Edgeworth expansion Delta method (Theorem 9.12 of *Probability and Statistics for Economists*), $T$ and $T+\left(q _ {\alpha}-q _ {\alpha}^{\ast}\right)=T+O _ {p}\left(n^{-1}\right)$ have the same Edgeworth expansion to order $O\left(n^{-1}\right)$. Thus

$$
    \begin{aligned}
    ℙ\left[T \leq q _ {\alpha}^{\ast}\right] & =ℙ\left[T+\left(q _ {\alpha}-q _ {\alpha}^{\ast}\right) \leq q _ {\alpha}\right] \cr
    & =ℙ\left[T \leq q _ {\alpha}\right]+O\left(n^{-1}\right) \cr
    & =\alpha+O\left(n^{-1}\right) .
    \end{aligned}
$$

Thus the coverage of the percentile-t interval is

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pt}}\right] & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq T \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[q _ {\alpha / 2} \leq T \leq q _ {1-\alpha / 2}\right]+O\left(n^{-1}\right) \cr
    & =1-\alpha+O\left(n^{-1}\right) .
    \end{aligned}
$$

This is an improved rate of convergence relative to the one-sided asymptotic confidence interval.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.15`): Map the companion-book citations in Hansen (2022, printed Theorem 9.11, Theorem 9.12, and Theorem 9.13 of *Probability and Statistics for Economists*) to `hansen_2022_probabilitystatistics :: Theorem 9.12`, `hansen_2022_probabilitystatistics :: Theorem 9.13`, and `hansen_2022_probabilitystatistics :: Theorem 9.14` respectively, and adjoin **Cramér's condition** $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(i t' \widetilde{h}(Y _ 1))]\vert \lt 1$ on the stacked moment vector $\widetilde{h}(Y _ 1)$ (entering both $\widehat{\theta} = g(\bar{h})$ and $\widehat{\Sigma}$) together with $V _ \theta = 𝑮'\Sigma 𝑮 \gt 0$, $g \in C^3$ near $\mu$, and $B = \infty$ (or $B _ n / n \to \infty$). Crucially, applying `hansen_2022_probabilitystatistics :: Theorem 9.13` (Edgeworth delta method at rate $a _ n = n^{1/2}$) to $ℙ(T - \Delta _ n \le q _ \alpha)$ with $\Delta _ n = q _ \alpha^\ast - q _ \alpha$ requires not merely $\Delta _ n = o _ p(n^{-1/2})$, but the **moderate-deviation tail bound $ℙ(\vert\Delta _ n\vert \gt n^{-1/2}\epsilon) = o(n^{-1/2})$ for every ${\epsilon \gt 0}$** (Hall (1992, Section 2.7))! Under $𝔼[\Vert h(Y _ 1)\Vert^{l}] \lt \infty$ for a sufficiently large $l$ (Hall leaves $l$ unspecified) and Cramér's condition, Hall (1992, Theorem 5.2) gives $ℙ(n^{1/2}\vert q _ \alpha^\ast - q _ \alpha\vert \gt \epsilon) = o(n^{-1/2})$, yielding $ℙ(T \le q _ \alpha^\ast) = ℙ(T \le q _ \alpha) + o(n^{-1/2}) = \alpha + o(n^{-1/2})$. Moreover, when $𝔼[\Vert h(Y _ 1)\Vert^{l}] \lt \infty$ for a sufficiently large $l$ and $g \in C^4$ near $\mu$, Hall (1992, Proposition 3.1 and eq. 3.40) sharpens $o(n^{-1/2})$ to the exact $O(n^{-1})$ expansion $ℙ(T \le q _ \alpha^\ast) = \alpha - n^{-1} a _ \alpha z _ \alpha \phi(z _ \alpha) + O(n^{-3/2})$ where $a _ \alpha = \lim _ {n \to \infty} \mathop{\mathrm{cov}}\nolimits(T, n^{1/2}(p _ {11}^\ast(z _ \alpha) - p _ {11}(z _ \alpha)))$ (for a scalar mean with skewness $\gamma$ and excess kurtosis $\kappa$, $a _ \alpha = \frac{1}{6}(\kappa - \frac{3}{2}\gamma^2)(2z _ \alpha^2 + 1)$, proving that one-sided $\text{percentile-}t$ error is genuinely $O(n^{-1})$ rather than $o(n^{-1}){}$).

**Note.** Section 10.20 derives the quantile and coverage expansions immediately before the theorem. The intermediate quantile comparison is also recorded separately. Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1151-1151; proof lines 1109-1149; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L2368-L2477). Proved: the coverage, given the Edgeworth expansions of the statistic and of its bootstrap version. Not proved: those expansions. Also: [`theorem_10_15`](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1866-L1931)

---

### Definition 10.3

**Depends on:** none

**Statement.**
**Definition 10.3** A confidence set $C$ for $\theta$ is $k^{t h}$-order accurate if

$$
    ℙ[\theta \in C]=1-\alpha+O\left(n^{-k / 2}\right) .
$$

**Note (addendum).** Mathematical completion: In Hall (1992, Section 3.4), an interval or test is called *first-order accurate* (or consistent) if its coverage/rejection probability error is $o(1)$ (typically $O(n^{-1/2})$ for one-sided and $O(n^{-1})$ for equal-tailed two-sided asymptotic normal intervals) and *second-order accurate* if its one-sided coverage error is $O(n^{-1})$ (hence $o(n^{-1/2}){}$), matching `Definition 10.3`.

**Note.** Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1155-1159; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

---

### Definition (10.20 asymptotic refinement)

**Depends on:** Definition 10.3, Definition (10.19 percentile-t interval)

**Statement.**
Examining our results we find that one-sided asymptotic confidence intervals are first-order accurate but percentile-t intervals are second-order accurate. When a bootstrap confidence interval (or test) achieves high-order accuracy than the analogous asymptotic interval (or test), we say that the bootstrap method achieves an **asymptotic refinement**. Here, we have shown that the percentile-t interval achieves an asymptotic refinement.

**Note (addendum).** Mathematical completion: Comparing coverage-error orders across interval constructions under smooth-function + Cramér regularity (Hall (1992, Section 3.5.5 and Section 3.6)) clarifies the final two sentences here: (i) **One-sided intervals:** conventional normal $C _ 1^{\mathrm{norm}}$ has error $O(n^{-1/2})$ whereas one-sided $\text{percentile-}t$ has error $O(n^{-1}) = o(n^{-1/2})$ (`Theorem 10.15`), an asymptotic refinement; (ii) **Equal-tailed two-sided intervals:** because the $n^{-1/2} p _ 1(z)\phi(z)$ skewness polynomial is *even* in $z$, the two tails $\pm z _ {1-\alpha/2}$ cancel at order $n^{-1/2}$ even for the plain normal interval $C _ 2^{\mathrm{norm}}$, giving coverage error $O(n^{-1})$, while in the equal-tailed two-sided $\text{percentile-}t$ interval $C^{\mathrm{pt}} = [\widehat{\theta} - s(\widehat{\theta})q _ {1-\alpha/2}^\ast, \widehat{\theta} - s(\widehat{\theta})q _ {\alpha/2}^\ast]$ the one-sided $O(n^{-1})$ covariance polynomial $-n^{-1} a _ {1-\alpha/2} z _ {1-\alpha/2}\phi(z _ {1-\alpha/2})$ is *odd* in $z$ and **doubles rather than cancels** (Hall (1992, eq. 3.42 and eq. 3.52)), leaving coverage error $1 - \alpha - 2 n^{-1} a _ {1-\alpha/2} z _ {1-\alpha/2}\phi(z _ {1-\alpha/2}) + O(n^{-2}) = O(n^{-1})$ (same order as $C _ 2^{\mathrm{norm}}$, so equal-tailed two-sided $C^{\mathrm{pt}}$ does *not* achieve an order-of-magnitude rate refinement over $C _ 2^{\mathrm{norm}}$!); (iii) **Symmetric two-sided $\text{percentile-}t$ interval:** $[\widehat{\theta} - s(\widehat{\theta})\bar{q} _ {1-\alpha}^\ast, \widehat{\theta} + s(\widehat{\theta})\bar{q} _ {1-\alpha}^\ast]$ (inverting $\vert T\vert \le \bar{q} _ {1-\alpha}^\ast$, `Theorem 10.17`) cancels both $n^{-1/2}$ and $n^{-3/2}$ by parity and matches the $n^{-1}$ polynomial to $O _ p(n^{-3/2})$, achieving coverage error $O(n^{-2}) = o(n^{-1})$—a genuine two-sided asymptotic refinement over $O(n^{-1})$.

**Note.** Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1161-1161; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

---

### Result (10.20 accuracy of nonstudentized intervals)

**Depends on:** Definition (10.7 normal-approximation bootstrap interval), Definition (10.8 percentile interval), Definition (10.17 bias-corrected percentile interval), Definition (10.20 asymptotic refinement)

**Regime.** Interval comparisons in the smooth-function expansion setting of Section 10.20.

**Delivers.** First-order accuracy without refinement for the three stated intervals.

**Statement.**
We do not go through the details, but normal-approximation bootstrap intervals, percentile bootstrap intervals, and bias-corrected percentile bootstrap intervals are all first-order accurate and do not achieve an asymptotic refinement.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.20 accuracy of nonstudentized intervals)`): Under the smooth-function + Cramér assumptions of `Theorem 10.15` (Hall (1992, Section 3.5.4, Section 3.5.6, and Section 3.10.4)), let $\sigma^2 = V _ \theta \gt 0$ and $\widehat{\sigma} = n^{1/2} s(\widehat{\theta})$. Whereas the studentized $t$-ratio $T = n^{1/2}(\widehat{\theta} - \theta)/\widehat{\sigma}$ has Edgeworth expansion $ℙ(T \le x) = \Phi(x) + n^{-1/2} q _ 1(x)\phi(x) + O(n^{-1})$, the unstudentized root $S = n^{1/2}(\widehat{\theta} - \theta)/\sigma$ has a *different* even degree-2 polynomial $p _ 1(x)$ ($ℙ(S \le x) = \Phi(x) + n^{-1/2} p _ 1(x)\phi(x) + O(n^{-1})$; for a scalar mean with skewness $\gamma$, $p _ 1(x) = -\frac{1}{6}\gamma(x^2 - 1)$ whereas $q _ 1(x) = +\frac{1}{6}\gamma(2x^2 + 1){}$). Conditional on $𝒳 _ n$, $S^\ast = n^{1/2}(\widehat{\theta}^\ast - \widehat{\theta})/\widehat{\sigma}$ mimics $S$ rather than $T$: $ℙ^\ast(S^\ast \le x) = \Phi(x) + n^{-1/2}\widehat{p} _ 1(x)\phi(x) + o _ p(n^{-1/2})$, so $q _ \beta^\ast(\widehat{\theta}^\ast) = \widehat{\theta} + n^{-1/2}\widehat{\sigma}[z _ \beta - n^{-1/2}\widehat{p} _ 1(z _ \beta) + o _ p(n^{-1/2})]$. For a nominal $(1 - \alpha)$ one-sided upper interval $(-\infty, U _ {1-\alpha}]$, writing $\theta \le \widehat{\theta} + n^{-1/2}\widehat{\sigma}\widehat{u} \iff T \ge -\widehat{u}$ and using $z _ {1-\alpha} = -z _ \alpha$ and $\widehat{p} _ 1(-z _ \alpha) = \widehat{p} _ 1(z _ \alpha)$ gives: (i) for $C^{\mathrm{nb}}$ ($\widehat{u} = z _ {1-\alpha}$), $ℙ(\theta \le U _ {1-\alpha}^{\mathrm{nb}}) = 1 - \alpha - n^{-1/2}q _ 1(z _ \alpha)\phi(z _ \alpha) + o(n^{-1/2})$ ($= 1 - \alpha - \frac{1}{6}n^{-1/2}\gamma(2z _ \alpha^2 + 1)\phi(z _ \alpha) + O(n^{-1})$ for a mean); (ii) for Efron's percentile $C^{\mathrm{pc}}$ ($\widehat{u} = z _ {1-\alpha} - n^{-1/2}\widehat{p} _ 1(z _ \alpha){}$), $ℙ(\theta \le q _ {1-\alpha}^\ast) = 1 - \alpha - n^{-1/2}[p _ 1(z _ \alpha) + q _ 1(z _ \alpha)]\phi(z _ \alpha) + o(n^{-1/2})$ ($= 1 - \alpha - \frac{1}{6}n^{-1/2}\gamma(z _ \alpha^2 + 2)\phi(z _ \alpha) + O(n^{-1})$ for a mean, while Hall's basic percentile $2\widehat{\theta} - q _ \alpha^\ast$ has error $-\frac{1}{2}n^{-1/2}\gamma z _ \alpha^2\phi(z _ \alpha){}$); and (iii) for Efron's BC interval $C^{\mathrm{bc}}$, since $p^\ast = ℙ^\ast(S^\ast \le 0) = \frac{1}{2} + n^{-1/2}\widehat{p} _ 1(0)\phi(0) + o _ p(n^{-1/2})$ gives $z _ 0^\ast = \Phi^{-1}(p^\ast) = n^{-1/2}\widehat{p} _ 1(0) + o _ p(n^{-1/2})$ and $z _ {x(1-\alpha)} = z _ {1-\alpha} + 2z _ 0^\ast$, we get $ℙ(\theta \le q _ {x(1-\alpha)}^\ast) = 1 - \alpha - n^{-1/2}[p _ 1(z _ \alpha) + q _ 1(z _ \alpha) - 2p _ 1(0)]\phi(z _ \alpha) + o(n^{-1/2})$ ($= 1 - \alpha - \frac{1}{6}n^{-1/2}\gamma z _ \alpha^2\phi(z _ \alpha) + O(n^{-1})$ for a mean, Hall (1992, eq. 3.95)). Thus all three one-sided intervals have $O(n^{-1/2})$ coverage error whenever ${\gamma \neq 0}$ and $z _ \alpha \neq 0$, whereas in equal-tailed two-sided intervals the even $n^{-1/2}$ polynomial cancels identically between $\pm z _ {1-\alpha/2}$, leaving $O(n^{-1})$ coverage error for all three.

**Note.** Section 10.20 Percentile-t Asymptotic Refinement. Source passage: Ch_10/Ch_10.md, lines 1165-1165; manuscript p. 286.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L1747-L1865). Proved: the result, given the Edgeworth expansions of the statistic and of its bootstrap version, and that the chance of a zero standard error vanishes faster than one over the square root of n. Not proved: those expansions.

---

[Previous part](part_04.md) · [Next part](part_06.md)
