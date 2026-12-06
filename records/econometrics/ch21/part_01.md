[Econometrics: records](../README.md) / [`ch21`](../ch21.md) / part 1 of 2

### Definition (21.2 sharp regression discontinuity design)

**Depends on:** none

**Statement.**
Take the potential outcomes framework. An individual is untreated if $D=0$ and is treated if $D=1$. The individual has outcome $Y _ {0}$ if untreated and $Y _ {1}$ if treated. The treatment effect for an individual is $\theta=Y _ {1}-Y _ {0}$, which is random. An observable covariate is $X$. The conditional **Average Treatment Effect (ATE)** for the subpopulation with $X=x$ is $\theta(x)=𝔼[\theta \mid X=x]$.

The sharp regression discontinuity design occurs when treatment is determined by a threshold function of $X$, e.g. $D=\mathbb{1}\lbrace X \geq c\rbrace$. In most applications the threshold $c$ is determined by policy or rule. The covariate $X$ which determines treatment is typically called the **running variable**. The threshold $c$ is often called the "cut-off".

**Note (addendum).** Mathematical completion: Well-posedness of the conditional ATE $\theta(x) = 𝔼[\theta \mid X = x]$ on a probability space $(\Omega, ℱ, ℙ)$ requires $(Y _ {0}, Y _ {1}, X)$ to be Borel measurable with $𝔼\vert Y _ {0}\vert \lt \infty$ and $𝔼\vert Y _ {1}\vert \lt \infty$, so $\theta = Y _ {1} - Y _ {0} \in L^{1}(ℙ)$, the observed outcome $Y = (1 - D)Y _ {0} + DY _ {1} = Y _ {0} + D\theta$ satisfies $𝔼\vert Y\vert \le 𝔼\vert Y _ {0}\vert + 𝔼\vert Y _ {1}\vert \lt \infty$, and a regular conditional expectation $x \mapsto \theta(x)$ exists $P _ {X}$-a.e. Deterministic threshold assignment $D = \mathbb{1}\lbrace X \ge c\rbrace$ forces the propensity score $p(x) = ℙ[D = 1 \mid X = x] = \mathbb{1}\lbrace x \ge c\rbrace \in \lbrace0, 1\rbrace$ to violate overlap ($0 \lt p(x) \lt 1$) everywhere on $ℝ$: for $x \lt c$ only $Y _ {0}$ is observed (leaving $m _ {1}(x)$ nonparametrically unidentified), and for $x \ge c$ only $Y _ {1}$ is observed (leaving $m _ {0}(x)$ nonparametrically unidentified), so nonparametric causal identification can occur only at the boundary threshold $x = c$ via one-sided limits (`Theorem 21.1`). Note also that $D = \mathbb{1}\lbrace X \ge c\rbrace$ and $D = \mathbb{1}\lbrace X \gt c\rbrace$ coincide $ℙ$-a.s. whenever $ℙ[X = c] = 0$, whereas if $P _ {X}(\lbrace c\rbrace) \gt 0$ the weak inequality assigns units at the atom $X = c$ to treatment.

**Note.** Section 21.2 Sharp Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 15-17; manuscript p. 746-747.

---

### Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Depends on:** Definition (21.2 sharp regression discontinuity design)

**Statement.**
Recall that $\theta$ is the random individual treatment effect and $\theta(x)=𝔼[\theta \mid X=x]$ is the conditional ATE. Set $\bar{\theta}=\theta(c)$, the conditional ATE for the subpopulation at the cut-off. This is the subpopulation affected at the margin by the decision to set the cut-off at $c$.

Let $m(x)=𝔼[Y \mid X=x], m _ {0}(x)=𝔼\left[Y _ {0} \mid X=x\right]$, and $m _ {1}(x)=𝔼\left[Y _ {1} \mid X=x\right]$. Note that $\theta(x)=m _ {1}(x)-$ $m _ {0}(x)$. Set $m(x+)=\lim _ {z \downarrow x} m(z)$ and $m(x-)=\lim _ {z \uparrow x} m(z)$.

**Note (addendum).** Mathematical completion: Under $𝔼\vert Y _ {0}\vert \lt \infty$ and $𝔼\vert Y _ {1}\vert \lt \infty$, the conditional expectations $m(X) = 𝔼[Y \mid X]$ and $m _ {d}(X) = 𝔼[Y _ {d} \mid X]$ ($d \in \lbrace0, 1\rbrace$) are defined measure-theoretically only up to $P _ {X}$-null sets. When $X$ has no atom at $c$ ($ℙ[X = c] = 0$), pointwise evaluation $\bar{\theta} = \theta(c) = m _ {1}(c) - m _ {0}(c)$ and the one-sided limits $m(c+) = \lim _ {z \downarrow c} m(z)$, $m(c-) = \lim _ {z \uparrow c} m(z)$ are invariant to $P _ {X}$-null modifications if and only if $c$ is a two-sided point of support of $P _ {X}$ in the sense that $ℙ[X \in (c - \delta, c)] \gt 0$ and $ℙ[X \in (c, c + \delta)] \gt 0$ for every ${\delta \gt 0}$ (for example, $X$ admits a Lebesgue density $f(x) \gt 0$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$ for some $\delta _ {0} \gt 0$), with $m _ {0}, m _ {1}$ denoting versions continuous at $c$ and $m$ denoting a version continuous on $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$.

**Note.** Section 21.3 Identification. Source passage: Ch_21/Ch_21.md, lines 32-32, 35-35; manuscript p. 747.

---

### Theorem 21.1

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Regime.** sharp RDD assignment D = 1{X >= c}; potential outcome CEFs m_0(x) and m_1(x) continuous at x = c; no sampling scheme stated (population identification)

**Delivers.** identification of the cut-off conditional ATE as the CEF jump m(c+) - m(c-)

**Statement.**
Theorem 21.1 Assume that treatment is assigned as $D=\mathbb{1}\lbrace X \geq c\rbrace$. Suppose that $m _ {0}(x)$ and $m _ {1}(x)$ are continuous at $x=c$. Then $\bar{\theta}=m(c+)-m(c-)$.

**Proof.**
A formal proof of Theorem 21.1 is simple. We can write the observed outcome as $Y=Y _ {0} \mathbb{1}\lbrace X\lt c\rbrace+$ $Y _ {1} \mathbb{1}\lbrace X \geq c\rbrace$. Taking expectations conditional on $X=x$ we find

$$
    m(x)=m _ {0}(x) \mathbb{1}\lbrace x\lt c\rbrace+m _ {1}(x) \mathbb{1}\lbrace x \geq c\rbrace . \qquad (21.1)
$$

Since $m _ {0}(x)$ and $m _ {1}(x)$ are continuous at $x=c$, we deduce $m(c+)=m _ {1}(c)$ and $m(c-)=m _ {0}(c)$. Thus $m(c+)-m(c-)=m _ {1}(c)-m _ {0}(c)=\theta(c)$, as claimed.

**Note (addendum).** Mathematical completion: Rigorous population identification is ensured by three implicit hypotheses (sufficient, not necessary: (ii) and (iii) may be replaced by $ℙ[X \in (c - \delta, c)] \gt 0$ and $ℙ[X \in (c, c + \delta)] \gt 0$ for every ${\delta \gt 0}$, under which every version $m$ that has one-sided limits at $c$ satisfies $m(c+) = m _ {1}(c)$ and $m(c-) = m _ {0}(c)$; for example, $X$ with atoms only at the points $c \pm 1/n$ violates (ii) yet identifies $\bar{\theta}$) in addition to $D = \mathbb{1}\lbrace X \ge c\rbrace$ and continuity of versions $m _ {0}, m _ {1}$ at $x = c$: (i) $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$ so $Y = Y _ {0}\mathbb{1}\lbrace X \lt c\rbrace + Y _ {1}\mathbb{1}\lbrace X \ge c\rbrace \in L^{1}(ℙ)$; (ii) two-sided local support positivity around $c$, namely there exists $\delta _ {0} \gt 0$ such that $P _ {X}(U) \gt 0$ for every nonempty open subset $U \subset (c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$ (sufficiently, $X$ has Lebesgue density $f(x) \gt 0$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0}){}$); and (iii) continuity of a version $m(x)$ of $𝔼[Y \mid X = x]$ on $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$ (counterexample if (ii) is dropped: when $X \sim \mathop{\mathrm{Uniform}}\nolimits[c, c + 1]$ so $ℙ[X \lt c] = 0$, any arbitrary Borel function on $(-\infty, c)$ is a valid version of $𝔼[Y \mid X = x]$, leaving $m(c-)$ and $\bar{\theta}$ unidentified despite smooth $m _ {0}, m _ {1}$). To prove `Theorem 21.1` measure-theoretically, since $\mathbb{1}\lbrace X \lt c\rbrace$ and $\mathbb{1}\lbrace X \ge c\rbrace$ are bounded $\sigma(X)$-measurable random variables, linearity and `Theorem 2.3` yield $𝔼[Y \mid X] = \mathbb{1}\lbrace X \lt c\rbrace 𝔼[Y _ {0} \mid X] + \mathbb{1}\lbrace X \ge c\rbrace 𝔼[Y _ {1} \mid X]$ $ℙ$-a.s., so $\widetilde{m}(x) := m _ {0}(x)\mathbb{1}\lbrace x \lt c\rbrace + m _ {1}(x)\mathbb{1}\lbrace x \ge c\rbrace$ satisfies $m(x) = \widetilde{m}(x)$ for $P _ {X}$-a.e. $x$. By (ii), $\lbrace x \in (c - \delta _ {0}, c) : m(x) = m _ {0}(x)\rbrace$ is dense in $(c - \delta _ {0}, c)$ and $\lbrace x \in (c, c + \delta _ {0}) : m(x) = m _ {1}(x)\rbrace$ is dense in $(c, c + \delta _ {0})$, so, for any sequence $y _ {k} \in (c - \delta _ {0}, c)$ with $y _ {k} \to c$, continuity of $m$ at each $y _ {k}$ and density yield points $x _ {k}$ of the first set with $\vert x _ {k} - y _ {k}\vert \lt 1/k$ and $\vert m(x _ {k}) - m(y _ {k})\vert \lt 1/k$, hence $x _ {k} \to c$ from the left, $m(y _ {k}) - m(x _ {k}) \to 0$ and $m(x _ {k}) = m _ {0}(x _ {k}) \to m _ {0}(c)$ by continuity of $m _ {0}$ at $c$; thus $m(c-)$ exists and equals $m _ {0}(c)$, and symmetrically $m(c+) = m _ {1}(c)$ via the second set. This gives $\lim _ {x \downarrow c} m(x) = \lim _ {x \downarrow c} m _ {1}(x) = m _ {1}(c)$ (using right-continuity of $m _ {1}$ at $c$, while left-continuity links $m _ {1}(c)$ to the counterfactual treated mean at $c-$) and $\lim _ {x \uparrow c} m(x) = \lim _ {x \uparrow c} m _ {0}(x) = m _ {0}(c)$, whence $m(c+) - m(c-) = m _ {1}(c) - m _ {0}(c) = \theta(c) = \bar{\theta}$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 1)). Analogously, in a sharp Regression Kink Design (RKD) where a continuous policy $B = b(X)$ is continuous at $c$ with slope kink $b'(c+) \ne b'(c-)$ in $Y = g(B, X, U)$, smoothness of $g$ and of the conditional law of $U \mid X = x$ across $c$ identifies the marginal causal effect $𝔼[\partial _ {b} g(b(c), c, U) \mid X = c] = \frac{m'(c+) - m'(c-)}{b'(c+) - b'(c-)}$ (Card, Lee, Pei, and Weber (2015, Proposition 1)), while in binary sharp RDD with $m _ {0}, m _ {1} \in C^{1}$, $m'(c+) - m'(c-) = \theta'(c)$.

**Note.** The proof is given in running text at the end of Section 21.3 following commentary on the theorem. Attributed to Hahn, Todd, and Van der Klaauw (2001). Section 21.3 Identification. Source passage: Ch_21/Ch_21.md, lines 39-39; proof lines 51-57; manuscript p. 747.

**Note (references).** (1) Card, David, David S. Lee, Zhuan Pei, and Andrea Weber (2015): “Inference on causal effects in a generalized regression kink design,” *Econometrica*, 83, 2453-2483. · [DOI 10.3982/ECTA11224](https://doi.org/10.3982/ECTA11224) (2) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L80-L110). Also: [`theorem_21_1`](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L61-L78)

---

### Definition (21.4 local linear sharp RDD estimator)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition 19.1

**Statement.**
To describe the estimator set

$$
    Z _ {i}(x)=\binom{1}{X _ {i}-x} .
$$

Let $K(u)$ be a kernel function and $h$ a bandwidth. The LL coefficient estimator for $x\lt c$ is

$$
    \widehat{\beta} _ {0}(x)=\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)
$$

and for $x \geq c$ is

$$
    \widehat{\beta} _ {1}(x)=\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right) .
$$

The estimator of the CEF is the first element of the coefficient vectors

$$
    \widehat{m}(x)=\left[\widehat{\beta} _ {0}(x)\right] _ {1} \mathbb{1}\lbrace x\lt c\rbrace+\left[\widehat{\beta} _ {1}(x)\right] _ {1} \mathbb{1}\lbrace x \geq c\rbrace .
$$

The estimator of $\bar{\theta}$ is the difference at $x=c$

$$
    \widehat{\theta}=\left[\widehat{\beta} _ {1}(c)\right] _ {1}-\left[\widehat{\beta} _ {0}(c)\right] _ {1}=\widehat{m}(c+)-\widehat{m}(c-) . \qquad (21.2)
$$

**Note (addendum).** Mathematical completion: Fix $h \gt 0$ and a nonnegative kernel $K \ge 0$ (`Definition 19.1`). Writing $w _ {0i}(x) := K((X _ {i} - x)/h)\mathbb{1}\lbrace X _ {i} \lt c\rbrace \ge 0$ and $𝑴 _ {0}(x) := \sum _ {i=1}^{n} w _ {0i}(x)Z _ {i}(x)Z _ {i}(x)^{\prime}$, Lagrange's identity yields $\det 𝑴 _ {0}(x) = \bigl(\sum _ {i=1}^{n} w _ {0i}(x)\bigr)\bigl(\sum _ {i=1}^{n} w _ {0i}(x)(X _ {i} - x)^{2}\bigr) - \bigl(\sum _ {i=1}^{n} w _ {0i}(x)(X _ {i} - x)\bigr)^{2} = \frac{1}{2}\sum _ {i=1}^{n}\sum _ {j=1}^{n} w _ {0i}(x)w _ {0j}(x)(X _ {i} - X _ {j})^{2}$, so $𝑴 _ {0}(x)$ (and analogously $𝑴 _ {1}(x)$ on $\lbrace X _ {i} \ge c\rbrace$) is symmetric positive definite and invertible if and only if at least two observations on that side of $c$ receive strictly positive kernel weight at distinct values $X _ {i} \ne X _ {j}$ (an event of probability tending to ${1}$ at $x = c$ whenever $f(c-), f(c+) \gt 0$, $h \to 0$, and $nh \to \infty$). Whenever $\det 𝑴 _ {1}(c) \gt 0$ and $\det 𝑴 _ {0}(c) \gt 0$, the effective linear-smoother weights $\ell _ {1i}(c) := e _ {1}^{\prime}𝑴 _ {1}(c)^{-1}Z _ {i}(c)K((X _ {i} - c)/h)\mathbb{1}\lbrace X _ {i} \ge c\rbrace$ in $\widehat{m}(c+) = \sum _ {i=1}^{n}\ell _ {1i}(c)Y _ {i}$ satisfy the exact finite-sample moment identities $\sum _ {i=1}^{n}\ell _ {1i}(c) = 1$ and $\sum _ {i=1}^{n}\ell _ {1i}(c)(X _ {i} - c) = 0$ (and likewise on $\lbrace X _ {i} \lt c\rbrace$; Ruppert and Wand (1994, Eq. 2.2)), reproducing affine functions on each side of $c$ without $O(h)$ boundary bias, while the second coordinate difference $[\widehat{\beta} _ {1}(c)] _ {2} - [\widehat{\beta} _ {0}(c)] _ {2} = \widehat{m}^{\prime}(c+) - \widehat{m}^{\prime}(c-)$ estimates the slope discontinuity for Regression Kink Designs.

**Note.** Section 21.4 Estimation. Source passage: Ch_21/Ch_21.md, lines 68-96; manuscript p. 749.

**Note (references).** (1) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

---

### Result (21.5 asymptotic bias and variance of sharp RDD estimator)

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Theorem 19.6, Theorem 19.9

**Regime.** standard local linear boundary regularity conditions (inherited: Theorem 19.6, Theorem 19.9)

**Delivers.** asymptotic normality and leading asymptotic bias and variance of the local linear sharp RDD estimator

**Statement.**
As described in Theorems 19.6 and 19.9, the LL estimator $\widehat{m}(x)$ is asymptotically normal under standard regularity conditions. This extends to the RDD estimator $\widehat{\theta}$. It has asymptotic bias

$$
    \mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]=\frac{h^{2} \sigma _ {K^{\ast}}^{2}}{2}\left(m^{\prime \prime}(c+)-m^{\prime \prime}(c-)\right)
$$

and variance

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\theta}]=\frac{R _ {K}^{\ast}}{n h}\left(\frac{\sigma^{2}(c+)}{f(c+)}+\frac{\sigma^{2}(c-)}{f(c-)}\right) .
$$

**Proof.** Not proved in source. Stated as an extension of Theorems 19.6 and 19.9.

**Note (addendum).** Mathematical completion (omitted proof of one-sided local linear bias, variance, and asymptotic normality): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $Y _ {i} = m(X _ {i}) + e _ {i}$, $𝔼[e _ {i} \mid X _ {i}] = 0$, $\sigma^{2}(x) = 𝔼[e _ {i}^{2} \mid X _ {i} = x]$; for some $\delta _ {0} \gt 0$, on both $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$, $X$ admits a density $f \in C^{1}$ with finite limits $f(c-), f(c+) \in (0, \infty)$ and $f^{\prime}(c\pm)$, $m \in C^{2}$ with finite limits $m(c\pm), m^{\prime}(c\pm), m^{\prime\prime}(c\pm)$, $\sigma^{2}$ is continuous with finite limits $\sigma^{2}(c\pm) \gt 0$, and $\sup _ {0 \lt \vert x - c\vert \lt \delta _ {0}}𝔼[\vert e _ {i}\vert^{r} \mid X _ {i} = x] \le \bar{\sigma} \lt \infty$ for some $r \gt 2$; $K$ satisfies `Definition 19.1` (`hansen_2022_probabilitystatistics :: Definition 17.1`) with compact support $[-a, a]$, and $h = h _ {n} \gt 0$ satisfies $h \to 0$, $nh \to \infty$, and $n h^{5} = O(1)$ (if $f(c+) = 0$, e.g. $f(x) \propto \vert x - c\vert$, the local sample count in $[c, c + a h]$ drops from $O _ {p}(n h)$ to $O _ {p}(n h^{2})$ and the $(n h)^{-1}$ variance rate fails). Set $𝑨 _ {h} := \mathop{\mathrm{diag}}\nolimits(1, h)$ and $\widetilde{Z} _ {ni} := (1, (X _ {i} - c)/h)^{\prime}$ so $Z _ {i}(c) = 𝑨 _ {h}\widetilde{Z} _ {ni}$. (1) *Elimination of* $O(h)$ *boundary bias*: On $\lbrace X _ {i} \ge c\rbrace$, substituting $u = (v - c)/h \ge 0$ gives $𝔼[h^{-1}K(\frac{X _ {i}-c}{h})(\frac{X _ {i}-c}{h})^{j}\mathbb{1}\lbrace X _ {i} \ge c\rbrace] = \int _ {0}^{\infty} u^{j}K(u)f(c + hu)\thinspace du = f(c+)\nu _ {j} + o(1)$ with variance $O((nh)^{-1}) \to 0$, so $\widehat{𝑵} _ {1} := (nh)^{-1}\sum _ {i=1}^{n} K _ {i}\widetilde{Z} _ {ni}\widetilde{Z} _ {ni}^{\prime}\mathbb{1}\lbrace X _ {i} \ge c\rbrace \xrightarrow{p} f(c+)𝑵 _ {+}$ where $𝑵 _ {+} := \bigl(\substack{\nu _ {0}\cr \nu _ {1}}\mkern4mu \substack{\nu _ {1}\cr \nu _ {2}}\bigr)$ has $\det 𝑵 _ {+} = \nu _ {0}\nu _ {2} - \nu _ {1}^{2} \gt 0$. By Taylor's theorem on $[c, c + a h]$, $m(X _ {i}) = Z _ {i}(c)^{\prime}(m(c+), m^{\prime}(c+))^{\prime} + \frac{1}{2}m^{\prime\prime}(c+)(X _ {i} - c)^{2} + R _ {1i}$ with $\max _ {X _ {i} \in [c, c+ah]}\vert R _ {1i}\vert = o(h^{2})$. Weighted least squares annihilates the affine term $\text{identically—}e _ {1}^{\prime}(\sum _ {X _ {i} \ge c} K _ {i}Z _ {i}(c)Z _ {i}(c)^{\prime})^{-1}\sum _ {X _ {i} \ge c} K _ {i}Z _ {i}(c)Z _ {i}(c)^{\prime}(m(c+), m^{\prime}(c+))^{\prime} = m(c+)$—removing the $O(h)$ slope bias $\pm hm^{\prime}(c\pm)\mu _ {K}$ suffered by Nadaraya–Watson (`Theorem 19.5`). Thus $𝔼[\widehat{m}(c+) \mid 𝑿] - m(c+) = \frac{h^{2}}{2}m^{\prime\prime}(c+)e _ {1}^{\prime}\widehat{𝑵} _ {1}^{-1}(nh)^{-1}\sum _ {i=1}^{n} K _ {i}\widetilde{Z} _ {ni}(\frac{X _ {i}-c}{h})^{2}\mathbb{1}\lbrace X _ {i} \ge c\rbrace + o _ {p}(h^{2}) = \frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2}m^{\prime\prime}(c+) + o _ {p}(h^{2})$, where $K^{\ast}(u) = e _ {1}^{\prime}𝑵 _ {+}^{-1}(1, u)^{\prime}K(u) = \frac{\nu _ {2} - \nu _ {1}u}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}}K(u)$ and $\sigma _ {K^{\ast}}^{2} = \int _ {0}^{\infty} u^{2}K^{\ast}(u)\thinspace du = \frac{\nu _ {2}^{2} - \nu _ {1}\nu _ {3}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}}$ (`Definition (19.10 boundary projected kernel and moments)`; Ruppert and Wand (1994, Theorem 2.2 and Remark 3); note $\sigma _ {K^{\ast}}^{2} \lt 0$ because $\nu _ {2}^{2} = (\int _ {0}^{\infty}u^{1/2}u^{3/2}K(u)\thinspace du)^{2} \lt \nu _ {1}\nu _ {3}$ by Cauchy-Schwarz (strict since $K$ is not a point mass) while $\nu _ {0}\nu _ {2} - \nu _ {1}^{2} \gt 0$, e.g. $(\sigma _ {K^{\ast}}^{2}, R _ {K}^{\ast}) = (-3/5, 4\sqrt{6}/5)$ for normalized Triangular or $(-1/10, 24/5)$ on $[-1, 1]$, and $(-1/2, 4/\sqrt{3})$ for normalized Rectangular or $(-1/6, 4)$ on $[-1, 1]$). On $\lbrace X _ {i} \lt c\rbrace$, setting $u = -w$ ($w \gt 0$) and $K(-w) = K(w)$ gives $\widehat{𝑵} _ {0} \xrightarrow{p} f(c-)𝑺𝑵 _ {+}𝑺$ with $𝑺 := \mathop{\mathrm{diag}}\nolimits(1, -1)$ and quadratic moment limit $f(c-)𝑺(\nu _ {2}, \nu _ {3})^{\prime}$; since $e _ {1}^{\prime}𝑺 = e _ {1}^{\prime}$ and $𝑺^{-1} = 𝑺$, $𝔼[\widehat{m}(c-) \mid 𝑿] - m(c-) = +\frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2}m^{\prime\prime}(c-) + o _ {p}(h^{2})$ carries the same sign, yielding $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] = \frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2}(m^{\prime\prime}(c+) - m^{\prime\prime}(c-))$. (2) *Variance and CLT*: Under $n h^{5} = O(1)$, $\sqrt{nh}(\widehat{\theta} - \bar{\theta} - \mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]) = n^{-1/2}\sum _ {i=1}^{n}\psi _ {ni} + o _ {p}(1)$ with i.i.d. mean-zero $\psi _ {ni} := h^{-1/2}\bigl[f(c+)^{-1}K^{\ast}(\frac{X _ {i}-c}{h})\mathbb{1}\lbrace X _ {i} \ge c\rbrace - f(c-)^{-1}K^{\ast}(-\frac{X _ {i}-c}{h})\mathbb{1}\lbrace X _ {i} \lt c\rbrace\bigr]e _ {i}$. Because $\mathbb{1}\lbrace X _ {i} \ge c\rbrace\mathbb{1}\lbrace X _ {i} \lt c\rbrace = 0$, the two boundary terms are orthogonal and $\mathop{\mathrm{var}}\nolimits(\psi _ {ni}) = R _ {K}^{\ast}\bigl(\frac{\sigma^{2}(c+)}{f(c+)} + \frac{\sigma^{2}(c-)}{f(c-)}\bigr) + o(1)$ with $R _ {K}^{\ast} = \int _ {0}^{\infty} K^{\ast}(u)^{2}\thinspace du$. Boundedness of $K^{\ast}$ on $[0, a]$ and $𝔼[\vert e _ {i}\vert^{r} \mid X _ {i} = x] \le \bar{\sigma}$ imply $\sum _ {i=1}^{n}𝔼\vert\psi _ {ni}/\sqrt{n}\vert^{r} = O((nh)^{-(r-2)/2}) \to 0$, so `Theorem 6.4` (`Theorem 19.9`) yields $\sqrt{nh}(\widehat{\theta} - \bar{\theta} - \mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]) \xrightarrow{d} \mathrm{N}\bigl(0, R _ {K}^{\ast}(\frac{\sigma^{2}(c+)}{f(c+)} + \frac{\sigma^{2}(c-)}{f(c-)})\bigr)$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 3)). Crucially, at an AMSE-optimal bandwidth $h = \kappa n^{-1/5}$, $\sqrt{nh}\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] \to \frac{\kappa^{5/2}\sigma _ {K^{\ast}}^{2}}{2}(m^{\prime\prime}(c+) - m^{\prime\prime}(c-))$, which is nonzero whenever $m^{\prime\prime}(c+) \ne m^{\prime\prime}(c-)$; valid confidence-interval coverage therefore requires either undersmoothing ($nh^{5} \to 0$, `Theorem 19.10`) or local-quadratic robust bias correction (Calonico, Cattaneo, and Titiunik (2014, Theorem 1)).

**Note.** Here $\sigma^{2}(x)=\mathop{\mathrm{var}}\nolimits[Y \mid X=x]$ and $f(x)$ is the density of $X$, with boundary kernel constants $\sigma _ {K^{\ast}}^{2}$ and $R _ {K}^{\ast}$ defined in Section 19.10. Section 21.5 Inference. Source passage: Ch_21/Ch_21.md, lines 108-118; manuscript p. 750.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, and Rocío Titiunik (2014): “Robust nonparametric confidence intervals for regression-discontinuity designs,” *Econometrica*, 82, 2295-2326. · [DOI 10.3982/ecta11757](https://doi.org/10.3982/ecta11757) (2) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch21/SharpRDD.lean#L154-L517)

---

### Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)

**Depends on:** Definition (21.4 local linear sharp RDD estimator)

**Statement.**
The asymptotic variance can be estimated by the sum of the asymptotic variance estimators of the two boundary regression estimators as described in Section 19.16. Let $\widetilde{e} _ {i}$ be the leave-one-out prediction error and set

$$
    \begin{aligned}
    & Z _ {i}=\binom{1}{X _ {i}-c} \cr
    & K _ {i}=K\left(\frac{X _ {i}-c}{h}\right) .
    \end{aligned}
$$

The covariance matrix estimators are

$$
    \begin{aligned}
    & \widehat{𝑽} _ {0}=\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu K _ {i}^{2} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)^{-1} \cr
    & \widehat{𝑽} _ {1}=\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu K _ {i}^{2} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)^{-1} .
    \end{aligned}
$$

The asymptotic variance estimator for $\widehat{\theta}$ is the sum of the first diagonal element from these two covariance matrix estimators, $\left[\widehat{𝑽} _ {0}\right] _ {11}+\left[\widehat{𝑽} _ {0}\right] _ {11}$. The standard error for $\widehat{\theta}$ is the square root of the variance estimator.

**Note (printed slip).** The formula for the asymptotic variance estimator prints $\left[\widehat{𝑽} _ {0}\right] _ {11}+\left[\widehat{𝑽} _ {0}\right] _ {11}$; read $\left[\widehat{𝑽} _ {0}\right] _ {11}+\left[\widehat{𝑽} _ {1}\right] _ {11}$, summing the first diagonal elements of $\widehat{𝑽} _ {0}$ and $\widehat{𝑽} _ {1}$.

**Note (addendum).** Mathematical completion: Because $m(x)$ has a jump discontinuity at $x = c$, the leave-one-out prediction error $\widetilde{e} _ {i} = Y _ {i} - \widetilde{m} _ {-i}(X _ {i})$ must be computed strictly within observation $i$'s own treatment regime—fitting $\widetilde{m} _ {-i}(X _ {i})$ using only $\lbrace j \ne i : X _ {j} \lt c\rbrace$ when $X _ {i} \lt c$ and only $\lbrace j \ne i : X _ {j} \ge c\rbrace$ when $X _ {i} \ge c$—otherwise smoothing across $c$ contaminates $\widetilde{e} _ {i}^{2}$ by $O(\bar{\theta}^{2}) = O(1)$ near the cut-off. Well-posedness requires invertible one-sided Gram matrices at $c$ and at least two neighboring same-side observations $j \ne i$ within bandwidth $h$ of each $X _ {i}$ having $K _ {i} \gt 0$ (in sparse local windows, in-sample one-sided LL residuals $Y _ {i} - \widehat{\beta} _ {d}(c)^{\prime}Z _ {i}$ or nearest-neighbor residuals avoid singular leave-one-out fits; Calonico, Cattaneo, and Titiunik (2014, Section 2.4)). Whenever defined, $\widehat{𝑽} _ {0} \ge 0$ and $\widehat{𝑽} _ {1} \ge 0$ are symmetric positive semidefinite sums of outer products, $\lbrace X _ {i} \lt c\rbrace \cap \lbrace X _ {i} \ge c\rbrace = \emptyset$ makes $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {0}(c), \widehat{\beta} _ {1}(c) \mid 𝑿) = 0$ under independent sampling, and under the hypotheses of `Result (21.5 asymptotic bias and variance of sharp RDD estimator)` with $\sup _ {0 \lt \vert x - c\vert \lt \delta _ {0}}𝔼[e _ {i}^{4} \mid X _ {i} = x] \lt \infty$, $nh([\widehat{𝑽} _ {0}] _ {11} + [\widehat{𝑽} _ {1}] _ {11}) \xrightarrow{p} R _ {K}^{\ast}\bigl(\frac{\sigma^{2}(c-)}{f(c-)} + \frac{\sigma^{2}(c+)}{f(c+)}\bigr)$.

**Note.** Section 21.5 Inference. Source passage: Ch_21/Ch_21.md, lines 120-138; manuscript p. 750-751.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, and Rocío Titiunik (2014): “Robust nonparametric confidence intervals for regression-discontinuity designs,” *Econometrica*, 82, 2295-2326. · [DOI 10.3982/ecta11757](https://doi.org/10.3982/ecta11757)

---

[Next part](part_02.md)
