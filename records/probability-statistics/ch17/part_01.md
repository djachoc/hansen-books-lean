[Probability and Statistics: records](../README.md) / [`ch17`](../ch17.md) / part 1 of 3

### Definition (17.1 nonparametric density)

**Depends on:** none

**Statement.**
Sometimes it is useful to estimate the density function of a continuously-distributed variable. As a general rule, density functions can take any shape. This means that density functions are inherently **nonparametric**, which means that the density function cannot be described by a finite set of parameters.

**Note.** Section 17.1 Introduction. Source passage: Ch_17/Ch_17.md, lines 7-7; manuscript p. 336.

---

### Condition (17.1 density estimation setting)

**Depends on:** none

**Regime.** Independent observations of a real-valued random variable with continuous density, evaluated in the interior of its support.

**Statement.**
In this chapter we focus on univariate density estimation. The setting is a real-valued random variable $X$ for which we have $n$ independent observations. The maintained assumption is that $X$ has a continuous density $f(x)$. The goal is to estimate $f(x)$ either at a single point $x$ or at a set of points in the interior of the support of $X$. For purposes of presentation we focus on estimation at a single point $x$.

**Note (addendum).** Mathematical completion: Unlike parametric density estimation inside a finite-dimensional family $\lbrace f(\cdot \mid \theta) : \theta \in \Theta \subseteq ℝ^k\rbrace$, nonparametric density estimation works over an infinite-dimensional subset of the Lebesgue density cone $𝒫 _ {\mathrm{ac}} := \lbrace f \in L^1(ℝ) : f \ge 0 \text{ a.e.},\thinspace \int _ {-\infty}^\infty f(v)\thinspace dv = 1\rbrace$ (`Definition 2.8` and `Definition (11.1 nonparametric distribution)`; cf. `hansen_2022_econometrics :: Definition (19.1 nonparametric regression model)` and `hansen_2022_econometrics :: Definition (20.1 series least squares estimator)`). Although the text states only $\text{"}n$ independent observations\", all expectation, variance, IMSE, and central limit results from Section 17.4 onward require $X _ 1, \dots, X _ n$ ($n \ge 1$) to be independent and identically distributed (i.i.d.) on a probability space $(\Omega, ℱ, ℙ)$ (`Definition 6.2`) with common Borel probability law $dℙ _ X(v) = f(v)\thinspace dv$. Requiring $f$ to be continuous on all of $ℝ$ excludes densities with boundary jumps on bounded support (such as the uniform density on $[0, 1]$ in `Exercise 17.3`); accordingly, the pointwise results (`Theorem 17.1`, `Theorem 17.2`, `Theorem 17.6`, `Theorem 17.7`, and `Theorem 17.8`) only require continuity of $f$ (or $f''$) on an open neighborhood $𝒩$ of an interior point $x$ of $\mathop{\mathrm{supp}}\nolimits(f) := \overline{\lbrace v \in ℝ : f(v) \gt 0\rbrace}$. At a boundary point of compact support, by contrast, a symmetric kernel integrates over only half its support inside $\mathop{\mathrm{supp}}\nolimits(f)$ and incurs $O(1)$ bias (converging to $\frac{1}{2}f(x+)$ at a jump discontinuity and $O(h)$ bias if $f$ vanishes continuously at the boundary; compare the local-constant vs. local-linear boundary analysis in `hansen_2022_econometrics :: Theorem 19.5` and `hansen_2022_econometrics :: Theorem 19.6`, and regression-discontinuity manipulation testing via boundary density jumps in `hansen_2022_econometrics :: Definition (21.9 McCrary density discontinuity test)`).

**Note.** Section 17.1 Introduction. Source passage: Ch_17/Ch_17.md, lines 12-12; manuscript p. 336.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (17.2 histogram density estimator)

**Depends on:** Condition (17.1 density estimation setting)

**Statement.**
A simple and familiar density estimator is a histogram. We divide the range of $f(x)$ into $B$ bins of width $w$ and then count the number of observations $n _ {j}$ in each bin. The histogram estimator of $f(x)$ for $x$ in the $j^{t h}$ bin is

$$
    \widehat{f}(x)=\frac{n _ {j}}{n w} . \qquad (17.1)
$$

The histogram is the plot of these heights, displayed as rectangles. The scaling is set so that the sum of the area of the rectangles is $\sum _ {j=1}^{B} w n _ {j} / n w=1$, and therefore the histogram estimator is a valid density.

**Note (printed slip).** The statement writes “range of f(x)” for the domain partitioned into bins; the bins in (17.1) and Figure 17.1 are intervals of x.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$, bin width $w \gt 0$, a pairwise-disjoint Borel-measurable partition $\lbrace I _ 1, \dots, I _ B\rbrace$ of intervals of equal length $\vert I _ j\vert = w$ (such as $I _ j = [x _ 0 + (j-1)w, x _ 0 + j w)$ for $j = 1, \dots, B$) with bin counts $n _ j = \sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in I _ j\rbrace$, and $\widehat{f}(x) := 0$ for $x \notin \bigcup _ {j=1}^B I _ j$ (cf. the regression counterpart `hansen_2022_econometrics :: Definition (19.2 binned means estimator)`). Under this extension to $ℝ$, $\widehat{f}(x) \ge 0$ everywhere and $\int _ {-\infty}^\infty \widehat{f}(x)\thinspace dx = \sum _ {j=1}^B w \frac{n _ j}{nw} = \frac{1}{n}\sum _ {j=1}^B n _ j$, which equals ${1}$ if and only if all $n$ observations fall inside $\bigcup _ {j=1}^B I _ j$ ($\sum _ {j=1}^B n _ j = n$, or a countable partition $\lbrace I _ j\rbrace _ {j \in ℤ}$ of $ℝ$ is used); if any observation lies outside $\bigcup _ {j=1}^B I _ j$, then $\int _ {-\infty}^\infty \widehat{f}(x)\thinspace dx \lt 1$. Under i.i.d. sampling with density $f$, $n _ j \sim \mathop{\mathrm{Binomial}}\nolimits(n, p _ j)$ where $p _ j = \int _ {I _ j} f(v)\thinspace dv$, so for $x \in I _ j$ the exact finite-sample mean and variance are $𝔼[\widehat{f}(x)] = \frac{p _ j}{w}$ and $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] = \frac{p _ j(1 - p _ j)}{n w^2}$.

**Note.** Section 17.2 Histogram Density Estimation. Source passage: Ch_17/Ch_17.md, lines 18-24; manuscript p. 336.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (17.3 kernel density estimator)

**Depends on:** Condition (17.1 density estimation setting), Definition 17.1, Definition 17.3

**Statement.**
These considerations give rise to what is called the **kernel density estimator** of $f(x)$ :

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

where $K(u)$ is a weighting function known as a **kernel function** and $h\gt0$ is a scalar known as a **bandwidth**. The estimator (17.2) is the sample average of the "kernel smooths" $h^{-1} K\left(\frac{X _ {i}-x}{h}\right)$. The estimator (17.2) was first proposed by Rosenblatt (1956) and Parzen (1962), and is often called the Rosenblatt or Rosenblatt-Parzen kernel density estimator.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$, $h \gt 0$, and Borel measurability of $K : ℝ \to ℝ$, ensuring that $(x, \omega) \mapsto \widehat{f}(x)(\omega)$ is jointly $ℬ(ℝ) \otimes ℱ$-measurable (Bass (2024, Theorem 11.3)). Historically, Rosenblatt (1956) introduced the centered moving-window difference quotient $\frac{F _ n(x + h) - F _ n(x - h)}{2h}$ of the empirical distribution function $F _ n(t) = n^{-1}\sum _ {i=1}^n \mathbb{1}\lbrace X _ i \le t\rbrace$ (`Definition (11.12 empirical distribution function)`), which Parzen (1962) generalized to arbitrary kernel weights in (17.2) (see also Li and Racine (2007, Theorem 1.1) and Tsybakov (2009, Section 1.2)). Note the sign convention inside (17.2): writing $K((X _ i - x)/h)$ rather than $K((x - X _ i)/h)$ expresses $\widehat{f}$ as the measure convolution $(\widetilde{K} _ h \ast ℙ _ n)(x) = \int _ {-\infty}^\infty \widetilde{K} _ h(x - v)\thinspace dℙ _ n(v)$ of the empirical measure $ℙ _ n = n^{-1}\sum _ {i=1}^n \delta _ {X _ i}$ with the reflected rescaled kernel $\widetilde{K} _ h(v) := h^{-1}K(-v/h)$; under symmetry $K(u) = K(-u)$ (item 2 of `Definition 17.1`), $\widetilde{K} _ h = K _ h$ and both conventions coincide identically. In companion nonparametric regression, $\widehat{f}(x)$ in (17.2) also serves directly as the random denominator of the Nadaraya–Watson kernel regression estimator in `hansen_2022_econometrics :: Definition (19.3 Nadaraya-Watson estimator)` (and Tsybakov (2009, Definition 1.7)).

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 39-45; manuscript p. 337.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472) (5) Rosenblatt, Murrey (1956): “Remarks on some non-parametric estimates of a density function,” *Annals of Mathematical Statistics*, 27, 832-837. · [DOI 10.1214/aoms/1177728190](https://doi.org/10.1214/aoms/1177728190) (6) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Definition 17.1

**Depends on:** none

**Statement.**
**Definition 17.1** A (second-order) **kernel function** $K(u)$ satisfies

1. $0 \leq K(u) \leq \bar{K}\lt\infty$,
2. $K(u)=K(-u)$,

3. $\int _ {-\infty}^{\infty} K(u) d u=1$,
4. $\int _ {-\infty}^{\infty}\vert u\vert^{r} K(u) d u\lt\infty$ for all positive integers $r$.

**Note (printed slip).** The paragraph after the definition refers to “Assumption 17.1.4”. It discusses item 4 of this definition.

**Note (addendum).** Mathematical completion: Implicitly $K : ℝ \to ℝ$ is assumed Borel measurable (cf. companion `hansen_2022_econometrics :: Definition 19.1`). Items 1 and 3 imply $K \in L^p(ℝ)$ for every $p \in [1, \infty]$ (Bass (2024, Proposition 15.1)) since $\int _ {-\infty}^\infty K(u)^p\thinspace du \le \bar{K}^{p-1}\int _ {-\infty}^\infty K(u)\thinspace du = \bar{K}^{p-1} \lt \infty$ (in particular $R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du \le \bar{K} \lt \infty$ and $\int _ {-\infty}^\infty \vert K(u)\vert^{2+\delta}\thinspace du \lt \infty$ for all ${\delta \gt 0}$). Symmetry (item 2) together with absolute moment finiteness (item 4) ensures that all odd moments exist in $L^1(ℝ)$ and vanish ($\int _ {-\infty}^\infty u^{2k-1} K(u)\thinspace du = 0$ for every integer $k \ge 1$ by `Theorem 2.16`), while items 1 and 3 force the second moment $\mu _ 2(K) := \int _ {-\infty}^\infty u^2 K(u)\thinspace du$ to be strictly positive (as $u^2 K(u) = 0$ a.e. would imply $K = 0$ a.e., contradicting $\int _ {-\infty}^\infty K(u)\thinspace du = 1$). Note the order-indexing convention in the literature: in econometrics (and Li and Racine (2007, Section 1.11)), a symmetric kernel of even order $s \ge 2$ satisfies $\int _ {-\infty}^\infty K(u)\thinspace du = 1$, $\int _ {-\infty}^\infty u^j K(u)\thinspace du = 0$ for $1 \le j \le s - 1$, and $\int _ {-\infty}^\infty u^s K(u)\thinspace du \ne 0$, which corresponds to an $\text{order-}\ell$ kernel with $\ell = s - 1$ in Tsybakov (2009, Definition 1.3) and Tsybakov (2009, Proposition 1.3) (explicitly constructible on $[-1, 1]$ via Legendre polynomials). Whenever $s \ge 4$ (${\ell \ge 2}$ in Tsybakov (2009, Definition 1.3)), setting $j = 2$ forces $\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 0$, so $K$ must take strictly negative values on a set of positive Lebesgue measure (violating item 1) and $\widehat{f}(x)$ can be negative in finite samples (curable in $L^2$ without increasing risk via $\widehat{f}^+(x) := \max(\widehat{f}(x), 0)$, normalized if unit mass is required; Tsybakov (2009, Section 1.2.2)).

**Note.** Section 17.3 describes these conditions as a bounded symmetric probability density with all positive integer moments finite. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 49-55; manuscript p. 337-338.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Definition 17.2

**Depends on:** Definition 17.1

**Statement.**
**Definition 17.2** A **normalized kernel function** satisfies $\int _ {-\infty}^{\infty} u^{2} K(u) d u=1$.

**Note (addendum).** Mathematical completion: Because any kernel $K _ 0$ satisfying `Definition 17.1` has strictly positive finite variance $\sigma _ 0^2 := \mu _ 2(K _ 0) = \int _ {-\infty}^\infty u^2 K _ 0(u)\thinspace du \in (0, \infty)$, there is a unique positive scale transformation $K(u) = \sigma _ 0 K _ 0(\sigma _ 0 u)$ producing a normalized kernel satisfying both `Definition 17.1` and `Definition 17.2` ($\int _ {-\infty}^\infty u^2 K(u)\thinspace du = \sigma _ 0^{-2}\int _ {-\infty}^\infty v^2 K _ 0(v)\thinspace dv = 1$, with roughness $R _ K = \sigma _ 0 R _ {K _ 0}$; cf. `hansen_2022_econometrics :: Definition 19.2`). Many probability and nonparametric monographs (including Silverman (1986), Li and Racine (2007), and Tsybakov (2009)) instead standardize compactly supported kernels to $[-1, 1]$ with $\mu _ 2(K _ 0) \ne 1$: for any unnormalized second-order kernel $K _ 0$ satisfying `Definition 17.1`, the second-order bias in (17.5) generalizes to $\frac{1}{2}\mu _ 2(K _ 0) f''(x) h^2$, the AIMSE in (17.10) becomes $\frac{1}{4}\mu _ 2(K _ 0)^2 R(f'') h^4 + \frac{R _ {K _ 0}}{nh}$, the AIMSE-optimal bandwidth in (17.11) becomes $h _ 0(K _ 0) = \left(\frac{R _ {K _ 0}}{\mu _ 2(K _ 0)^2 R(f'')}\right)^{1/5} n^{-1/5} = \sigma _ 0^{-1} h _ 0(K)$, and the normal-reference constant in (17.12) becomes $C _ {K _ 0} = \left(\frac{8\sqrt{\pi} R _ {K _ 0}}{3\mu _ 2(K _ 0)^2}\right)^{1/5} = \sigma _ 0^{-1} C _ K$.

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 61-61; manuscript p. 338.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Definition (17.3 common normalized kernels)

**Depends on:** Definition 17.2

**Statement.**
There are a large number of functions which satisfy Definition 17.1, and many are programmed as options in statistical packages. We list the most important in Table 17.1 below: the **Rectangular**, **Gaussian**, **Epanechnikov**, **Triangular**, and **Biweight** (Quartic) kernels. These kernel functions are displayed (for $u \geq 0$ ) in Figure 17.2. In practice it is unnecessary to consider kernels beyond these five.

Table 17.1: Common Normalized Second-Order Kernels
| Kernel | Formula | $R _ {K}$ | $C _ {K}$ |
| :--- | :--- | :--- | :--- |
| Rectangular | $K(u)=\left\lbrace\substack{\frac{1}{2 \sqrt{3}}\cr 0}\mkern4mu \substack{\text { if }\lvert u\rvert\lt\sqrt{3}\cr \text { otherwise }}\right.$ | $\frac{1}{2 \sqrt{3}}$ | 1.064 |
| Gaussian | $K(u)=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{u^{2}}{2}\right)$ | $\frac{1}{2 \sqrt{\pi}}$ | 1.059 |
| Epanechnikov | $K(u)=\left\lbrace\substack{\frac{3}{4 \sqrt{5}}\left(1-\frac{u^{2}}{5}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u\rvert\lt\sqrt{5}\cr \text { otherwise }}\right.$ | $\frac{3 \sqrt{5}}{25}$ | 1.049 |
| Triangular | $K(u)=\left\lbrace\substack{\frac{1}{\sqrt{6}}\left(1-\frac{\lvert u\rvert}{\sqrt{6}}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u\rvert\lt\sqrt{6}\cr \text { otherwise }}\right.$ | $\frac{\sqrt{6}}{9}$ | 1.052 |
| Biweight | $K(u)=\left\lbrace\substack{\frac{15}{16 \sqrt{7}}\left(1-\frac{u^{2}}{7}\right)^{2}\cr 0}\mkern4mu \substack{\text { if }\lvert u\rvert\lt\sqrt{7}\cr \text { otherwise }}\right.$ | $\frac{5 \sqrt{7}}{49}$ | 1.050 |

**Note (addendum).** Mathematical completion: The four compactly supported kernels in Table 17.1 (identical to `hansen_2022_econometrics :: Definition (19.3 common normalized second-order kernels)`) arise from the canonical unit-variance rescaling $K(u) = \sigma _ 0 K _ 0(\sigma _ 0 u)$ applied to the classical $[-1, 1]$-supported kernels $K _ 0$ in Tsybakov (2009, Section 1.2) and Silverman (1986, Table 3.1): uniform $K _ 0(v) = \frac{1}{2}\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$ ($\sigma _ 0^2 = 1/3$, $R _ {K _ 0} = 1/2$, normalized support $(-\sqrt{3}, \sqrt{3}){}$), parabolic Epanechnikov $K _ 0(v) = \frac{3}{4}(1 - v^2)\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$ ($\sigma _ 0^2 = 1/5$, $R _ {K _ 0} = 3/5$, normalized support $(-\sqrt{5}, \sqrt{5})$ with $R _ K = \sigma _ 0 R _ {K _ 0} = \frac{3\sqrt{5}}{25}$ and $[-1, 1]$-scale Silverman constant $C _ {K _ 0} = \sqrt{5} C _ K = (40\sqrt{\pi})^{1/5} \approx 2.3449$), tent Triangular $K _ 0(v) = (1 - \vert v\vert)\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$ ($\sigma _ 0^2 = 1/6$, $R _ {K _ 0} = 2/3$, normalized support $(-\sqrt{6}, \sqrt{6}){}$), and quartic Biweight $K _ 0(v) = \frac{15}{16}(1 - v^2)^2\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$ ($\sigma _ 0^2 = 1/7$, $R _ {K _ 0} = 5/7$, normalized support $(-\sqrt{7}, \sqrt{7}){}$). Direct integration (`Theorem A.18`, `Theorem A.20`, and `Theorem A.27` for $K = \phi$) confirms $\int _ {-\infty}^\infty K(u)\thinspace du = 1$, $\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$, the exact roughnesses $R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du$ listed in column 3, and the exact unit-variance normal-reference constants $C _ K = (8\sqrt{\pi} R _ K / 3)^{1/5}$ equal to $(4\sqrt{\pi}/(3\sqrt{3}))^{1/5} \approx 1.0641$, $(4/3)^{1/5} \approx 1.0592$, $(8\sqrt{5\pi}/25)^{1/5} \approx 1.0487$, $(8\sqrt{6\pi}/27)^{1/5} \approx 1.0517$, and $(40\sqrt{7\pi}/147)^{1/5} \approx 1.0500$, respectively (note that replacing strict $\lt a$ by $\le a$ at compact-support endpoints changes each kernel only on a two-point Lebesgue-null set and leaves $K = \phi$ and all continuous kernels pointwise unchanged except Rectangular, which jumps at $\pm\sqrt{3}$).

**Note.** Table 17.1 also gives the kernel roughness from (17.8) and the reference-bandwidth constant defined immediately after (17.12). Figure 17.2 plots these five kernels on manuscript p. 339. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 63-72; manuscript p. 338.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201) (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Result (17.3 histogram at bin midpoints)

**Depends on:** Definition (17.2 histogram density estimator), Definition (17.3 kernel density estimator), Definition (17.3 common normalized kernels)

**Regime.** Deterministic comparison on the same observations, evaluated at bin midpoints with uniform kernel weights.

**Delivers.** Equality of histogram and rectangular-kernel heights for matching windows.

**Statement.**
The histogram density estimator (17.1) equals the kernel density estimator (17.2) at the bin midpoints (e.g. $x=5$ or $x=15$ in Figure 17.1(a)) when $K(u)$ is a uniform density function. This is known as the **Rectangular kernel**. The kernel density estimator generalizes the histogram estimator in two important ways. First, the window is centered at the point $x$ rather than by bins, and second, the observations are weighted by the kernel function. Thus, the estimator (17.2) can be viewed as a smoothed histogram. $\widehat{f}(x)$ counts the frequency of observations $X _ {i}$ that are close to $x$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{n _ {j}}{n w} . \qquad (17.1)
$$

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of midpoint equivalence): Let bin $j$ have midpoint $x _ j$ and width $w \gt 0$, so its open interior is $(x _ j - w/2, x _ j + w/2)$. Using the normalized Rectangular kernel $K(u) = (2\sqrt{3})^{-1}\mathbb{1}\lbrace\vert u\vert \lt \sqrt{3}\rbrace$ from `Definition (17.3 common normalized kernels)`, set the matching bandwidth to $h = w/(2\sqrt{3}) \gt 0$ (equivalently, for the unnormalized uniform kernel $K _ 0(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \lt 1\rbrace$ of Rosenblatt (1956), set $h = w/2$). Then $\vert(X _ i - x _ j)/h\vert \lt \sqrt{3} \iff \vert X _ i - x _ j\vert \lt \sqrt{3}h = w/2 \iff X _ i \in (x _ j - w/2, x _ j + w/2)$, and $(nh)^{-1}(2\sqrt{3})^{-1} = (nw)^{-1}$, so evaluating (17.2) at $x = x _ j$ gives $\widehat{f} _ {\mathrm{KDE}}(x _ j) = \frac{1}{nw}\sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in (x _ j - w/2, x _ j + w/2)\rbrace$ (compare the regression midpoint equivalence between `hansen_2022_econometrics :: Definition (19.2 binned means estimator)` and `hansen_2022_econometrics :: Definition (19.3 Nadaraya-Watson estimator)`). For a half-open histogram bin $I _ j = [x _ j - w/2, x _ j + w/2)$ as in `Example (17.2 wage histograms)`, $n _ j = \sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in [x _ j - w/2, x _ j + w/2)\rbrace$ differs from $\sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in (x _ j - w/2, x _ j + w/2)\rbrace$ only if some observation falls on the single point $x _ j - w/2$; thus $\widehat{f} _ {\mathrm{KDE}}(x _ j) = \frac{n _ j}{nw}$ holds for every sample containing no observation equal to $x _ j - w/2$ (an event of probability ${1}$ under `Condition (17.1 density estimation setting)` by `Result (2.8 point probabilities for continuous variables)`), and holds deterministically for all realizations $(X _ 1, \dots, X _ n) \in ℝ^n$ if one uses the half-open uniform kernel $\widetilde{K}(u) = \mathbb{1}\lbrace-1/2 \le u \lt 1/2\rbrace$ with bandwidth $h = w$.

**Note.** The window in the example has the width of the histogram bin. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 75-75; manuscript p. 338-339.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Rosenblatt, Murrey (1956): “Remarks on some non-parametric estimates of a density function,” *Annals of Mathematical Statistics*, 27, 832-837. · [DOI 10.1214/aoms/1177728190](https://doi.org/10.1214/aoms/1177728190)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L161-L210)

---

### Definition 17.3

**Depends on:** none

**Statement.**
**Definition 17.3** A **bandwidth** or **tuning parameter** $h\gt0$ is a real number used to control the degree of smoothing of a nonparametric estimator.

**Note.** The next paragraph explains that larger bandwidths generally produce smoother estimates. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 81-81; manuscript p. 339.

---

### Result (17.3 rescaling kernels and observations)

**Depends on:** Definition (17.3 kernel density estimator)

**Regime.** Deterministic changes of scale by positive constants with the stated corresponding changes of bandwidth.

**Delivers.** Invariance to joint kernel and bandwidth rescaling and the density transformation law under rescaling of the data.

**Statement.**
Kernel estimators are invariant to rescaling the kernel function and bandwidth. That is, the estimator (17.2) using a kernel $K(u)$ and bandwidth $h$ is equal for any $b\gt0$ to a kernel density estimator using the kernel $K _ {b}(u)=K(u / b) / b$ with bandwith $h / b$.

Kernel density estimators are also invariant to data rescaling. That is, let $Y=c X$ for some $c\gt0$. Then the density of $Y$ is $f _ {Y}(y)=f _ {X}(y / c) / c$. If $\widehat{f} _ {X}(x)$ is the estimator (17.2) using the observations $X _ {i}$ and bandwidth $h$, and $\widehat{f} _ {Y}(y)$ is the estimator using the scaled observations $Y _ {i}$ with bandwidth $c h$, then $\widehat{f} _ {Y}(y)=\widehat{f} _ {X}(y / c) / c$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of rescaling invariances): (1) *Joint kernel and bandwidth rescaling*: Fix $h \gt 0$ and $b \gt 0$, and set $K _ b(u) := b^{-1} K(u/b)$ and $h _ b := h/b \gt 0$. If $K$ satisfies `Definition 17.1`, then $0 \le K _ b(u) \le \bar{K}/b \lt \infty$, $K _ b(-u) = K _ b(u)$, and substituting $v = u/b$ ($du = b\thinspace dv$) yields $\int _ {-\infty}^\infty K _ b(u)\thinspace du = \int _ {-\infty}^\infty K(v)\thinspace dv = 1$, $\int _ {-\infty}^\infty \vert u\vert^r K _ b(u)\thinspace du = b^r \int _ {-\infty}^\infty \vert v\vert^r K(v)\thinspace dv \lt \infty$ ($\mu _ 2(K _ b) = b^2\mu _ 2(K){}$), and $R _ {K _ b} = b^{-1}R _ K$, so $K _ b$ also satisfies `Definition 17.1`. Evaluating (17.2) with $(K _ b, h _ b)$ at any $x \in ℝ$ gives $\frac{1}{n h _ b}\sum _ {i=1}^n K _ b\negthinspace\left(\frac{X _ i - x}{h _ b}\right) = \frac{1}{n(h/b)}\sum _ {i=1}^n \frac{1}{b}K\negthinspace\left(\frac{(X _ i - x)/(h/b)}{b}\right) = \frac{1}{nh}\sum _ {i=1}^n K\negthinspace\left(\frac{X _ i - x}{h}\right) = \widehat{f}(x)$ (moreover, the AIMSE-optimal bandwidth scales as $h _ 0(K _ b) = (R _ {K _ b}/(\mu _ 2(K _ b)^2 R(f'')))^{1/5}n^{-1/5} = h _ 0(K)/b$, so the oracle estimator $\widehat{f} _ {K _ b, h _ 0(K _ b)} \equiv \widehat{f} _ {K, h _ 0(K)}$ is completely scale-invariant). (2) *Affine/scale equivariance of observations*: Let $c \gt 0$ and $Y = c X$. By `Theorem 2.4` (or directly $ℙ(Y \le y) = ℙ(X \le y/c) = \int _ {-\infty}^{y/c} f _ X(x)\thinspace dx = \int _ {-\infty}^y c^{-1} f _ X(t/c)\thinspace dt$ via $t = c x$), $f _ Y(y) = c^{-1} f _ X(y/c)$. For scaled observations $Y _ i = c X _ i$ and bandwidth $h _ Y = ch \gt 0$, evaluating (17.2) gives $\widehat{f} _ Y(y) = \frac{1}{n(ch)}\sum _ {i=1}^n K\negthinspace\left(\frac{c X _ i - y}{ch}\right) = \frac{1}{c}\cdot\frac{1}{nh}\sum _ {i=1}^n K\negthinspace\left(\frac{X _ i - y/c}{h}\right) = \frac{1}{c}\widehat{f} _ X\negthinspace\left(\frac{y}{c}\right)$ (and more generally for any affine transformation $Y _ i = a + c X _ i$ with $a \in ℝ$, $c \ne 0$, and symmetric $K$, setting $h _ Y = \vert c\vert h$ yields $f _ Y(y) = \vert c\vert^{-1}f _ X((y - a)/c)$ and $\widehat{f} _ Y(y) = \vert c\vert^{-1}\widehat{f} _ X((y - a)/c){}$).

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 85-85, 90-90; manuscript p. 339-340.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L212-L281)

---

### Result (17.3 kernel estimator integrates to one)

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.1

**Regime.** Deterministic given the observations, positive bandwidth and a nonnegative kernel of integral one.

**Delivers.** Nonnegativity and unit integral of the estimated density.

**Statement.**
The kernel density estimator (17.2) is a valid density function. Specifically, it is non-negative and integrates to one.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.**
To see the latter point,

$$
    \int _ {-\infty}^{\infty} \widehat{f}(x) d x=\frac{1}{n h} \sum _ {i=1}^{n} \int _ {-\infty}^{\infty} K\left(\frac{X _ {i}-x}{h}\right) d x=\frac{1}{n} \sum _ {i=1}^{n} \int _ {-\infty}^{\infty} K(u) d u=1
$$

where the second equality makes the change-of-variables $u=\left(X _ {i}-x\right) / h$ and the final uses Definition 17.1.3.

**Note (addendum).** Mathematical completion: For any fixed realization $(X _ 1, \dots, X _ n) \in ℝ^n$, $n \ge 1$, and $h \gt 0$, item 1 of `Definition 17.1` ($K(u) \ge 0$ for all $u \in ℝ$) implies $(nh)^{-1}K((X _ i - x)/h) \ge 0$ for each $i = 1, \dots, n$, so $\widehat{f}(x) \ge 0$ for all $x \in ℝ$. Moving $\int _ {-\infty}^\infty$ inside the finite sum $\sum _ {i=1}^n$ holds by finite linearity of the Lebesgue integral (`Theorem A.17` and Bass (2024, Theorem 7.4)). In the change of variables $u = (X _ i - x)/h$ for fixed $X _ i \in ℝ$ and $h \gt 0$, note that $dx = -h\thinspace du$ reverses the orientation of integration: as $x$ ranges from $-\infty$ to $+\infty$, $u$ ranges from $+\infty$ to $-\infty$, so $\frac{1}{h}\int _ {-\infty}^\infty K\negthinspace\left(\frac{X _ i - x}{h}\right)dx = \int _ {+\infty}^{-\infty} K(u)(-du) = \int _ {-\infty}^\infty K(u)\thinspace du = 1$ by Lebesgue translation-dilation invariance with Jacobian $\vert dx/du\vert = h$ and item 3 of `Definition 17.1` (even without requiring symmetry of $K$). Consequently, $\widehat{F}(x) := \int _ {-\infty}^x \widehat{f}(t)\thinspace dt = \frac{1}{n}\sum _ {i=1}^n G\negthinspace\left(\frac{x - X _ i}{h}\right)$ with kernel CDF $G(v) := \int _ {-\infty}^v K(u)\thinspace du$ defines a valid continuous cumulative distribution function on $ℝ$ (`Definition 2.7`; see Li and Racine (2007, Theorem 1.2) for its $n^{-1}$ variance and second-order deficiency properties).

**Note.** The integral calculation immediately follows the claim. Its final equality uses item 3 of Definition 17.1. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 92-92; proof lines 93-99; manuscript p. 340.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L283-L326)

---

### Result (17.4 expected kernel density estimate)

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.1

**Regime.** i.i.d. observations with density f and a second-order kernel.

**Delivers.** Weighted-average representation of the mean and unbiasedness for a linear density over the smoothing window.

**Statement.**
Expression (17.3) shows that the expected value of $\widehat{f}(x)$ is a weighted average of the function $f(u)$ about the point $u=x$. When $f(x)$ is linear then $\widehat{f}(x)$ wil be unbiased for $f(x)$. In general, however, $\widehat{f}(x)$ is a biased estimator.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.**
Since the kernel density estimator (17.2) is an average of i.i.d. observations its expectation is

$$
    𝔼[\widehat{f}(x)]=𝔼\left[\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right]=𝔼\left[\frac{1}{h} K\left(\frac{X-x}{h}\right)\right] .
$$

At this point we may feel unsure if we can proceed further, as $K\left(\left(X _ {i}-x\right) / h\right)$ is a nonlinear function of the random variable $X _ {i}$. To make progress, we write the expectation as an explicit integral

$$
    =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right) f(v) d v .
$$

The next step is a trick. Make the change-of-variables $u=(v-x) / h$ so that the expression equals

$$
    \begin{aligned}
    & =\int _ {-\infty}^{\infty} K(u) f(x+h u) d u \cr
    & =f(x)+\int _ {-\infty}^{\infty} K(u)(f(x+h u)-f(x)) d u \qquad (17.3)
    \end{aligned}
$$

where the final equality uses Definition 17.1.3.

**Note (addendum).** Mathematical completion: Derivation of (17.3) requires $X _ 1, \dots, X _ n$ ($n \ge 1$) to share common marginal density $f$ (mutual independence is not needed for the finite-sum linearity of expectation in `Theorem A.17` and Bass (2024, Theorem 7.4)), $h \gt 0$, and $K$ satisfying items 1 and 3 of `Definition 17.1`: since $0 \le h^{-1}K((v - x)/h)f(v) \le (\bar{K}/h)f(v) \in L^1(ℝ)$, $𝔼[\widehat{f}(x)]$ is finite for every $x \in ℝ$ by `Definition 2.12`, and substituting $u = (v - x)/h$ ($dv = h\thinspace du$) yields $𝔼[\widehat{f}(x)] = (K _ h \ast f)(x) = \int _ {-\infty}^\infty K(u)f(x + hu)\thinspace du$ (cf. Tsybakov (2009, Definition 1.1)). Moreover, no valid probability density on $ℝ$ can be globally affine $f(v) = a + b v$ (since $f \ge 0$ everywhere on $ℝ$ forces $b = 0$ and $a \ge 0$, for which $\int _ {-\infty}^\infty a\thinspace dv \in \lbrace0, \infty\rbrace \ne 1$), so the statement \"When $f(x)$ is linear then $\widehat{f}(x)$ will be unbiased for $f(x)$\" must be understood locally: if $K$ has compact support $[-a _ K, a _ K]$ and $f(v) = a + b v$ throughout $[x - h a _ K, x + h a _ K]$, then $f(x + h u) - f(x) = b h u$ on $\mathop{\mathrm{supp}}\nolimits(K)$, and items 2 and 4 of `Definition 17.1` (`Theorem 2.16`) give $𝔼[\widehat{f}(x)] - f(x) = bh\int _ {-\infty}^\infty u K(u)\thinspace du = 0$ because $u K(u)$ is integrable and odd.

**Note.** The preceding argument writes the expectation as an integral and changes variables to obtain (17.3). Section 17.4 Bias of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 133-133; proof lines 110-131; manuscript p. 341.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L414-L451). Also: [`result_17_4_expected_kernel_density_estimate_kdeMeanAt_of_hasLaw`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L829-L860), [`result_17_4_expected_kernel_density_estimate_of_hasLaw`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L862-L903)

---

### Theorem 17.1

**Depends on:** Definition (17.3 kernel density estimator), Result (17.4 expected kernel density estimate), Definition 17.2, Condition (17.16 bounded kernel support)

**Regime.** i.i.d. observations, h tending to zero, local continuity of f for (17.4) or of its second derivative for (17.5). The second expansion uses a unit-variance kernel. Section 17.16 assumes bounded kernel support for the proof. inherited: Definition 17.2, Condition (17.16 bounded kernel support).

**Delivers.** Pointwise asymptotic unbiasedness and a second-order expansion of the smoothing bias.

**Statement.**
**Theorem 17.1** If $f(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$

$$
    𝔼[\widehat{f}(x)]=f(x)+o(1) . \qquad (17.4)
$$

If $f^{\prime \prime}(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) . \qquad (17.5)
$$

**Referenced equations:**

$$
    \begin{aligned}
    & =\int _ {-\infty}^{\infty} K(u) f(x+h u) d u \cr
    & =f(x)+\int _ {-\infty}^{\infty} K(u)(f(x+h u)-f(x)) d u \qquad (17.3)
    \end{aligned}
$$

**Proof.**
We first show (17.4). Fix ${\epsilon\gt0}$. Since $f(x)$ is continuous in some neighborhood $𝒩$ there exists a ${\delta\gt0}$ such that $\vert v\vert \leq \delta$ implies $\vert f(x+v)-f(x)\vert \leq \epsilon$. Set $h \leq \delta / a$. Then $\vert u\vert \leq a$ implies $\vert h u\vert \leq \delta$ and $\vert f(x+h u)-f(x)\vert \leq \epsilon$. Then using (17.3)

$$
    \begin{aligned}
    \vert 𝔼[\widehat{f}(x)-f(x)]\vert & =\left\vert\int _ {-a}^{a} K(u)(f(x+h u)-f(x)) d u\right\vert \cr
    & \leq \int _ {-a}^{a} K(u)\vert f(x+h u)-f(x)\vert d u \cr
    & \leq \epsilon \int _ {-a}^{a} K(u) d u \cr
    & =\epsilon .
    \end{aligned}
$$

Since $\epsilon$ is arbitrary this shows that $\vert 𝔼[\widehat{f}(x)-f(x)]\vert=o(1)$ as $h \rightarrow 0$, as claimed.

We next show (17.5). By the mean-value theorem

$$
    \begin{aligned}
    f(x+h u) & =f(x)+f^{\prime}(x) h u+\frac{1}{2} f^{\prime \prime}\left(x+h u^{\ast}\right) h^{2} u^{2} \cr
    & =f(x)+f^{\prime}(x) h u+\frac{1}{2} f^{\prime \prime}(x) h^{2} u^{2}+\frac{1}{2}\left(f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right) h^{2} u^{2}
    \end{aligned}
$$

where $u^{\ast}$ lies between 0 and $u$. Substituting into (17.3) and using $\int _ {-\infty}^{\infty} K(u) u d u=0$ and $\int _ {-\infty}^{\infty} K(u) u^{2} d u=1$ we find

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+h^{2} R(h)
$$

where

$$
    R(h)=\frac{1}{2} \int _ {-\infty}^{\infty}\left(f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right) u^{2} K(u) d u.
$$

It remains to show that $R(h)=o(1)$ as $h \rightarrow 0$. Fix ${\epsilon\gt0}$. Since $f^{\prime \prime}(x)$ is continuous is some neighborhood $𝒩$ there exists a ${\delta\gt0}$ such that $\vert v\vert \leq \delta$ implies $\left\vert f^{\prime \prime}(x+v)-f^{\prime \prime}(x)\right\vert \leq \epsilon$. Set $h \leq \delta / a$. Then $\vert u\vert \leq a$ implies $\left\vert h u^{\ast}\right\vert \leq\vert h u\vert \leq \delta$ and $\left\vert f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right\vert \leq \epsilon$. Then

$$
    \vert R(h)\vert \leq \frac{1}{2} \int _ {-\infty}^{\infty}\left\vert f^{\prime \prime}\left(x+h u^{\ast}\right)-f^{\prime \prime}(x)\right\vert u^{2} K(u) d u \leq \frac{\epsilon}{2}.
$$

Since $\epsilon$ is arbitrary this shows that $R(h)=o(1)$. This completes the proof.

**Note (addendum).** Mathematical completion: Assumes $X _ 1, \dots, X _ n$ share marginal density $f$, $𝒩$ is an open neighborhood of $x$, $h \gt 0$, and $K$ satisfies `Definition 17.1` for (17.4) (where continuity of $f$ at the single point $x$ already suffices and symmetry/unit variance are not needed; cf. Bochner's lemma in Parzen (1962, Theorem 1A)) and additionally `Definition 17.2` ($\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$) for (17.5) (Li and Racine (2007, Theorem 1.1); compare regression bias in `hansen_2022_econometrics :: Theorem 19.1`). In the printed bounded-support proof of (17.5) via `Theorem A.16`, $u \mapsto f''(x + h u^\ast(u))$ is Borel measurable on $ℝ \setminus \lbrace0\rbrace$ without invoking Choice because $f''(x + h u^\ast(u)) = 2(hu)^{-2}(f(x + hu) - f(x) - f'(x)hu)$ (or by using the integral remainder $h^2 u^2\int _ 0^1(1 - t)f''(x + thu)\thinspace dt$ from `Theorem A.21`). To drop `Condition (17.16 bounded kernel support)` (covering the Gaussian kernel $K = \phi$), assume either $\Vert f\Vert _ \infty \lt \infty$ or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ for (17.5) (respectively $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u) = 0$ for (17.4), as in Parzen (1962, Theorem 1A)): given ${\epsilon \gt 0}$, pick ${\delta \gt 0}$ so $(x - \delta, x + \delta) \subset 𝒩$ with $\vert f(x + v) - f(x)\vert \le \epsilon$ (respectively $\vert f''(x + v) - f''(x)\vert \le \epsilon$) for $\vert v\vert \le \delta$, and split $ℝ$ into $\lbrace\vert u\vert \le \delta/h\rbrace$ and $\lbrace\vert u\vert \gt \delta/h\rbrace$. On $\lbrace\vert u\vert \le \delta/h\rbrace$, $\vert hu\vert \le \delta$, so the inner integral is at most $\epsilon\int _ {-\infty}^\infty K(u)\thinspace du = \epsilon$ in (17.4) and $\frac{\epsilon}{2}\int _ {-\infty}^\infty u^2 K(u)\thinspace du = \frac{\epsilon}{2}$ in (17.5). On $\lbrace\vert u\vert \gt \delta/h\rbrace$, in (17.5) the polynomial tail satisfies $h^{-2}\int _ {\vert u\vert \gt \delta/h}(\vert f(x)\vert + \vert f'(x)\vert h\vert u\vert + \frac{1}{2}\vert f''(x)\vert h^2 u^2)K(u)\thinspace du$ ${} \le (\delta^{-2}\vert f(x)\vert + \delta^{-1}\vert f'(x)\vert + \frac{1}{2}\vert f''(x)\vert)\int _ {\vert u\vert \gt \delta/h} u^2 K(u)\thinspace du$ ${} \to 0$ as $h \to 0^+$ by `Theorem A.26` since $u^2 K(u) \in L^1(ℝ)$, while $h^{-2}\int _ {\vert u\vert \gt \delta/h} K(u)f(x + hu)\thinspace du \to 0$ both when $\Vert f\Vert _ \infty \lt \infty$ (bounded by $\Vert f\Vert _ \infty \delta^{-2}\int _ {\vert u\vert \gt \delta/h} u^2 K(u)\thinspace du \to 0$) and when $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ for arbitrary $f \in L^1(ℝ)$ (via $v = x + h u$, $\int _ {\vert v - x\vert \gt \delta} h^{-3}K((v - x)/h)f(v)\thinspace dv \le \delta^{-3}(\sup _ {\vert u\vert \gt \delta/h}\vert u\vert^3 K(u))\int _ {-\infty}^\infty f(v)\thinspace dv \to 0$); the same split with $\delta^{-1}\sup _ {\vert u\vert \gt \delta/h}\vert u\vert K(u) \to 0$ (or $2\Vert f\Vert _ \infty\int _ {\vert u\vert \gt \delta/h} K(u)\thinspace du \to 0$) proves (17.4). (Non-asymptotically, if $f$ belongs to the Hölder class $\Sigma(\beta, L)$ of Tsybakov (2009, Definition 1.2) with $\beta = 2$, i.e., $\vert f'(x + v) - f'(x)\vert \le L\vert v\vert$ for all $x, v \in ℝ$, Tsybakov (2009, Proposition 1.2) yields the uniform finite-sample bound $\vert 𝔼[\widehat{f}(x)] - f(x)\vert \le L h^2\int _ {-\infty}^\infty u^2 K(u)\thinspace du = L h^2$ for all $h \gt 0$.)

**Note.** Section 17.4 defines the script N as a neighborhood of x immediately preceding the theorem. Section 17.4 Bias of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 169-179; proof lines 598-638; manuscript p. 342.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L1184-L1201). Also: [`theorem_17_1_of_hasLaw`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L905-L946), [`theorem_17_1_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L806-L825), [`isNormalizedSecondOrderKernel_gaussianPDFReal`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L760-L804), [`theorem_17_1_part1`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L453-L470), [`theorem_17_1_part2`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L472-L579), [`theorem_17_1`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L581-L596)

---

### Theorem 17.2

**Depends on:** Definition (17.3 kernel density estimator), Theorem 17.1, Condition (17.16 bounded kernel support)

**Regime.** i.i.d. observations for the exact variance, with local continuity of f, h tending to zero and nh tending to infinity for the expansion. The technical proof uses bounded kernel support. inherited: Condition (17.16 bounded kernel support).

**Delivers.** Exact pointwise variance and its leading term in terms of kernel roughness.

**Statement.**
**Theorem 17.2** The exact variance of $\widehat{f}(x)$ is

$$
    V _ {\widehat{f}}=\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]=\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] . \qquad (17.6)
$$

If $f(x)$ is continuous in $𝒩$, then as $h \rightarrow 0$ and $n h \rightarrow \infty$

$$
    V _ {\widehat{f}}=\frac{f(x) R _ {K}}{n h}+o\left(\frac{1}{n h}\right) \qquad (17.7)
$$

where

$$
    R _ {K}=\int _ {-\infty}^{\infty} K(u)^{2} d u \qquad (17.8)
$$

is known as the **roughness** of the kernel $K(u)$.

**Referenced equations:**

$$
    𝔼[\widehat{f}(x)]=f(x)+\frac{1}{2} f^{\prime \prime}(x) h^{2}+o\left(h^{2}\right) . \qquad (17.5)
$$

**Proof.**
Since $\widehat{f}(x)$ is a sample average of the kernel smooths and the latter are i.i.d., the exact variance of $\widehat{f}(x)$ is

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]=\frac{1}{n^{2} h^{2}} \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right]=\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] .
$$

**Proof of Theorem 17.2** As mentioned at the beginning of the section, for simplicity assume $K(u)=0$ for $\vert u\vert\gt a$.

Equation (17.6) was shown in the text. We now show (17.7). By a derivation similar to that for Theorem 17.1, since $f(x)$ is continuous in $𝒩$

$$
    \begin{aligned}
    \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}\right] & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)^{2} f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} f(x+h u) d u \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} f(x) d u+o(1) \cr
    & =f(x) R _ {K}+o(1).
    \end{aligned}
$$

Then since the observations are i.i.d. and using (17.5)

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}\right]-h\left(𝔼\left[\frac{1}{h} K\left(\frac{X-x}{h}\right)\right]\right)^{2} \cr
    & =f(x) R _ {K}+o(1) .
    \end{aligned}
$$

This is identical to the stated result.

**Note (printed slip).** The proof cites (17.5), which assumes continuity of the second derivative. The limit in (17.4) supplies the bounded expectation needed under this theorem’s continuity hypothesis.

**Note (addendum).** Mathematical completion: Assumes i.i.d. (or pairwise independent identically distributed) observations $X _ 1, \dots, X _ n$ with density $f$, $n \ge 1$, $h \gt 0$, and $K$ satisfying `Definition 17.1` (unit variance `Definition 17.2` is not needed; cf. Parzen (1962, Theorem 2A), Li and Racine (2007, Theorem 1.1), and companion `hansen_2022_econometrics :: Theorem 19.2`). Boundedness $0 \le K(u) \le \bar{K}$ guarantees $𝔼[K((X - x)/h)^2] \le \bar{K}^2 \lt \infty$ without any moment condition on $X$, and $0 \lt R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du \le \bar{K}\int _ {-\infty}^\infty K(u)\thinspace du = \bar{K} \lt \infty$ ($R _ K \gt 0$ since $\int _ {-\infty}^\infty K(u)\thinspace du = 1$, and non-asymptotically $V _ {\widehat{f}}(x) \le \frac{1}{nh}\int _ {-\infty}^\infty K(u)^2 f(x + hu)\thinspace du \le \frac{\Vert f\Vert _ \infty R _ K}{nh}$ whenever $\Vert f\Vert _ \infty \lt \infty$ by Tsybakov (2009, Proposition 1.1)). Note a minor printed slip in the proof of Theorem 17.2: the sentence preceding the last display cites \"(17.5)\" (which requires continuous $f''$), whereas Theorem 17.2 assumes only continuity of $f$ in $𝒩$ (indeed at the single point $x$)—one should cite (17.4) instead, which already gives $𝔼[h^{-1}K((X - x)/h)] = f(x) + o(1)$ and hence $h(𝔼[h^{-1}K((X - x)/h)])^2 = h(f(x) + o(1))^2 = O(h) = o(1)$ as $h \to 0$. Notice also that the scaled expansion $nh V _ {\widehat{f}} = f(x)R _ K + o(1)$ holds whenever $h \to 0$ (even for fixed $n \ge 1$), while $nh \to \infty$ ensures $V _ {\widehat{f}} \to 0$. Finally, `Condition (17.16 bounded kernel support)` is unnecessary whenever $\Vert f\Vert _ \infty \lt \infty$ or $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u)^2 = 0$ (which holds for $K = \phi$), by applying the $\delta/h$ tail split of `Theorem 17.1` to the normalized density $\widetilde{K}(u) := K(u)^2 / R _ K$.

**Note.** Section 17.5 first derives the exact variance by independence. The proof in Section 17.16 refers back to this calculation and derives the expansion. Here script N denotes a neighborhood of x, as introduced in Section 17.4. Section 17.5 Variance of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 203-221; proof lines 195-199, 640-663; manuscript p. 342.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L1318-L1341). Also: [`theorem_17_2_part1_pairwise`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L794-L827), [`theorem_17_2_gaussian`](../../../lean/Hansen_PSE/Ch17/ConsistencyAndAsymptoticNormality.lean#L1251-L1269), [`theorem_17_2_part1`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L627-L657), [`theorem_17_2_part2`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L737-L769), [`theorem_17_2`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L771-L792)

---

### Definition (17.6 kernel variance estimators and standard errors)

**Depends on:** Definition (17.3 kernel density estimator)

**Statement.**
The expressions (17.6) and (17.7) can be used to motivate estimators of the variance $V _ {\widehat{f}}$. An estimator based on the finite sample formula (17.6) is the scaled sample variance of the kernel smooths $h^{-1} K\left(\frac{X _ {i}-x}{h}\right)$

$$
    \widehat{V} _ {\widehat{f}}(x)=\frac{1}{n-1}\left(\frac{1}{n h^{2}} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2}-\widehat{f}(x)^{2}\right) .
$$

An estimator based on the asymptotic formula (17.7) is

$$
    \widehat{V} _ {\widehat{f}}(x)=\frac{\widehat{f}(x) R _ {K}}{n h} . \qquad (17.9)
$$

Using either estimator, a standard error for $\widehat{f}(x)$ is $\widehat{V} _ {\widehat{f}}(x)^{1 / 2}$.

**Referenced equations:**

$$
    V _ {\widehat{f}}=\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]=\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] . \qquad (17.6)
$$

$$
    V _ {\widehat{f}}=\frac{f(x) R _ {K}}{n h}+o\left(\frac{1}{n h}\right) \qquad (17.7)
$$

**Note (addendum).** Mathematical completion: The sample-variance estimator requires $n \ge 2$ and $h \gt 0$, and equals $\frac{1}{n(n-1)}\sum _ {i=1}^n (Z _ i - \bar{Z})^2$ with $Z _ i := h^{-1}K((X _ i - x)/h)$ and $\bar{Z} = \widehat{f}(x)$ (`Result (6.13 decomposition of the sample variance)`; cf. `hansen_2022_econometrics :: Definition (19.16 variance estimators and standard errors for kernel regression)`). This sum-of-squares identity proves two key properties for inference: first, $\frac{1}{nh^2}\sum _ {i=1}^n K((X _ i - x)/h)^2 - \widehat{f}(x)^2 \ge 0$ holds deterministically by Cauchy–Schwarz so the square root $\widehat{V} _ {\widehat{f}}(x)^{1/2}$ is always real and nonnegative; second, for i.i.d. observations, $𝔼[\widehat{V} _ {\widehat{f}}(x)] = \frac{1}{n}\mathop{\mathrm{var}}\nolimits[Z _ 1] = V _ {\widehat{f}}$ (`Theorem 6.8`) is exactly unbiased in finite samples. Under `Definition 17.1`, if $f$ is continuous at $x$ with $f(x) \gt 0$, $h \to 0$, and $nh \to \infty$ (plus bounded kernel support, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u) = 0$), both variance estimators are ratio-consistent for $V _ {\widehat{f}}$: for (17.9), $nh \widehat{V} _ {\widehat{f}}(x) = \widehat{f}(x)R _ K \xrightarrow{p} f(x)R _ K$ by `Theorem 17.6`; for the sample-variance estimator, $W _ n := \frac{1}{nh}\sum _ {i=1}^n K((X _ i - x)/h)^2$ has $𝔼[W _ n] = f(x)R _ K + o(1)$ and $\mathop{\mathrm{var}}\nolimits[W _ n] \le \frac{\bar{K}^2}{nh}𝔼[h^{-1}K((X - x)/h)^2] = O((nh)^{-1}) \to 0$, so `Theorem 7.2` gives $W _ n \xrightarrow{p} f(x)R _ K$ and $nh\widehat{V} _ {\widehat{f}}(x) = \frac{n}{n-1}(W _ n - h\widehat{f}(x)^2) \xrightarrow{p} f(x)R _ K$. Note that for compactly supported kernels, both estimators equal ${0}$ whenever no observation falls inside the smoothing window around $x$.

**Note.** Theorem 17.2 defines the variance being estimated and its kernel roughness constant. Section 17.6 Variance Estimation and Standard Errors. Source passage: Ch_17/Ch_17.md, lines 232-244; manuscript p. 343.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

[Next part](part_02.md)
