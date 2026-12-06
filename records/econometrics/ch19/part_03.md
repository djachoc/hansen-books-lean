[Econometrics: records](../README.md) / [`ch19`](../ch19.md) / part 3 of 6

### Definition (19.9 Rule-of-Thumb bandwidth)

**Depends on:** Definition (19.4 local linear estimator), Definition (19.8 AMSE and AIMSE)

**Statement.**
Theorem 19.3 and a little re-writing reveals that the optimal bandwidth equals

$$
    h _ {0}=\left(\frac{R _ {K}}{4}\right)^{1 / 5}\left(\frac{\bar{\sigma}^{2}}{n \bar{B}}\right)^{1 / 5} \simeq 0.58\left(\frac{\bar{\sigma}^{2}}{n \bar{B}}\right)^{1 / 5} \qquad (19.7)
$$

where the approximation holds for all single-peaked kernels by similar calculations ${ }^{3}$ as in Section 17.9 of *Probability and Statistics for Economists*.

A reference approach can be used to develop a rule-of-thumb for regression estimation. In particular, Fan and Gijbels (1996, Section 4.2) develop what they call the ROT (rule of thumb) bandwidth for the local linear estimator. We now describe their derivation.

First, set $w(x)=\mathbb{1}\left\lbrace\xi _ {1} \leq x \leq \xi _ {2}\right\rbrace$. Second, form a pilot or preliminary estimator of the regression function $m(x)$ using a $q^{t h}$-order polynomial regression

$$
    m(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {q} x^{q}
$$

for $q \geq 2$. (Fan and Gijbels (1996) suggest $q=4$ but this is not essential.) By least squares we obtain the coefficient estimates $\widehat{\beta} _ {0}, \ldots, \widehat{\beta} _ {q}$ and implied second derivative $\widehat{m}^{\prime \prime}(x)=2 \widehat{\beta} _ {2}+6 \widehat{\beta} _ {3} x+12 \widehat{\beta} _ {4} x^{2}+\cdots+q(q-1) \widehat{\beta} _ {q} x^{q-2}$. Third, notice that $\bar{B}$ can be written as an expectation

$$
    \bar{B}=𝔼\left[B(X)^{2} w(X)\right]=𝔼\left[\left(\frac{1}{2} m^{\prime \prime}(X)\right)^{2} \mathbb{1}\left\lbrace\xi _ {1} \leq X \leq \xi _ {2}\right\rbrace\right] .
$$

A moment estimator is

$$
    \widehat{B}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{1}{2} \widehat{m}^{\prime \prime}\left(X _ {i}\right)\right)^{2} \mathbb{1}\left\lbrace\xi _ {1} \leq X _ {i} \leq \xi _ {2}\right\rbrace . \qquad (19.8)
$$

Fourth, assume that the regression error is homoskedastic $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ so that $\bar{\sigma}^{2}=\sigma^{2}\left(\xi _ {2}-\xi _ {1}\right)$. Estimate $\sigma^{2}$ by the error variance estimate $\widehat{\sigma}^{2}$ from the preliminary regression. Plugging these into (19.7) we obtain the reference bandwidth

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{n \widehat{B}}\right)^{1 / 5} . \qquad (19.9)
$$

Fan and Gijbels (1996) call this the **Rule-of-Thumb (ROT) bandwidth**.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion: Across the normalized kernels in Table 19.1, the exact factor $(R _ {K}/4)^{1/5}$ in (19.7) equals $(3\sqrt{5}/100)^{1/5} \approx 0.5825$ (Epanechnikov), $(5\sqrt{7}/196)^{1/5} \approx 0.5832$ (Biweight), $(\sqrt{6}/36)^{1/5} \approx 0.5842$ (Triangular), and $(8\sqrt{\pi})^{-1/5} \approx 0.5884$ (Gaussian), while for the flat Rectangular kernel it is $(8\sqrt{3})^{-1/5} \approx 0.5911$. Algebraic well-posedness of $h _ {\mathrm{rot}} \gt 0$ in (19.9) requires $\xi _ {1} \lt \xi _ {2}$, $n \gt q + 1$ with at least $q + 1$ distinct regressor values $X _ {i}$ so the pilot $\text{degree-}q$ OLS estimator $\widehat{\beta}$ and residual variance $\widehat{\sigma}^{2} = (n - q - 1)^{-1}\sum _ {i=1}^{n}(Y _ {i} - \widehat{m} _ {\mathrm{pilot}}(X _ {i}))^{2}$ (or $n^{-1}\sum _ {i=1}^{n}\widehat{u} _ {i}^{2}$) are uniquely defined, $\widehat{\sigma}^{2} \gt 0$, and $\widehat{B} \gt 0$ (which requires at least one $X _ {i} \in [\xi _ {1}, \xi _ {2}]$ with $\widehat{m}''(X _ {i}) \ne 0$). Because $h _ {\mathrm{rot}}$ is data-dependent whereas `Theorem 19.1`, `Theorem 19.2`, and `Theorem 19.9` assume deterministic $h _ {n}$, asymptotic validity of plugging $\widehat{h} _ {n} = h _ {\mathrm{rot}}$ into $\widehat{m}(x, \widehat{h} _ {n})$ relies on $n^{1/5}\widehat{h} _ {n} \xrightarrow{p} c _ {\mathrm{rot}} \in (0, \infty)$ (when the pilot projection limit has $B _ {\mathrm{pilot}} \gt 0$ and $\sigma _ {\mathrm{pilot}}^{2} \gt 0$) together with stochastic equicontinuity of $(c) \mapsto \sqrt{n\cdot c n^{-1/5}}(\widehat{m}(x, c n^{-1/5}) - m(x) - (c n^{-1/5})^{2}B(x))$ for smooth kernels ($K \in C^{1}$).

**Note.** Footnote 3 notes that $(R _ K / 4)^{1/5}$ lies between ${0.58}$ and ${0.59}$ across single-peaked normalized kernels. Under a uniform reference density ($f'(x) = 0$), the optimal bandwidths for Nadaraya-Watson and local linear regression coincide, motivating (19.9) for both estimators. Section 19.9 Reference Bandwidth. Source passage: Ch_19/Ch_19.md, lines 334-368; manuscript p. 681-682.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214)

---

### Definition (19.10 one-sided limits)

**Depends on:** none

**Statement.**
Define $m(x+)=\lim _ {z \downarrow x} m(z)$ and $m(x-)=\lim _ {z \uparrow x} m(z)$.

**Note.** Section 19.10 Estimation at a Boundary. Source passage: Ch_19/Ch_19.md, lines 389-389; manuscript p. 682.

---

### Theorem 19.5

**Depends on:** Assumption 19.1, Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.10 one-sided limits), Theorem 19.1

**Regime.** i.i.d. sample with compact regressor support S = [x_low, x_high]; one-sided limits of m'', sigma^2, f' exist and f > 0 at the boundary; inherited: Assumption 19.1, Definition 19.1, Definition (19.10 one-sided limits)

**Delivers.** O(h) conditional asymptotic bias +/- h m' mu_K of the Nadaraya-Watson estimator at lower and upper support boundaries

**Statement.**
**Theorem 19.5** Suppose Assumption 19.1 holds. Set $\mu _ {K}=2 \int _ {0}^{\infty} K(u) d u$. Let the support of $X$ be $S=[\underline{x}, \bar{x}]$.
If $m^{\prime \prime}(\underline{x}+), \sigma^{2}(\underline{x}+)$ and $f^{\prime}(\underline{x}+)$ exist, and $f(\underline{x}+)\gt0$ then

$$
    𝔼\left[\widehat{m} _ {\mathrm{nw}}(\underline{x}) \mid 𝑿\right]=m(\underline{x})+h m^{\prime}(\underline{x}) \mu _ {K}+o _ {p}(h)+O _ {p}\left(\sqrt{\frac{h}{n}}\right) .
$$

If $m^{\prime \prime}(\bar{x}-), \sigma^{2}(\bar{x}-)$ and $f^{\prime}(\bar{x}-)$ exist, and $f(\bar{x}-)\gt0$ then

$$
    𝔼\left[\widehat{m} _ {\mathrm{nw}}(\bar{x}) \mid 𝑿\right]=m(\bar{x})-h m^{\prime}(\bar{x}) \mu _ {K}+o _ {p}(h)+O _ {p}\left(\sqrt{\frac{h}{n}}\right) .
$$

**Referenced equations:**

$$
    \begin{aligned}
    𝔼[\widehat{b}(x)] & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)(m(v)-m(x)) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)(m(x+h u)-m(x)) f(x+h u) d u .
    \end{aligned} \qquad (19.29)
$$

$$
    \int _ {-\infty}^{\infty} K(u)\left(m^{\prime}(x) h u+\frac{1}{2} m^{\prime \prime}(x) h^{2} u^{2}+o\left(h^{2}\right)\right)\left(f(x)+f^{\prime}(x) h u+o(h)\right) d u \qquad (19.31)
$$

$$
    \begin{aligned}
    & =h\left(\int _ {-\infty}^{\infty} u K(u) d u\right) m^{\prime}(x)(f(x)+o(h)) \cr
    & +h^{2}\left(\int _ {-\infty}^{\infty} u^{2} K(u) d u\right)\left(\frac{1}{2} m^{\prime \prime}(x) f(x)+m^{\prime}(x) f^{\prime}(x)\right) \cr
    & +h^{3}\left(\int _ {-\infty}^{\infty} u^{3} K(u) d u\right) \frac{1}{2} m^{\prime \prime}(x) f^{\prime}(x)+o\left(h^{2}\right) \cr
    & =h^{2}\left(\frac{1}{2} m^{\prime \prime}(x) f(x)+m^{\prime}(x) f^{\prime}(x)\right)+o\left(h^{2}\right) \cr
    & =h^{2} B _ {\mathrm{nw}}(x) f(x)+o\left(h^{2}\right) .
    \end{aligned} \qquad (19.32)
$$

**Proof.**
To calculate the asymptotic smoothing bias we can revisit the proof of Theorem 19.1.1 which calculated the asymptotic bias at interior points. Equation (19.29) calculates the bias of the numerator of the estimator expressed as an integral over the marginal density. Evaluated at a lower boundary the density is positive only for $u \geq 0$ so the integral is over the positive region $[0, \infty)$. This applies as well to equation (19.31) and the equations which follow. In this case the leading term of this expansion is the first term (19.32) which is proportional to $h$ rather than $h^{2}$. Completing the calculations we find the following.

**Note (addendum).** The statement sets $\mu _ K = 2 \int _ 0^{\infty} K(u) du$, which equals ${1}$ for every symmetric kernel integrating to ${1}$ under Definition 19.1 rather than the first absolute half-moment $2 \int _ 0^{\infty} u K(u) du$. Restricting the leading term of (19.32) to $[0, \infty)$ yields $h (\int _ 0^{\infty} u K(u) du) m'(\underline{x}+) f(\underline{x}+)$ while the boundary denominator satisfies $\widehat{f}(\underline{x}) \xrightarrow{p} \frac{1}{2} f(\underline{x}+)$, so the boundary bias factor is $\mu _ K = 2 \int _ 0^{\infty} u K(u) du$ (matching Figure 19.3, where a Gaussian kernel with $m'(x) = 1$ produces boundary bias $\sqrt{2/\pi} h \approx 0.80 h$).

**Note (addendum).** Mathematical completion (complete proof at lower and upper boundaries): Adopt the corrected first half-moment definition $\mu _ {K} := 2\int _ {0}^{\infty} u K(u)\thinspace du \in (0, \infty)$ noted in the addendum above (since $2\int _ {0}^{\infty} K(u)\thinspace du = 1$ by `Definition 19.1`), and write $m(\underline{x}) = m(\underline{x}+)$, $m'(\underline{x}) = m'(\underline{x}+) := \lim _ {z \downarrow \underline{x}}(m(z) - m(\underline{x}+))/(z - \underline{x})$ at $\underline{x}$ (respectively left-hand limits $m(\bar{x}-)$, $m'(\bar{x}-)$ at $\bar{x}$). Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $\mathop{\mathrm{supp}}\nolimits(X) = S = [\underline{x}, \bar{x}]$ ($\underline{x} \lt \bar{x}$), $h \to 0$, $nh \to \infty$, $K$ satisfies `Definition 19.1` (variance normalization `Definition 19.2` and bounded support of $K$ are not needed if $m$ and $f$ are bounded on compact $S$, or if $K$ has compact support $[-a, a]$), and on $[\underline{x}, \underline{x} + \delta]$ ($0 \lt \delta \lt \bar{x} - \underline{x}$) $m$ is $C^{1}$ (or $C^{2}$ as stated) and $f$ is continuous with $f(\underline{x}+) \gt 0$ (or $C^{1}$ as stated). *Lower boundary* $\underline{x}$: Decompose $𝔼[\widehat{m} _ {\mathrm{nw}}(\underline{x}) \mid 𝑿] = m(\underline{x}+) + \widehat{b}(\underline{x})/\widehat{f}(\underline{x})$ on $\lbrace\widehat{f}(\underline{x}) \gt 0\rbrace$. Because $f(v) = 0$ for $v \lt \underline{x}$, changing variables $v = \underline{x} + hu$ restricts integration to $0 \le u \le (\bar{x} - \underline{x})/h$. Splitting at $u = \delta/h$ (where $\int _ {\delta/h}^{\infty} (1 + u)K(u)\thinspace du = o(h)$ since $\int _ {0}^{\infty} u^{2}K(u)\thinspace du \lt \infty$), right-continuity of $f$ and $f'(\underline{x}+)$ give $𝔼[\widehat{f}(\underline{x})] = \int _ {0}^{\delta/h} K(u)(f(\underline{x}+) + O(hu))\thinspace du + o(h) = f(\underline{x}+)\int _ {0}^{\infty} K(u)\thinspace du + O(h) = \frac{1}{2}f(\underline{x}+) + O(h)$, while $\mathop{\mathrm{var}}\nolimits[\widehat{f}(\underline{x})] \le (nh)^{-1}\int _ {0}^{(\bar{x}-\underline{x})/h} K(u)^{2}f(\underline{x} + hu)\thinspace du = O((nh)^{-1})$, so $\widehat{f}(\underline{x}) = \frac{1}{2}f(\underline{x}+) + O(h) + O _ {p}((nh)^{-1/2}) \xrightarrow{p} \frac{1}{2}f(\underline{x}+) \gt 0$. For the numerator $\widehat{b}(\underline{x}) = (nh)^{-1}\sum _ {i=1}^{n} K((X _ {i} - \underline{x})/h)(m(X _ {i}) - m(\underline{x}+))$, expanding $m(\underline{x} + hu) - m(\underline{x}+) = m'(\underline{x}+)hu + O(h^{2}u^{2})$ on $[0, \delta/h]$ gives $𝔼[\widehat{b}(\underline{x})] = \int _ {0}^{\delta/h} K(u)(m'(\underline{x}+)hu + O(h^{2}u^{2}))(f(\underline{x}+) + O(hu))\thinspace du + o(h^{2}) = h m'(\underline{x}+)f(\underline{x}+)\int _ {0}^{\infty} u K(u)\thinspace du + O(h^{2})$, and $\mathop{\mathrm{var}}\nolimits[\widehat{b}(\underline{x})] \le (nh)^{-1}\int _ {0}^{\delta/h} K(u)^{2}(m(\underline{x} + hu) - m(\underline{x}+))^{2}f(\underline{x} + hu)\thinspace du + o(h/n) = O(h/n)$. Dividing on $\lbrace\widehat{f}(\underline{x}) \gt 0\rbrace$ ($ℙ \to 1$) yields $\frac{\widehat{b}(\underline{x})}{\widehat{f}(\underline{x})} = \frac{h m'(\underline{x}+)f(\underline{x}+)\int _ {0}^{\infty} u K(u)\thinspace du + O(h^{2}) + O _ {p}(\sqrt{h/n})}{\frac{1}{2}f(\underline{x}+) + O(h) + O _ {p}((nh)^{-1/2})} = h m'(\underline{x}+)\mu _ {K} + O(h^{2}) + O _ {p}(\sqrt{h/n})$ (since $h\cdot O _ {p}((nh)^{-1/2}) = O _ {p}(\sqrt{h/n})$ and $O(h^{2}) = o(h){}$). *Upper boundary* $\bar{x}$: Here $v = \bar{x} + hu \in [\underline{x}, \bar{x}]$ restricts $u$ to $[-(\bar{x} - \underline{x})/h, 0]$; substituting $t = -u \ge 0$ and using $K(-t) = K(t)$ gives $\widehat{f}(\bar{x}) \xrightarrow{p} \frac{1}{2}f(\bar{x}-) \gt 0$ and $𝔼[\widehat{b}(\bar{x})] = \int _ {-\delta/h}^{0} K(u)m'(\bar{x}-)hu f(\bar{x}-)\thinspace du + O(h^{2}) = -h m'(\bar{x}-)f(\bar{x}-)\int _ {0}^{\infty} t K(t)\thinspace dt + O(h^{2})$, producing $-h m'(\bar{x}-)\mu _ {K} + o _ {p}(h) + O _ {p}(\sqrt{h/n})$.

**Note.** Outlined in the paragraph before the theorem by restricting the interior bias integrals (19.29) and (19.31)-(19.32) in the proof of Theorem 19.1.1 to the half-line $[0, \infty)$. Section 19.10 Estimation at a Boundary. Source passage: Ch_19/Ch_19.md, lines 394-405; proof lines 388-388; manuscript p. 683.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BoundaryLimits.lean#L205-L279)

---

### Definition (19.10 boundary projected kernel and moments)

**Depends on:** Definition 19.1

**Statement.**
Define the kernel moments $\nu _ {j}=\int _ {0}^{\infty} u^{j} K(u) d u, \pi _ {j}=\int _ {0}^{\infty} u^{j} K(u)^{2} d u$, and projected kernel

$$
    K^{\ast}(u)=\left[\begin{array}{ll}
    1 & 0
    \end{array}\right]\left[\begin{array}{cc}
    \nu _ {0} & \nu _ {1} \cr
    \nu _ {1} & \nu _ {2}
    \end{array}\right]^{-1}\left[\begin{array}{c}
    1 \cr
    u
    \end{array}\right] K(u)=\frac{\nu _ {2}-\nu _ {1} u}{\nu _ {0} \nu _ {2}-\nu _ {1}^{2}} K(u) .
$$

Define its second moment

$$
    \sigma _ {K^{\ast}}^{2}=\int _ {0}^{\infty} u^{2} K^{\ast}(u) d u=\frac{\nu _ {2}^{2}-\nu _ {1} \nu _ {3}}{\nu _ {0} \nu _ {2}-\nu _ {1}^{2}}
$$

and roughness

$$
    R _ {K}^{\ast}=\int _ {0}^{\infty} K^{\ast}(u)^{2} d u=\frac{\nu _ {2}^{2} \pi _ {0}-2 \nu _ {1} \nu _ {2} \pi _ {1}+\nu _ {1}^{2} \pi _ {2}}{\left(\nu _ {0} \nu _ {2}-\nu _ {1}^{2}\right)^{2}} .
$$

**Note (addendum).** Mathematical completion: Under `Definition 19.1`, all half-line moments $\nu _ {j} = \int _ {0}^{\infty} u^{j}K(u)\thinspace du$ ($j \ge 0$, with $\nu _ {0} = \frac{1}{2}$) and $\pi _ {j} = \int _ {0}^{\infty} u^{j}K(u)^{2}\thinspace du \le \bar{K}\nu _ {j}$ are finite, and the matrix

$$
    𝑵 _ {0} := \begin{pmatrix} \nu _ {0} & \nu _ {1} \cr \nu _ {1} & \nu _ {2} \end{pmatrix}
$$

is strictly positive definite for *every* kernel satisfying `Definition 19.1`: since $K \ge 0$ and $\nu _ {0} = \frac{1}{2} \gt 0$, $K$ cannot vanish a.e. or concentrate on a single point, so strict Cauchy–Schwarz on $([0, \infty), K(u)\thinspace du)$ gives $\det 𝑵 _ {0} = \nu _ {0}\nu _ {2} - \nu _ {1}^{2} = \frac{1}{2}\int _ {0}^{\infty}\int _ {0}^{\infty}(u - v)^{2}K(u)K(v)\thinspace du\thinspace dv \gt 0$, ensuring $K^{\ast}(u)$, $\sigma _ {K^{\ast}}^{2}$, and $R _ {K}^{\ast} \gt 0$ are always well-defined without division by zero. On $[0, \infty)$, the projected equivalent kernel $K^{\ast}(u)$ satisfies $\int _ {0}^{\infty} K^{\ast}(u)\thinspace du = \frac{\nu _ {2}\nu _ {0} - \nu _ {1}^{2}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}} = 1$ and $\int _ {0}^{\infty} u K^{\ast}(u)\thinspace du = \frac{\nu _ {2}\nu _ {1} - \nu _ {1}\nu _ {2}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}} = 0$ (hence takes negative values for $u \gt \nu _ {2}/\nu _ {1}$ on $\mathop{\mathrm{supp}}\nolimits(K){}$). Crucially for Lean formalization, despite the squared-looking symbol $\sigma _ {K^{\ast}}^{2}$, the quantity $\sigma _ {K^{\ast}}^{2} = \int _ {0}^{\infty} u^{2}K^{\ast}(u)\thinspace du = \frac{\nu _ {2}^{2} - \nu _ {1}\nu _ {3}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}}$ is **strictly negative** for every kernel satisfying `Definition 19.1`, because strict Cauchy–Schwarz applied to $u^{1/2}$ and $u^{3/2}$ under $K(u)\thinspace du$ gives $\nu _ {2} = \int _ {0}^{\infty} u^{1/2}\cdot u^{3/2}K(u)\thinspace du \lt (\int _ {0}^{\infty} u K(u)\thinspace du)^{1/2}(\int _ {0}^{\infty} u^{3}K(u)\thinspace du)^{1/2} = (\nu _ {1}\nu _ {3})^{1/2}$, i.e. $\nu _ {2}^{2} - \nu _ {1}\nu _ {3} \lt 0$ (for instance, $\sigma _ {K^{\ast}}^{2} = -\frac{1}{2}$ for Rectangular, $-\frac{3}{5}$ for Triangular, $-\frac{11}{19}$ for Epanechnikov, and $\frac{\pi - 4}{\pi - 2} \approx -0.7519$ for Gaussian).

**Note.** Section 19.10 Estimation at a Boundary. Source passage: Ch_19/Ch_19.md, lines 411-435; manuscript p. 684.

---

### Theorem 19.6

**Depends on:** Assumption 19.1, Definition (19.4 local linear estimator), Definition (19.10 one-sided limits), Definition (19.10 boundary projected kernel and moments), Theorem 19.5

**Regime.** i.i.d. sample with compact support S = [x_low, x_high] and one-sided boundary regularity at lower boundary; inherited: Assumption 19.1, Theorem 19.5, Definition (19.10 boundary projected kernel and moments)

**Delivers.** O(h^2) conditional asymptotic bias and O((nh)^{-1}) conditional asymptotic variance of the local linear estimator at a boundary point

**Statement.**
**Theorem 19.6** Under the assumptions of Theorem 19.5, at a boundary point $\underline{x}$

1. $𝔼\left[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿\right]=m(\underline{x})+\frac{h^{2} m^{\prime \prime}(\underline{x}) \sigma _ {K^{\ast}}^{2}}{2}+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)$
2. $\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿\right]=\frac{R _ {K}^{\ast} \sigma^{2}(\underline{x})}{f(\underline{x}) n h}+o _ {p}\left(\frac{1}{n h}\right)$

**Proof.** Not proved in source. The book says: "We summarize the results without derivation (as they are more technically challenging) and instead refer interested readers to Cheng, Fan and Marron (1997) and Imbens and Kalyahnaraman (2012)."

**Note (addendum).** Mathematical completion (omitted proof of boundary LL bias and variance; Triangular-kernel optimality cited): Write $m(\underline{x}) = m(\underline{x}+)$, $m''(\underline{x}) = m''(\underline{x}+)$, $f(\underline{x}) = f(\underline{x}+) \gt 0$, and $\sigma^{2}(\underline{x}) = \sigma^{2}(\underline{x}+)$, assuming $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. on $S = [\underline{x}, \bar{x}]$ ($\underline{x} \lt \bar{x}$), $h \to 0$, $nh \to \infty$, $K$ satisfies `Definition 19.1` (with compact support $[-a, a]$, or bounded $m, f, \sigma^{2}$ on $S$), and $m \in C^{2}([\underline{x}, \underline{x} + \delta])$, $f, \sigma^{2} \in C^{0}([\underline{x}, \underline{x} + \delta])$ (existence of $f'(\underline{x}+)$ is not even required for local linear regression!). *Proof* (Ruppert and Wand (1994, Theorem 2.2); Cheng, Fan, and Marron (1997, Theorem 1)): Set $𝑨 _ {h} := \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} := (X _ {i} - \underline{x})/h \ge 0$. For $j \in \lbrace0, 1, 2, 3\rbrace$, $\widehat{\nu} _ {j} := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})$ satisfies $𝔼[\widehat{\nu} _ {j}] = \int _ {0}^{(\bar{x}-\underline{x})/h} u^{j}K(u)f(\underline{x} + hu)\thinspace du = f(\underline{x}+)\nu _ {j} + o(1)$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\nu} _ {j}] \le (nh)^{-1}\int _ {0}^{(\bar{x}-\underline{x})/h} u^{2j}K(u)^{2}f(\underline{x} + hu)\thinspace du = O((nh)^{-1}) \to 0$, so

$$
    𝑺 _ {n} := (nh)^{-1}𝑨 _ {h}^{-1}𝒁^{\prime}𝑲𝒁𝑨 _ {h}^{-1} = \begin{pmatrix} \widehat{\nu} _ {0} & \widehat{\nu} _ {1} \cr \widehat{\nu} _ {1} & \widehat{\nu} _ {2} \end{pmatrix} \xrightarrow{p} f(\underline{x}+)𝑵 _ {0}
$$

with

$$
    𝑵 _ {0} = \begin{pmatrix} \nu _ {0} & \nu _ {1} \cr \nu _ {1} & \nu _ {2} \end{pmatrix} \gt 0
$$

($\det 𝑵 _ {0} = \nu _ {0}\nu _ {2} - \nu _ {1}^{2} \gt 0$). (1) *Bias*: On $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ ($ℙ \to 1$), Taylor's expansion $m(X _ {i}) = m(\underline{x}+) + m'(\underline{x}+)h U _ {i} + \frac{1}{2}m''(\underline{x}+)h^{2}U _ {i}^{2} + r _ {i}$ (where $\sup _ {0 \le X _ {i}-\underline{x} \le ah}\vert r _ {i}\vert/(h^{2}U _ {i}^{2}) \to 0$ by right-continuity of $m''$ at $\underline{x}$) and exact finite-sample linear reproduction $(𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁(m(\underline{x}+), m'(\underline{x}+))^{\prime} = (m(\underline{x}+), m'(\underline{x}+))^{\prime}$ annihilate $m'(\underline{x}+)h U _ {i}$ identically, leaving $𝔼[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿] - m(\underline{x}+) = \frac{1}{2}h^{2}m''(\underline{x}+)e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{\nu} _ {2}, \widehat{\nu} _ {3})^{\prime} + o _ {p}(h^{2})$. By `Theorem 6.6`, $e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{\nu} _ {2}, \widehat{\nu} _ {3})^{\prime} \xrightarrow{p} e _ {1}^{\prime}𝑵 _ {0}^{-1}(\nu _ {2}, \nu _ {3})^{\prime} = \frac{\nu _ {2}^{2} - \nu _ {1}\nu _ {3}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}} = \sigma _ {K^{\ast}}^{2}$, proving Part 1 (with stochastic design remainder $O _ {p}(h^{2}/\sqrt{nh}) = o _ {p}(\sqrt{h/n}){}$). (2) *Variance*: By `Result (19.16 exact conditional variance of local polynomial estimator)`, $nh\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{LL}}(\underline{x}) \mid 𝑿] = e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1}$, where

$$
    𝑻 _ {n} := (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})^{2}\sigma^{2}(X _ {i})\begin{pmatrix} 1 & U _ {i} \cr U _ {i} & U _ {i}^{2} \end{pmatrix}
$$

satisfies

$$
    𝔼[𝑻 _ {n}] = \sigma^{2}(\underline{x}+)f(\underline{x}+)\begin{pmatrix} \pi _ {0} & \pi _ {1} \cr \pi _ {1} & \pi _ {2} \end{pmatrix} + o(1) =: \sigma^{2}(\underline{x}+)f(\underline{x}+)\boldsymbol{\Pi} _ {0} + o(1)
$$

and $\mathop{\mathrm{var}}\nolimits[(𝑻 _ {n}) _ {ab}] = O((nh)^{-1})$; hence `Theorem 6.6` gives $e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1} \xrightarrow{p} \frac{\sigma^{2}(\underline{x}+)}{f(\underline{x}+)}e _ {1}^{\prime}𝑵 _ {0}^{-1}\boldsymbol{\Pi} _ {0}𝑵 _ {0}^{-1}e _ {1} = \frac{R _ {K}^{\ast}\sigma^{2}(\underline{x}+)}{f(\underline{x}+)}$, proving Part 2 (at the upper boundary $\bar{x}$, $t = -u \ge 0$ flips the odd signs $\nu _ {1} \mapsto -\nu _ {1}$, $\nu _ {3} \mapsto -\nu _ {3}$, $\pi _ {1} \mapsto -\pi _ {1}$ in pairs, leaving both $\sigma _ {K^{\ast}}^{2}$ and $R _ {K}^{\ast}$ unchanged!). Finally, for the post-theorem claim of Cheng, Fan, and Marron (1997, Theorem 2), minimizing boundary AMSE at its optimal bandwidth minimizes the scale-invariant functional $(R _ {K}^{\ast})^{4}\vert\sigma _ {K^{\ast}}^{2}\vert^{2}$; for the Triangular kernel the boundary kernel on $[0, 1]$ is, up to the bandwidth normalization of `Definition 19.2`, $K^{\ast}(u) = 6(1 - u)(1 - 2u)$, which satisfies $\int _ {0}^{1}K^{\ast}(u)\thinspace du = 1$, $\int _ {0}^{1}uK^{\ast}(u)\thinspace du = 0$, $\int _ {0}^{1}u^{2}K^{\ast}(u)\thinspace du = -\frac{1}{10}$ and $\int _ {0}^{1}K^{\ast}(u)^{2}\thinspace du = \frac{24}{5}$, with a single sign change at $u = \frac{1}{2}$ (in general the sign change of $K^{\ast} \propto (\nu _ {2} - \nu _ {1}u)K$ is at $\nu _ {2}/\nu _ {1}$, which depends on $K$); that it uniquely minimizes this scale-invariant functional among nonnegative kernels is the content of Cheng, Fan, and Marron (1997, Theorem 2) and is not re-derived here.

**Note.** The discussion following Theorem 19.6 observes (citing Cheng, Fan, and Marron, 1997) that minimizing boundary AIMSE requires $K^\ast(u)$ to be quadratic on $[0, \infty)$, making the Triangular kernel optimal for local linear estimation at a boundary. Section 19.10 Estimation at a Boundary. Source passage: Ch_19/Ch_19.md, lines 437-440; manuscript p. 684.

**Note (references).** (1) Cheng, Ming-Yen, Jianqing Fan and J.S. Marron (1997): “On automatic boundary corrections,” *The Annals of Statistics*, 25, 1691-1708. · [DOI 10.1214/aos/1031594737](https://doi.org/10.1214/aos/1031594737) (2) Imbens, Guido W., and Karthik Kalyanaraman (2012): “Optimal bandwidth choice for the regression discontinuity estimator,” *Review of Economic Studies*, 79, 933-959. · [DOI 10.1093/restud/rdr043](https://doi.org/10.1093/restud/rdr043) (3) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BoundaryLimits.lean#L523-L614)

---

### Definition (19.11 nonparametric residuals and leave-one-out prediction errors)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.3 Nadaraya-Watson estimator)

**Statement.**
Given any nonparametric regression estimator $\widehat{m}(x)$ the fitted regression at $x=X _ {i}$ is $\widehat{m}\left(X _ {i}\right)$ and the fitted residual is $\widehat{e} _ {i}=Y _ {i}-\widehat{m}\left(X _ {i}\right)$. As a general rule, but especially when the bandwidth $h$ is small, it is hard to view $\widehat{e} _ {i}$ as a good measure of the fit of the regression. For the NW and LL estimators, as $h \rightarrow 0$ then $\widehat{m}\left(X _ {i}\right) \rightarrow Y _ {i}$ and therefore $\widehat{e} _ {i} \rightarrow 0$. This is clear overfitting as the true error $e _ {i}$ is not zero. In general, because $\widehat{m}\left(X _ {i}\right)$ is a local average which includes $Y _ {i}$, the fitted value will be necessarily close to $Y _ {i}$ and the residual $\widehat{e} _ {i}$ small, and the degree of this overfitting increases as $h$ decreases.

A standard solution is to measure the fit of the regression at $x=X _ {i}$ by re-estimating the model excluding the $i^{t h}$ observation. Let $\widetilde{m} _ {-i}(x)$ be the leave-one-out nonparametric estimator computed without observation $i$. For example, for Nadaraya-Watson regression, this is

$$
    \widetilde{Y} _ {i}=\widetilde{m} _ {-i}(x)=\frac{\sum _ {j \neq i} K\left(\frac{X _ {j}-x}{h}\right) Y _ {j}}{\sum _ {j \neq i} K\left(\frac{X _ {j}-x}{h}\right)} .
$$

Notationally, the $\text{"}-i$" subscript is used to indicate that the $i^{t h}$ observation is omitted.

The leave-one-out predicted value for $Y _ {i}$ at $x=X _ {i}$ is $\widetilde{Y} _ {i}=\widetilde{m} _ {-i}\left(X _ {i}\right)$ and the leave-one-out prediction error is

$$
    \widetilde{e} _ {i}=Y _ {i}-\widetilde{Y} _ {i} . \qquad (19.10)
$$

**Note (printed slip).** The display for the leave-one-out Nadaraya-Watson estimator writes $\widetilde{Y} _ i = \widetilde{m} _ {-i}(x) = \dots$ at an arbitrary evaluation point $x$, whereas $\widetilde{Y} _ i = \widetilde{m} _ {-i}(X _ i)$ is defined at $x = X _ i$ immediately below; read $\widetilde{m} _ {-i}(x) = \dots$ in the display.

**Note (addendum).** Mathematical completion (leave-one-out leverage shortcut identity): Although computing $\widetilde{m} _ {-i}(X _ {i})$ appears to require $n$ separate nonparametric fits of size $n - 1$, every $\text{degree-}p$ local polynomial estimator ($p \ge 0$, including Nadaraya–Watson at $p = 0$ and local linear at $p = 1$) satisfies the exact finite-sample leverage shortcut $\widetilde{e} _ {i} = \frac{\widehat{e} _ {i}}{1 - w _ {ii}}$ from a single full-sample fit! *Proof*: Fix $i \in \lbrace1, \dots, n\rbrace$ and evaluate at $x = X _ {i}$. Writing $K _ {j i} := K((X _ {j} - X _ {i})/h)$ and $Z _ {ji} := (1, X _ {j} - X _ {i}, \dots, (X _ {j} - X _ {i})^{p}/p!)^{\prime}$, observe that at $j = i$ we have $X _ {i} - X _ {i} = 0$, so $Z _ {ii} = e _ {1} = (1, 0, \dots, 0)^{\prime}$ and $K _ {i i} = K(0)$. Thus the full-sample moment matrix $𝑴 _ {i} := \sum _ {j=1}^{n} K _ {ji}Z _ {ji}Z _ {ji}^{\prime}$ and leave-one-out moment matrix $𝑴 _ {i,-i} := \sum _ {j \ne i} K _ {ji}Z _ {ji}Z _ {ji}^{\prime}$ differ by the rank-one matrix $𝑴 _ {i} - 𝑴 _ {i,-i} = K(0)e _ {1}e _ {1}^{\prime}$, and the own-observation smoother weight (leverage) in $\widehat{m}(X _ {i}) = \sum _ {j=1}^{n} w _ {ij}Y _ {j}$ is $w _ {ii} = K(0)e _ {1}^{\prime}𝑴 _ {i}^{-1}e _ {1}$. By the matrix determinant lemma, $\det 𝑴 _ {i,-i} = (1 - w _ {ii})\det 𝑴 _ {i}$, so when $𝑴 _ {i} \gt 0$, $𝑴 _ {i,-i}$ is invertible if and only if $w _ {ii} \lt 1$. Whenever $𝑴 _ {i} \gt 0$ and $w _ {ii} \lt 1$, left-multiplying the normal-equation identity $𝑴 _ {i}\widehat{\beta} _ {\mathrm{LP}}(X _ {i}) = \sum _ {j \ne i} K _ {ji}Z _ {ji}Y _ {j} + K(0)e _ {1}Y _ {i} = (𝑴 _ {i} - K(0)e _ {1}e _ {1}^{\prime})\widetilde{\beta} _ {\mathrm{LP},-i}(X _ {i}) + K(0)e _ {1}Y _ {i}$ by $e _ {1}^{\prime}𝑴 _ {i}^{-1}$ yields $\widehat{m}(X _ {i}) = (1 - w _ {ii})\widetilde{m} _ {-i}(X _ {i}) + w _ {ii}Y _ {i}$; subtracting both sides from $Y _ {i}$ gives $\widehat{e} _ {i} = (1 - w _ {ii})\widetilde{e} _ {i}$, hence $\widetilde{e} _ {i} = \widehat{e} _ {i}/(1 - w _ {ii})$. For Nadaraya–Watson, $w _ {ii} = K(0)/\sum _ {j=1}^{n} K((X _ {j} - X _ {i})/h) \in [0, 1]$, which approaches ${1}$ as $h \to 0$ (for distinct $X _ {j}$, $K(0) \gt 0$, and $\lim _ {\vert u\vert\to\infty}K(u) = 0$), algebraically driving $\widehat{e} _ {i} = (1 - w _ {ii})\widetilde{e} _ {i} \to 0$ while leaving $\widetilde{e} _ {i}$ non-vanishing.

**Note.** Section 19.11 Nonparametric Residuals and Prediction Errors. Source passage: Ch_19/Ch_19.md, lines 453-467; manuscript p. 685.

---

[Previous part](part_02.md) · [Next part](part_04.md)
