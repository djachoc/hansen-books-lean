[Econometrics: records](../README.md) / [`ch19`](README.md)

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
