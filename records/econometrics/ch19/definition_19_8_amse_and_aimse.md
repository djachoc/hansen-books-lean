[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.8 AMSE and AIMSE)

**Depends on:** Definition (19.6 asymptotic bias and smoothing bias), Definition (19.7 asymptotic variance)

**Statement.**
We define the **asymptotic MSE (AMSE)** of an estimator $\widehat{m}(x)$ as the sum of its squared asymptotic bias and asymptotic variance. Using Theorems 19.1 and 19.2 for the Nadaraya-Watson and local linear estimators, we obtain

$$
    \mathop{\mathrm{AMSE}}\nolimits(x) \stackrel{\text { def }}{=} h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}
$$

where $B(x)=B _ {\mathrm{nw}}(x)$ for the Nadaraya-Watson estimator and $B(x)=B _ {\mathrm{LL}}(x)$ for the local linear estimator. This is the asymptotic MSE for the estimator $\widehat{m}(x)$ for a single point $x$.

A global measure of fit can be obtained by integrating $\mathop{\mathrm{AMSE}}\nolimits(x)$. It is standard to weight the AMSE by $f(x) w(x)$ for some integrable weight function $w(x)$. This is called the **asymptotic integrated MSE (AIMSE)**. Let $S$ be the support of $X$ (the region where $f(x)\gt0$ ).

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

where

$$
    \begin{aligned}
    \bar{B} & =\int _ {S} B(x)^{2} f(x) w(x) d x \cr
    \bar{\sigma}^{2} & =\int _ {S} \sigma^{2}(x) w(x) d x .
    \end{aligned}
$$

The weight function $w(x)$ can be omitted if $S$ is bounded. Otherwise, a common choice is $w(x)=$ $\mathbb{1}\left\lbrace\xi _ {1} \leq x \leq \xi _ {2}\right\rbrace$. An integrable weight function is needed when $X$ has unbounded support to ensure that $\bar{\sigma}^{2}\lt\infty$.

**Note (addendum).** Mathematical completion: Well-posedness of (19.5) requires $n \ge 1$, $h \gt 0$, and a Borel-measurable nonnegative weight function $w : S \to [0, \infty)$ such that both $\bar{B} = \int _ {S} B(x)^{2}f(x)w(x)\thinspace dx \lt \infty$ and $\bar{\sigma}^{2} = \int _ {S} \sigma^{2}(x)w(x)\thinspace dx \lt \infty$. Even when the support $S = [\underline{x}, \bar{x}]$ is compact, omitting $w(x)$ (setting $w(x) \equiv 1$ on $S$) requires two mathematical cautions: (1) if $f(x) \to 0$ at $\partial S$, $\int _ {S} \sigma^{2}(x)\thinspace dx \lt \infty$ requires bounded $\sigma^{2}$ even though $f$ cancels out of $(R _ {K}\sigma^{2}(x)/(nh f(x)))f(x)$, while for Nadaraya–Watson $B _ {\mathrm{nw}}(x)^{2}f(x)$ contains $(f'(x)^{2}/f(x))m'(x)^{2}$ which can fail to be integrable if $f$ vanishes poorly; and (2) for Nadaraya–Watson on $S = [\underline{x}, \bar{x}]$ with $f \gt 0$ up to $\partial S$, `Theorem 19.5` shows that within boundary strips $[\underline{x}, \underline{x} + ah] \cup [\bar{x} - ah, \bar{x}]$ of width $O(h)$, the actual conditional bias is $O(h)$ rather than $O(h^{2})$, contributing $\int _ {\text{boundary}}(O(h))^{2}f(x)\thinspace dx = O(h^{3}) \gg O(h^{4})$ to the exact unweighted $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h)$ unless $w(x)$ vanishes on a neighborhood of $\partial S$ (Härdle and Marron (1985, Condition (A.5))), whereas for local linear regression (`Theorem 19.6`) the boundary bias stays $O(h^{2})$ so the boundary strip contributes only $O(h^{5}) = o(h^{4})$.

**Note.** Section 19.8 AIMSE. Source passage: Ch_19/Ch_19.md, lines 281-304; manuscript p. 679-680.

**Note (references).** (1) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748)
