[Econometrics: records](../README.md) / [`exercises_ch19`](README.md)

### Exercise 19.1

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.8 AMSE and AIMSE), Theorem 19.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.1** For kernel regression suppose you rescale $Y$, for example replace $Y$ with ${100} Y$. How should the bandwidth $h$ change? To answer this, first address how the functions $m(x)$ and $\sigma^{2}(x)$ change under rescaling, and then calculate how $\bar{B}$ and $\bar{\sigma}^{2}$ change. Deduce how the optimal $h _ {0}$ changes due to rescaling $Y$. Does your answer make intuitive sense?

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For the rescaled regression $Y^{\ast} = c Y$ and the AIMSE-optimal bandwidth $h _ {0}$ in (19.6) to be well-posed before and after rescaling, assume a nonzero scale factor $c \in ℝ \setminus \lbrace0\rbrace$ (at $c = 0$, both $\bar{B}^{\ast}$ and $\bar{\sigma}^{\ast2}$ vanish and (19.6) is ${0}/0$), the interior smoothness and kernel hypotheses of `Theorem 19.1` and `Theorem 19.2`, and measurable $w : S \to [0, \infty)$ such that $0 \lt \bar{B} \lt \infty$, $0 \lt \bar{\sigma}^{2} \lt \infty$, and $0 \lt R _ {K} \lt \infty$.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1209-1209; manuscript p. 704.
