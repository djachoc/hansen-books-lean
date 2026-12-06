[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.20

**Depends on:** Definition (8.15 inequality-constrained estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.20** Take the model

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    m(x) & =\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {p} x^{p} \cr
    𝔼\left[X^{j} e\right] & =0, \quad j=0, \ldots, p \cr
    g(x) & =\frac{d}{d x} m(x)
    \end{aligned}
$$

with i.i.d. observations $\left(Y _ {i}, X _ {i}\right), i=1, \ldots, n$. The order of the polynomial $p$ is known.

(a) How should we interpret the function $m(x)$ given the projection assumption? How should we interpret $g(x)$? (Briefly)

(b) Describe an estimator $\widehat{g}(x)$ of $g(x)$.

(c) Find the asymptotic distribution of $\sqrt{n}(\widehat{g}(x)-g(x))$ as $n \rightarrow \infty$.

(d) Show how to construct an asymptotic 95\% confidence interval for $g(x)$ (for a single $x$).

(e) Assume $p=2$. Describe how to estimate $g(x)$ imposing the constraint that $m(x)$ is concave.

(f) Assume $p=2$. Describe how to estimate $g(x)$ imposing the constraint that $m(u)$ is increasing on the region $u \in\left[x _ {L}, x _ {U}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume polynomial degree $p \ge 1$ (at $p = 0$, $g(x) \equiv 0$ is degenerate), $𝔼[Y^{4}] \lt \infty$, finite ${4}p$-th regressor moment $𝔼[X^{4p}] \lt \infty$ (so the stacked basis $Z := (1, X, \dots, X^{p})^{\prime} \in ℝ^{p+1}$ satisfies $𝔼\Vert Z\Vert^{4} \lt \infty$), support of $X$ containing at least $p + 1$ distinct points in $ℝ$ (so $𝔼[ZZ^{\prime}] \gt 0$ and $(\beta _ {0}, \dots, \beta _ {p})^{\prime}$ is uniquely identified), and $𝔼[ZZ^{\prime}e^{2}] \gt 0$ so the asymptotic variance of $\widehat{g}(x)$ in parts (c)–(d) is strictly positive at every $x \in ℝ$; in part (f), assume $-\infty \lt x _ {L} \le x _ {U} \lt \infty$.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1194-1217; manuscript p. 220.
