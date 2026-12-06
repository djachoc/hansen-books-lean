[Econometrics: records](../README.md) / [`ch19`](README.md)

### Assumption 19.1

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.2 binned means estimator)

**Statement.**
**Assumption 19.1**

1. $h \rightarrow 0$.
2. $n h \rightarrow \infty$.
3. $m(x), f(x)$, and $\sigma^{2}(x)$ are continuous in some neighborhood $𝒩$ of $x$.
4. $f(x)\gt0$.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. copies of $(Y, X)$ with $𝔼\vert Y\vert \lt \infty$, $𝔼[e \mid X] = 0$, and $\sigma^{2}(v) = 𝔼[e^{2} \mid X = v]$, $X$ admits a Lebesgue density $f$ at least on an open interval $𝒩 \subset ℝ$ containing the fixed evaluation point $x$, and $h = h _ {n} \gt 0$ ($n \ge 1$) is a deterministic bandwidth sequence satisfying $\lim _ {n\to\infty} h _ {n} = 0$ and $\lim _ {n\to\infty} n h _ {n} = +\infty$ (for example $h _ {n} = c n^{-\gamma}$ with $c \gt 0$ and ${0 \lt \gamma \lt 1}$). Items 3 and 4 require $𝒩$ to be an *open* neighborhood of $x$ on which $m$, $f$, and $\sigma^{2}$ are continuous and $f(x) \gt 0$, which forces $x$ to lie in the topological interior of $\mathop{\mathrm{supp}}\nolimits(X)$ (since continuity of $f$ at $x$ with $f(x) \gt 0$ implies $f(v) \ge f(x)/2 \gt 0$ on $(x - \delta _ {0}, x + \delta _ {0}) \subset 𝒩$); when `Theorem 19.5` and `Theorem 19.6` invoke `Assumption 19.1` at a boundary endpoint $\underline{x}$ or $\bar{x}$ of $S = [\underline{x}, \bar{x}]$, item 3 is interpreted on the relative one-sided neighborhood $[\underline{x}, \underline{x} + \delta _ {0})$ or $(\bar{x} - \delta _ {0}, \bar{x}]$.

**Note.** Maintained throughout Chapter 19 for interior evaluation points $x$, where $f(x)$ is the marginal density of $X$ and $\sigma^2(x) = 𝔼[e^2 \mid X = x]$ is the conditional variance of $e = Y - m(X)$. Section 19.6 Asymptotic Bias. Source passage: Ch_19/Ch_19.md, lines 211-216; manuscript p. 677.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/KernelModel.lean#L35-L48)
