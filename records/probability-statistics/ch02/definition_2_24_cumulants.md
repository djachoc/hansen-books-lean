[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.24 cumulants)

**Depends on:** Definition (2.24 cumulant generating function)

**Statement.**
Since $M(0)=1$ we see $K(0)=0$. Expanding as a power series we obtain

$$
    K(t)=\sum _ {r=1}^{\infty} \kappa _ {r} \frac{t^{r}}{r!}
$$

where

$$
    \kappa _ {r}=K^{(r)}(0)
$$

is the $r^{t h}$ derivative of $K(t)$, evaluated at $t=0$. The constants $\kappa _ {r}$ are known as the **cumulants** of the distribution. Note that $\kappa _ {0}=K(0)=0$ since $M(0)=1$.

**Note (addendum).** Mathematical completion: Defining $\kappa _ {r} = K^{(r)}(0)$ for all $r \ge 1$ via the MGF requires $M(t) \lt \infty$ on an open neighborhood $(-t _ {0}, t _ {0})$ ($t _ {0} \gt 0$), so that $M$ is $C^{\infty}$ with $M(0) = 1 \gt 0$ (hence $K = \log M$ is $C^{\infty}$ near ${0}$). Even without an MGF, whenever $𝔼\vert X\vert^{p} \lt \infty$ ($p \ge 1$), the characteristic function $C _ {X}(t) = 𝔼[e^{i t X}]$ is $p$ times differentiable with $C _ {X}(0) = 1$, so the finite-order cumulants $\kappa _ {1}, \ldots, \kappa _ {p}$ are defined via Faà di Bruno's chain rule as $\kappa _ {r} := (-i)^{r}\frac{d^{r}}{dt^{r}}\big\vert _ {t=0}\log C _ {X}(t)$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.1.1)) and satisfy Bikjalis's inequality $\vert\kappa _ {p}\vert \le (p - 1)!\thinspace 𝔼\vert X\vert^{p}$ when $𝔼[X] = 0$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.1.3)). Crucially, cumulants are *additive under independence* and *semi-invariant*: if $X$ and $Y$ are independent (Bass (2024, Theorem 21.10), Bass (2024, Proposition 21.38), and Theorem 4.6) with $M _ {X}(t), M _ {Y}(t) \lt \infty$ on $(-t _ {0}, t _ {0})$ (or $𝔼\vert X\vert^{p}, 𝔼\vert Y\vert^{p} \lt \infty$ via $\log C _ {X+Y}(t) = \log C _ {X}(t) + \log C _ {Y}(t)$ near ${0}$), differentiating $K _ {X+Y}(t) = K _ {X}(t) + K _ {Y}(t)$ $r$ times at $t = 0$ (Theorem A.11) proves $\kappa _ {r}(X + Y) = \kappa _ {r}(X) + \kappa _ {r}(Y)$ for every $r \ge 1$, while differentiating $K _ {a+b X}(t) = a t + K _ {X}(b t)$ yields $\kappa _ {1}(a + bX) = a + b\kappa _ {1}(X)$ and $\kappa _ {r}(a + bX) = b^{r}\kappa _ {r}(X)$ for all $r \ge 2$. Note finally that the Maclaurin series $K(t) = \sum _ {r=1}^{\infty}\kappa _ {r}\frac{t^{r}}{r!}$ need *not* converge on the entire real interval where $M(t) \lt \infty$: because the complex extension $\Phi _ {X}(z) = 𝔼[e^{zX}]$ can vanish off the real axis (for $X \sim \mathrm{Bernoulli}(1/2)$, $\Phi _ {X}(z) = (1 + e^{z})/2$ is entire yet vanishes at $z = \pm i\pi$), $\log\Phi _ {X}(z)$ has branch points at complex zeros of $\Phi _ {X}$, so the series converges on $\vert t\vert \lt \rho$ for $\rho := \sup\lbrace r \in (0, t _ {0}] : \Phi _ {X}(z) \ne 0 \text{ for all } \vert z\vert \lt r\rbrace \gt 0$ ($\rho = \pi$ for $\mathrm{Bernoulli}(1/2){}$).

**Note.** Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1270-1282; manuscript p. 50.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9)
