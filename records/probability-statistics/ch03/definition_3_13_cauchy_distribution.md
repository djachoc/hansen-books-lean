[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.13 Cauchy distribution)

**Depends on:** none

**Statement.**
A **Cauchy** random variable has density and distribution function

$$
    \begin{aligned}
    & f(x)=\frac{1}{\pi\left(1+x^{2}\right)}, \quad x \in ℝ \cr
    & F(x)=\frac{1}{2}+\frac{\arctan (x)}{\pi}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Taking the principal branch $\arctan : ℝ \to (-\pi/2, \pi/2)$, which is smooth and strictly increasing with $\lim _ {x \to -\infty} \arctan(x) = -\pi/2$, $\lim _ {x \to +\infty} \arctan(x) = \pi/2$, and $\frac{d}{dx}\arctan(x) = \frac{1}{1+x^{2}}$, it follows immediately that $F(x) = \frac{1}{2} + \frac{\arctan(x)}{\pi}$ satisfies Theorem 2.2 with $F'(x) = f(x) \gt 0$ and $\int _ {-\infty}^{\infty} f(x)\thinspace dx = 1$ (Johnson, Kotz, and Balakrishnan (1994, Chapter 16)). Its quantile function is $F^{-1}(u) = \tan(\pi(u - 1/2))$ on $(0, 1)$, so $X \stackrel{d}{=} \tan(V)$ for $V \sim U[-\pi/2, \pi/2]$ (Samorodnitsky and Taqqu (1994, Proposition 1.7.1)) and $X \stackrel{d}{=} Z _ {1}/Z _ {2}$ for independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$ ($r = 1$ in `Definition (3.14 Student t distribution)`); it is the canonical symmetric ${1}$-stable law $S _ {1}(1, 0, 0)$ with characteristic function $C _ {X}(t) = 𝔼[e^{itX}] = e^{-\vert t\vert}$ (Samorodnitsky and Taqqu (1994, Definition 1.1.6)).

**Note.** Section 3.13 Cauchy Distribution. Source passage: Ch_03/Ch_03.md, lines 295-302; manuscript p. 61.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Samorodnitsky, G. and Taqqu, M.S. (1994). "Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance." Stochastic Modeling. Chapman & Hall, New York. · ISBN 0-412-05171-0
