[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.24 Type I extreme value distribution)

**Depends on:** none

**Statement.**
The **Type I Extreme Value** distribution (also known as the **Gumbel**) takes two forms. The density and distribution functions for the most common case are

$$
    \begin{aligned}
    & f(x)=\exp (-x) \exp (-\exp (-x)), \quad x \in ℝ \cr
    & F(x)=\exp (-\exp (-x)) .
    \end{aligned}
$$

The density and distriubtion functions for the alternative (minimum) case are

$$
    \begin{aligned}
    & f(x)=\exp (x) \exp (-\exp (x)), \quad x \in ℝ \cr
    & F(x)=1-\exp (-\exp (x)) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In the first (maximum / standard Gumbel) form ($\Lambda(x)$ in Resnick (1987, Proposition 0.3); Johnson, Kotz, and Balakrishnan (1995, Chapter 22)), $F(x) = \exp(-e^{-x}) \in (0, 1)$ satisfies Theorem 2.2 with $F'(x) = e^{-x}\exp(-e^{-x}) = f(x) \gt 0$ (unique mode at $x = 0$ and median $-\log(\log 2){}$); the alternative (minimum) form $1 - \exp(-e^{x})$ is the exact law of $-X$ since $ℙ[-X \le x] = 1 - F(-x) = 1 - \exp(-e^{x})$ with derivative $e^{x}\exp(-e^{x}) \gt 0$. Substituting $y = e^{-x} \in (0, \infty)$ ($x = -\log y$, $f(x)\thinspace dx = e^{-y}\thinspace dy$) in the maximum form yields $M _ {X}(t) = \int _ {0}^{\infty} y^{-t}e^{-y}\thinspace dy$, which is finite if and only if $t \lt 1$, where Definition A.20 gives $M _ {X}(t) = \Gamma(1 - t)$ (and $M _ {X}(t) = +\infty$ for $t \ge 1$, while $M _ {-X}(t) = \Gamma(1 + t)$ iff $t \gt -1$ in the minimum form). Differentiating under the integral sign (Theorem 2.17; Resnick (1987, Proposition 2.1), $𝔼[X^{k}] = (-1)^{k}\Gamma^{(k)}(1){}$) yields the Euler–Mascheroni mean $𝔼[X] = -\Gamma'(1) = \gamma _ {\mathrm{Euler}} \approx 0.5772156649$ (`Real.eulerMascheroniConstant` in `Mathlib`; $-\gamma _ {\mathrm{Euler}}$ in the minimum form) and variance $\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{var}}\nolimits[-X] = \frac{d^{2}}{dt^{2}}\log\Gamma(1-t)\big\vert _ {t=0} = \sum _ {n=1}^{\infty} \frac{1}{n^{2}} = \frac{\pi^{2}}{6}$ (via Weierstrass's product $\frac{1}{\Gamma(z)} = ze^{\gamma _ {\mathrm{Euler}} z}\prod _ {n=1}^{\infty}(1 + \frac{z}{n})e^{-z/n}$). Maximum Gumbel errors generate McFadden's multinomial and GEV/nested logit models in companion `hansen_2022_econometrics :: Definition 26.1`, `hansen_2022_econometrics :: Definition 26.2`, and `hansen_2022_econometrics :: Theorem 26.1`.

**Note.** Section 3.24 Extreme Value Distribution. Source passage: Ch_03/Ch_03.md, lines 602-618; manuscript p. 67.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html) (3) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)
