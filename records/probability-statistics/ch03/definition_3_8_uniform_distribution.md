[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.8 uniform distribution)

**Depends on:** none

**Statement.**
A **Uniform** random variable, typically written $U[a, b]$, has density

$$
    \begin{gathered}
    f(x \mid a, b)=\frac{1}{b-a}, \quad a \leq x \leq b
    \end{gathered}
$$

**Note (addendum).** Mathematical completion: Requires finite real endpoints satisfying $-\infty \lt a \lt b \lt \infty$ (if $a = b$ the denominator $b - a$ vanishes and the limit law is the Dirac point mass at $a$ with no Lebesgue density, while if $a \gt b$ then $f(x \mid a, b) \lt 0$ violates Theorem 2.3), together with $f(x \mid a, b) = 0$ for $x \notin [a, b]$ (Johnson, Kotz, and Balakrishnan (1995, Chapter 26)). Under $a \lt b$, $f(x \mid a, b) \ge 0$ everywhere and $\int _ {-\infty}^{\infty} f(x \mid a, b)\thinspace dx = \int _ {a}^{b} \frac{1}{b-a}\thinspace dx = 1$, with continuous CDF $F(x \mid a, b) = 0$ for $x \lt a$, $(x - a)/(b - a)$ for $a \le x \le b$, and ${1}$ for $x \gt b$ (including or excluding the Lebesgue-null endpoints $\lbrace a, b\rbrace$ defines the identical probability measure, and for $U \sim U[0, 1]$ and any CDF $G$, $G^{-1}(U) := \sup\lbrace y : G(y) \lt U\rbrace$ has law $G$ by Bass (2024, Proposition 21.2)).

**Note.** Section 3.8 Uniform Distribution. Source passage: Ch_03/Ch_03.md, lines 177-183; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)
