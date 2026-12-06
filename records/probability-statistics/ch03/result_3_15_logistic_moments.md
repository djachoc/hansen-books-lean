[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.15 logistic moments)

**Depends on:** Definition (3.15 logistic distribution)

**Regime.** One logistic variable with the distribution function given in Section 3.15.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\pi^{2} / 3 .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of logistic moments and MGF): Since $0 \lt f(x) = \frac{e^{-\vert x\vert}}{(1 + e^{-\vert x\vert})^{2}} \le e^{-\vert x\vert}$ for all $x \in ℝ$, $𝔼[\vert X\vert^{p}] \le 2\int _ {0}^{\infty} x^{p}e^{-x}\thinspace dx = 2\Gamma(p+1) \lt \infty$ for all $p \gt -1$; by Theorem 2.16, $𝔼[X] = 0$. Integrating by parts on $(0, \infty)$ with $dv = f(x)\thinspace dx = -d(1 - F(x))$ (where $1 - F(x) = \frac{e^{-x}}{1+e^{-x}}$ and $\lim _ {x \to \infty} x^{2}(1 - F(x)) = 0$) gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] = 2\int _ {0}^{\infty} x^{2}f(x)\thinspace dx = 4\int _ {0}^{\infty} \frac{xe^{-x}}{1+e^{-x}}\thinspace dx$. For $x \gt 0$, the partial sums $S _ {N}(x) = \sum _ {n=1}^{N} (-1)^{n-1}xe^{-nx} = x\frac{e^{-x} - (-1)^{N}e^{-(N+1)x}}{1+e^{-x}}$ satisfy $\vert S _ {N}(x)\vert \le 2xe^{-x} \in L^{1}(0, \infty)$, so Dominated Convergence (Theorem A.26; Bass (2024, Theorem 7.9)) and the alternating Basel sum $\sum _ {n=1}^{\infty} \frac{(-1)^{n-1}}{n^{2}} = (1 - \frac{2}{4})\sum _ {n=1}^{\infty} \frac{1}{n^{2}} = \frac{1}{2}\cdot\frac{\pi^{2}}{6} = \frac{\pi^{2}}{12}$ yield $\mathop{\mathrm{var}}\nolimits[X] = 4\sum _ {n=1}^{\infty} (-1)^{n-1}\int _ {0}^{\infty} xe^{-nx}\thinspace dx = 4\sum _ {n=1}^{\infty} \frac{(-1)^{n-1}}{n^{2}} = \frac{\pi^{2}}{3}$. Substituting $u = F(x) \in (0, 1)$ ($e^{x} = \frac{u}{1-u}$, $f(x)\thinspace dx = du$) in Definition 2.21 gives $M _ {X}(t) = \int _ {0}^{1} u^{(1+t)-1}(1-u)^{(1-t)-1}\thinspace du$, which is finite if and only if $\vert t\vert \lt 1$, where `Definition (3.20 beta distribution and beta function)` and Euler's reflection formula yield $M _ {X}(t) = B(1+t, 1-t) = \Gamma(1+t)\Gamma(1-t) = \frac{\pi t}{\sin(\pi t)} = 1 + \frac{\pi^{2}}{6}t^{2} + \frac{7\pi^{4}}{360}t^{4} + O(t^{6})$ (${1}$ at $t = 0$, confirming $\mathop{\mathrm{var}}\nolimits[X] = \frac{\pi^{2}}{3}$ and kurtosis $\frac{21}{5} = 4.2$, excess kurtosis ${1.2}$ by Theorem 2.17; Johnson, Kotz, and Balakrishnan (1995, Chapter 23)), and $M _ {X}(t) = +\infty$ for $\vert t\vert \ge 1$.

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 358-363; manuscript p. 62.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L881-L1137)
