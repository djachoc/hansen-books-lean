[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.1

**Depends on:** Definition (3.14 Student t distribution), Definition (3.12 standard normal and scaled density notation), Theorem A.28, Theorem A.7

**Regime.** Student $t _ r$ density evaluated at $x$ as $r\to\infty$.

**Delivers.** Pointwise convergence to the standard normal density.

**Statement.**
**Theorem 3.1** As $r \rightarrow \infty, f(x \mid r) \rightarrow \phi(x)$.

**Proof.**
Theorem A.28.6 states

$$
    \lim _ {n \rightarrow \infty} \frac{\Gamma(n+x)}{\Gamma(n) n^{x}}=1 .
$$

Setting $n=r / 2$ and $x=1 / 2$ we find

$$
    \lim _ {r \rightarrow \infty} \frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}=\frac{1}{\sqrt{2 \pi}} .
$$

Using the definition of the exponential function (see Appendix A.4)

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{r}=\exp \left(x^{2}\right) .
$$

Taking the square root we obtain

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{r / 2}=\exp \left(\frac{x^{2}}{2}\right) . \qquad (3.5)
$$

Furthermore,

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{\frac{1}{2}}=1 .
$$

Together

$$
    \lim _ {r \rightarrow \infty} \frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x^{2}}{2}\right)=\phi(x) .
$$

**Note (addendum).** Mathematical completion: Two refinements make the proof rigorous for real $r \to +\infty$ (cf. Gupta and Nagar (1999, Theorem 4.3.4)): (1) Part 6 of Theorem A.28 is stated for $n \to \infty$ (and reuses the symbol $x$, shadowing the density argument $x \in ℝ$), whereas $y = r/2$ need not be an integer; applying Stirling's Approximation (part 8 of Theorem A.28, $\Gamma(y+1) = y\Gamma(y) = \sqrt{2\pi y}(y/e)^{y}(1 + O(y^{-1}))$ as real $y \to +\infty$) gives $\frac{\Gamma(y + a)}{\Gamma(y)y^{a}} = \frac{y}{y+a}(1 + \frac{a}{y})^{y+a+1/2}e^{-a}(1 + O(y^{-1})) \to 1$ for every fixed $a \in ℝ$, so at $y = r/2$ and $a = 1/2$, $\frac{\Gamma((r+1)/2)}{\sqrt{r\pi}\Gamma(r/2)} = \frac{1}{\sqrt{2\pi}}\frac{\Gamma(r/2 + 1/2)}{\Gamma(r/2)(r/2)^{1/2}} \to \frac{1}{\sqrt{2\pi}}$. (2) Similarly, part 2 of Theorem A.7 is stated along integers $n \to \infty$, while for real $r \to +\infty$ and any fixed $x \in ℝ$, continuity of $\exp$ and $\lim _ {u \to 0}\frac{\log(1+u)}{u} = 1$ give $(1 + x^{2}/r)^{r/2} = \exp(\frac{r}{2}\log(1 + x^{2}/r)) \to \exp(x^{2}/2) \gt 0$, whence $(1 + x^{2}/r)^{-(r+1)/2} \to \exp(-x^{2}/2)$. Finally, since $f(\cdot \mid r)$ and $\phi$ are nonnegative densities integrating to ${1}$, writing $\vert f - \phi\vert = 2(\phi - f) _ {+} - (\phi - f)$ with $0 \le (\phi - f(\cdot \mid r)) _ {+} \le \phi \in L^{1}(ℝ)$ and applying Dominated Convergence (Theorem A.26; Bass (2024, Theorem 7.9); Scheffé (1947)) yields $\int _ {-\infty}^{\infty} \vert f(x \mid r) - \phi(x)\vert\thinspace dx \to 0$, $\sup _ {x \in ℝ} \vert F _ {r}(x) - \Phi(x)\vert \to 0$, and $T _ {r} \xrightarrow{d} \mathrm{N}(0, 1)$.

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 330-330; proof lines 660-696; manuscript p. 62.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Scheffé, Henry (1947): “A useful convergence theorem for probability distributions,” *The Annals of Mathematical Statistics*, 18, 434-438. · [DOI 10.1214/aoms/1177730390](https://doi.org/10.1214/aoms/1177730390)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L502-L559)
