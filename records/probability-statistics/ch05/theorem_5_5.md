[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.5

**Depends on:** Definition 5.1, Result (5.2 standard normal symmetry), Exercise 5.3

**Regime.** Standard normal variable. No additional moment condition is stated.

**Delivers.** Zero expectation and unit variance.

**Statement.**
**Theorem 5.5** The mean and variance of $Z \sim \mathrm{\nobreakspace N}(0,1)$ are $𝔼[Z]=0$ and $\mathop{\mathrm{var}}\nolimits[Z]=1$.

**Proof.**
Since the density is symmetric about zero all odd moments are zero. The density is normalized so that $\mathop{\mathrm{var}}\nolimits[Z]=1$. See Exercise 5.3.

**Note (addendum).** Mathematical completion: Concluding $𝔼[Z^{2k-1}] = 0$ from density symmetry (`Result (2.20 odd moments under symmetry)`) requires establishing absolute integrability $𝔼\vert Z\vert^{2k-1} \lt \infty$ first (counterexample: a standard Cauchy variable in `Theorem 5.24` has an even density yet $𝔼\vert T\vert = +\infty$); here `Theorem 5.4` at $r = 2k - 1$ gives $𝔼\vert Z\vert^{2k-1} \lt \infty$ for all integers $k \ge 1$ (in particular $𝔼\vert Z\vert = \sqrt{2/\pi} \lt \infty$), after which $u = -x$ gives $\int _ {-\infty}^{0}x\phi(x)\thinspace dx = -\int _ {0}^{\infty}u\phi(u)\thinspace du$ and $𝔼[Z] = 0$ (`hansen_2022_econometrics :: Theorem 5.1`). For the omitted proof that $𝔼[Z^{2}] = 1$, using $\phi'(x) = -x\phi(x)$ and `Theorem A.21` on $[-A, A]$ gives $\int _ {-A}^{A}x^{2}\phi(x)\thinspace dx = \int _ {-A}^{A}x(-\phi'(x))\thinspace dx = [-x\phi(x)] _ {-A}^{A} + \int _ {-A}^{A}\phi(x)\thinspace dx$ (the $f(x) = x$ instance of Stein's Gaussian integration-by-parts identity $𝔼[Z f(Z)] = 𝔼[f'(Z)]$ in Chen, Goldstein, and Shao (2011, Lemma 2.1)); since $\lim _ {A \to \infty}A\phi(A) = 0$ and $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = 1$ (`Theorem 5.1`), letting $A \to \infty$ via `Theorem A.26` yields $𝔼[Z^{2}] = 1$ (equivalently, `Theorem 5.4` at $r = 2$ with items 2 and 5 of `Theorem A.28` gives $\frac{2}{\sqrt{\pi}}\Gamma(\frac{3}{2}) = \frac{2}{\sqrt{\pi}}\cdot\frac{1}{2}\sqrt{\pi} = 1$), so $\mathop{\mathrm{var}}\nolimits[Z] = 𝔼[Z^{2}] - (𝔼[Z])^{2} = 1$.

**Note.** The paragraph immediately before the theorem invokes symmetry for the mean and cites Exercise 5.3 for the second moment. Exercise 5.3 is marked UNVERIFIED and supplies the requested second-moment calculation. Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 64-64; proof lines 62-62; manuscript p. 114.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L268-L272)
