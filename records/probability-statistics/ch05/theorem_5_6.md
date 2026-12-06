[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.6

**Depends on:** Definition 5.1, Theorem 5.4, Definition A.9

**Regime.** Standard normal variable and positive integer m. No additional moment condition is stated.

**Delivers.** Even moments in double-factorial form.

**Statement.**
**Theorem 5.6** For any positive integer $m, 𝔼\left[Z^{2 m}\right]=(2 m-1)!!$

**Proof.**
From Theorem 5.4 or by sequential integration by parts we can calculate the even moments of $Z$.

**Note (addendum).** Mathematical completion: Executing both sketched proof routes rigorously (`hansen_2022_econometrics :: Theorem 5.1`): (1) *Via `Theorem 5.4`*: Setting $r = 2m$ ($m \in ℤ _ {\ge 1}$) in `Theorem 5.4` gives $𝔼[Z^{2m}] = \frac{2^{m}}{\sqrt{\pi}}\Gamma\bigl(m + \frac{1}{2}\bigr)$, and iterating item 2 of `Theorem A.28` $m$ times from $\Gamma(1/2) = \sqrt{\pi}$ (item 5 of `Theorem A.28`) together with `Definition A.9` yields $\Gamma\bigl(m + \frac{1}{2}\bigr) = \bigl(m - \frac{1}{2}\bigr)\bigl(m - \frac{3}{2}\bigr)\cdots\frac{1}{2}\Gamma\bigl(\frac{1}{2}\bigr) = \frac{(2m - 1)!!}{2^{m}}\sqrt{\pi}$, whence $𝔼[Z^{2m}] = (2m - 1)!!$. (2) *Via Gaussian integration by parts* (Chen, Goldstein, and Shao (2011, Lemma 2.1)): Using $\phi'(x) = -x\phi(x)$ and $\lim _ {\vert x\vert \to \infty}x^{2m-1}\phi(x) = 0$, applying `Theorem A.21` on $[-A, A]$ and letting $A \to \infty$ gives $𝔼[Z^{2m}] = \int _ {-\infty}^{\infty}x^{2m-1}(-\phi'(x))\thinspace dx = (2m - 1)𝔼[Z^{2m-2}]$ for $m \ge 1$, which by induction from $𝔼[Z^{0}] = 1$ (`Theorem 5.1`) yields $(2m - 1)(2m - 3)\cdots 1 = (2m - 1)!!$ (also matching the coefficient of $t^{2m}/(2m)!$ in $M _ {Z}(t) = \exp(t^{2}/2) = \sum _ {m=0}^{\infty}\frac{t^{2m}}{2^{m}m!}$ from `Theorem 5.3`, since $\frac{(2m)!}{2^{m}m!} = (2m - 1)!!$).

**Note.** The preceding sentence gives two routes to the formula, using Theorem 5.4 or repeated integration by parts. Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 68-68; proof lines 66-66; manuscript p. 114.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L274-L290)
