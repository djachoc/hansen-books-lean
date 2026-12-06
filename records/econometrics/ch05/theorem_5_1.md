[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.1

**Depends on:** Definition (5.2 standard normal distribution), hansen_2022_probabilitystatistics :: Theorem 5.4, hansen_2022_probabilitystatistics :: Theorem 5.6

**Regime.** One standard normal random variable, positive integer order for the even-moment formula and positive real order for absolute moments.

**Delivers.** Moment finiteness, vanishing odd moments, even and absolute moment formulas.

**Statement.**
**Theorem 5.1** If $Z \sim \mathrm{\nobreakspace N}(0,1)$ then

1. All integer moments of $Z$ are finite.
2. All odd moments of $Z$ equal 0.
3. For any positive integer $m$

$$
    𝔼\left[Z^{2 m}\right]=(2 m-1)!!=(2 m-1) \times(2 m-3) \times \cdots \times 1 .
$$

4. For any $r\gt0$

$$
    𝔼\vert Z\vert^{r}=\frac{2^{r / 2}}{\sqrt{\pi}} \Gamma\left(\frac{r+1}{2}\right)
$$

where $\Gamma(t)=\int _ {0}^{\infty} u^{t-1} e^{-u} d u$ is the gamma function.

**Proof.** Not proved in source. The chapter introduction says: “For detail and mathematical proofs see Chapter 5 of Probability and Statistics for Economists.”

**Note (addendum).** Mathematical completion (omitted proof of Theorem 5.1): We prove item 4 first and deduce items 1–3 (`hansen_2022_probabilitystatistics :: Theorem 5.4`, `hansen_2022_probabilitystatistics :: Theorem 5.5`, `hansen_2022_probabilitystatistics :: Theorem 5.6`). (4) For any real $r \gt -1$ (in particular every $r \gt 0$, and $r = 0$ via $\Gamma(1/2) = \sqrt{\pi}$; whereas for $r \le -1$, $𝔼\vert Z\vert^{r} \ge 2\phi(1)\int _ {0}^{1} x^{r}\thinspace dx = +\infty$), evenness $\phi(-x) = \phi(x)$ gives $𝔼\vert Z\vert^{r} = \frac{2}{\sqrt{2\pi}}\int _ {0}^{\infty} x^{r} e^{-x^{2}/2}\thinspace dx$. Applying the $C^{\infty}$ bijection $u = x^{2}/2$ on $(0, \infty)$ ($x = (2u)^{1/2}$, $dx = 2^{-1/2}u^{-1/2}\thinspace du$) yields $𝔼\vert Z\vert^{r} = \frac{\sqrt{2}}{\sqrt{\pi}}\int _ {0}^{\infty} 2^{(r-1)/2} u^{(r+1)/2 - 1} e^{-u}\thinspace du = \frac{2^{r/2}}{\sqrt{\pi}}\Gamma\bigl(\frac{r+1}{2}\bigr) \lt \infty$ since $(r+1)/2 \gt 0$. (1) Setting $r = k \in ℤ _ {\ge 1}$ in item 4 (and $𝔼[Z^{0}] = 1$ at $k = 0$) proves $𝔼\vert Z\vert^{k} \lt \infty$ for all nonnegative integers $k$. (2) For any odd order ${2}m - 1$ ($m \in ℤ _ {\ge 1}$), absolute integrability $𝔼\vert Z\vert^{2m-1} \lt \infty$ from item 1 is essential before invoking symmetry (counterexample: a standard Cauchy variable has an even density yet undefined odd moments); substituting $v = -x$ then gives $\int _ {-\infty}^{0} x^{2m-1}\phi(x)\thinspace dx = -\int _ {0}^{\infty} v^{2m-1}\phi(v)\thinspace dv$, so $𝔼[Z^{2m-1}] = 0$. (3) Setting $r = 2m$ ($m \in ℤ _ {\ge 1}$) in item 4 and iterating $\Gamma(t + 1) = t\Gamma(t)$ $m$ times from $\Gamma(1/2) = \sqrt{\pi}$ (`hansen_2022_probabilitystatistics :: Theorem A.28`) gives $\Gamma\bigl(m + \frac{1}{2}\bigr) = \bigl(m - \frac{1}{2}\bigr)\bigl(m - \frac{3}{2}\bigr)\cdots\frac{1}{2}\sqrt{\pi} = 2^{-m}(2m - 1)!!\sqrt{\pi}$, whence $𝔼[Z^{2m}] = \frac{2^{m}}{\sqrt{\pi}}\cdot 2^{-m}(2m - 1)!!\sqrt{\pi} = (2m - 1)!!$ (equivalently by repeated integration by parts using $\phi'(x) = -x\phi(x){}$).

**Note.** Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 30-42; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L36-L98)
