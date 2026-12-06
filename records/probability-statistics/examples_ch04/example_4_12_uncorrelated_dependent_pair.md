[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.12 uncorrelated dependent pair)

**Depends on:** Definition 4.12, Definition (4.12 uncorrelated random variables)

**Statement.**
For example, suppose that $X \sim U[-1,1]$. Since it is symmetrically distributed about 0 we see that $𝔼[X]=0$ and $𝔼\left[X^{3}\right]=0$. Set $Y=X^{2}$. Then

$$
    \mathop{\mathrm{cov}}\nolimits(X, Y)=𝔼\left[X^{3}\right]-𝔼[X] 𝔼\left[X^{2}\right]=0 .
$$

Thus $X$ and $Y$ are uncorrelated yet are fully dependent! This shows that uncorrelated random variables may be dependent.

**Note (addendum).** Mathematical completion: Because $X \sim U[-1, 1]$ has bounded symmetric density $f _ {X}(x) = \frac{1}{2}\mathbb{1} _ {[-1, 1]}(x)$, all moments of $X$ and $Y = X^{2}$ are finite with $𝔼[X^{2k-1}] = \frac{1}{2}\int _ {-1}^{1} x^{2k-1}\thinspace dx = 0$ (`Theorem 2.16`, $k = 1, 2$), giving $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ (and $\mathop{\mathrm{var}}\nolimits[X] = 1/3 \gt 0$, $\mathop{\mathrm{var}}\nolimits[Y] = 4/45 \gt 0$, so $\mathop{\mathrm{corr}}\nolimits(X, Y) = 0$). Dependence follows directly from `Definition 4.11` at $(x, y) = (-1/2, 1/4)$: $F(-1/2, 1/4) = ℙ[X \le -1/2, X^{2} \le 1/4] = ℙ[X = -1/2] = 0$, whereas $F _ {X}(-1/2)F _ {Y}(1/4) = ℙ[X \le -1/2]ℙ[\vert X\vert \le 1/2] = \frac{1}{4}\cdot\frac{1}{2} = \frac{1}{8} \ne 0$ (the same zero-covariance dependence holds for *any* non-degenerate symmetric distribution with $𝔼[X^{4}] \lt \infty$, notably $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$ in `hansen_2022_econometrics :: Result (2.18 projection error orthogonality)`).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 650-656; manuscript p. 92.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
