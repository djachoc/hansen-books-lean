[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.7 gamma sample mean)

**Depends on:** Theorem 8.3, Definition (8.7 approximate normal distribution of the sample mean)

**Statement.**
**Example**: If $X \sim \mathop{\mathrm{gamma}}\nolimits(2,1)$ and $n=500$, then $\bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}(2,1 / 250)$.

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. $\mathop{\mathrm{gamma}}\nolimits(2, 1)$ with density $f(x) = xe^{-x}\mathbb{1}\lbrace x \gt 0\rbrace$; by `Definition A.20`, $\mu = \int _ 0^{\infty} x^2 e^{-x}\thinspace dx = \Gamma(3) = 2$ and $𝔼[X^2] = \int _ 0^{\infty} x^3 e^{-x}\thinspace dx = \Gamma(4) = 6$, so $\sigma^2 = 6 - 2^2 = 2 \lt \infty$ and $\sigma^2/n = 2/500 = 1/250$ by `Theorem 8.3`.

**Note.** Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 169-169; manuscript p. 169.
