[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.15

**Depends on:** Definition 4.14

**Statement.**
**Definition 4.15** The **conditional variance** of $Y$ given $X=x$ is the variance of the conditional distribution $F _ {Y \mid X}(y \mid x)$ and is written as $\mathop{\mathrm{var}}\nolimits[Y \mid X=x]$ or $\sigma^{2}(x)$. It equals

$$
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[(Y-m(x))^{2} \mid X=x\right] .
$$

**Note (addendum).** Mathematical completion: Requires $x$ to be a valid conditioning value ($\pi _ {X}(x) \gt 0$ or $0 \lt f _ {X}(x) \lt \infty$) with $𝔼[Y^{2} \mid X = x] \lt \infty$, which ensures $m(x) = 𝔼[Y \mid X = x]$ is finite and $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] \in [0, \infty)$ (cf. `hansen_2022_econometrics :: Definition 2.1`; whenever $𝔼[Y^{2}] \lt \infty$, applying `Theorem 4.13` to $Y^{2} \ge 0$ shows $𝔼[𝔼[Y^{2} \mid X]] = 𝔼[Y^{2}] \lt \infty$, so $𝔼[Y^{2} \mid X = x] \lt \infty$ for $ℙ _ {X}$-almost every $x$).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 915-919; manuscript p. 97.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
