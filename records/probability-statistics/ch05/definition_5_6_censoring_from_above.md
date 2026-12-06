[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Definition (5.6 censoring from above)

**Depends on:** none

**Statement.**
We define **censoring from above** as

$$
    X^{\ast}= \begin{cases}X & \text { if } X \leq c \cr c & \text { if } X\gt c .\end{cases}
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto \min(x, c) = -\max(-x, -c)$ is ${1}$-Lipschitz on $ℝ$, $X^{\ast} = \min(X, c)$ is Borel measurable and satisfies the exact reflection duality $X^{\ast} = -(-X) _ {\ast}$ at threshold $-c$. When $X \sim \mathrm{N}(\mu, \sigma^{2})$ with ${\sigma \gt 0}$ and $c^{\ast} = (c - \mu)/\sigma$, $ℙ _ {X^{\ast}}$ on $((-\infty, c], ℬ((-\infty, c]))$ has Lebesgue decomposition $(1 - \Phi(c^{\ast}))\delta _ {c} + [\sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1} _ {(-\infty, c)}(x)]\thinspace dx$ with Radon–Nikodym density $f _ {X^{\ast}}(x) = (1 - \Phi(c^{\ast}))\mathbb{1}\lbrace x = c\rbrace + \sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1}\lbrace x \lt c\rbrace$ relative to $\delta _ {c} + \lambda _ {\mathrm{Leb}}\vert _ {(-\infty, c)}$ (`hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`).

**Note.** Here X is a random variable and c is the censoring cutoff from the preceding definition. Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 180-184; manuscript p. 117.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
