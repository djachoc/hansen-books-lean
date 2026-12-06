[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Definition (5.6 censoring from below)

**Depends on:** none

**Statement.**
We now consider censoring. For any random variable $X$ we define **censoring from below** as

$$
    X _ {\ast}=\left\lbrace\begin{array}{ll}
    X & \text { if } X \geq c \cr
    c & \text { if } X\lt c
    \end{array} .\right.
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto \max(x, c) = c\mathbb{1}\lbrace x \lt c\rbrace + x\mathbb{1}\lbrace x \ge c\rbrace$ is ${1}$-Lipschitz on $ℝ$, $X _ {\ast} = \max(X, c)$ is Borel measurable for every real-valued random variable $X$ and $c \in ℝ$ (`Result (2.22 distribution and mean under censoring)`). When $X \sim \mathrm{N}(\mu, \sigma^{2})$ with ${\sigma \gt 0}$ and $c^{\ast} = (c - \mu)/\sigma$, the law $ℙ _ {X _ {\ast}}$ on $([c, \infty), ℬ([c, \infty)))$ is neither purely discrete nor Lebesgue-absolutely continuous, but has Lebesgue decomposition $\Phi(c^{\ast})\delta _ {c} + [\sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1} _ {(c, \infty)}(x)]\thinspace dx$, i.e., Radon–Nikodym density $f _ {X _ {\ast}}(x) = \Phi(c^{\ast})\mathbb{1}\lbrace x = c\rbrace + \sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1}\lbrace x \gt c\rbrace$ with respect to the $\sigma$-finite dominating measure $\delta _ {c} + \lambda _ {\mathrm{Leb}}\vert _ {(c, \infty)}$ (`hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`).

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 171-178; manuscript p. 117.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
