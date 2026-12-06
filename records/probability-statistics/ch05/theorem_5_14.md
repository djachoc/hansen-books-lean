[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.14

**Depends on:** Definition 5.5, Exercise 5.12

**Regime.** Multivariate normal vector X and conformable vector t. No additional moment condition is stated.

**Delivers.** Moment generating function of a multivariate normal vector.

**Statement.**
**Theorem 5.14** The moment generating function of $m \times 1 X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ is $M(t)=𝔼\left[\exp \left(t^{\prime} X\right)\right]=\exp \left[t^{\prime} \mu+\frac{1}{2} t^{\prime} \Sigma t\right]$ where $t$ is $m \times 1$.

**Proof.** Not proved in source. The book says: "For the proof see Exercise 5.12."

**Note (addendum).** Mathematical completion (omitted proof of $M(t) = \exp[t'\mu + \frac{1}{2}t'\Sigma t]$): Valid for every $t \in ℝ^{m}$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite ${\Sigma \ge 0}$, whether invertible or singular (Gupta and Nagar (1999, Theorem 2.3.2); Gupta and Nagar (1999, Theorem 2.4.1); `hansen_2022_econometrics :: Definition (5.3 multivariate normal distribution)`). By `Definition 5.5` (with $m \ge 1$ here denoting the dimension of $X$), $X \stackrel{d}{=} \mu + 𝑩Z$ for some $Z = (Z _ {1}, \dots, Z _ {k})' \sim \mathrm{N}(0, 𝑰 _ {k})$ and $𝑩 \in ℝ^{m \times k}$ satisfying $\Sigma = 𝑩𝑩'$. By `Definition 5.4` and `Result (5.7 product density of independent standard normals)`, $Z _ {1}, \dots, Z _ {k}$ are mutually independent $\mathrm{N}(0, 1)$ random variables. Setting $s = 𝑩't = (s _ {1}, \dots, s _ {k})' \in ℝ^{k}$ gives $t'X = t'\mu + \sum _ {j=1}^{k}s _ {j}Z _ {j}$ and $\sum _ {j=1}^{k}s _ {j}^{2} = s's = t'𝑩𝑩't = t'\Sigma t$; using mutual independence of $\exp(s _ {1}Z _ {1}), \dots, \exp(s _ {k}Z _ {k})$ (`Theorem 4.6`) and `Theorem 5.3` ($𝔼[\exp(s _ {j}Z _ {j})] = \exp(s _ {j}^{2}/2){}$) yields $M(t) = \exp(t'\mu)\prod _ {j=1}^{k}𝔼[\exp(s _ {j}Z _ {j})] = \exp\bigl(t'\mu + \frac{1}{2}\sum _ {j=1}^{k}s _ {j}^{2}\bigr) = \exp\bigl(t'\mu + \frac{1}{2}t'\Sigma t\bigr) \lt \infty$ (and identically $𝔼[\exp(it'X)] = \exp(it'\mu - \frac{1}{2}t'\Sigma t)$ via Bass (2024, Proposition 16.5)).

**Note.** The book defers the proof to Exercise 5.12, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.8 Properties of the Multivariate Normal. Source passage: Ch_05/Ch_05.md, lines 242-242; manuscript p. 118.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/MultivariateNormal.lean#L253-L260)
