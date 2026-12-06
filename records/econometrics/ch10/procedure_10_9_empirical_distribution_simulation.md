[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.9 empirical distribution simulation)

**Depends on:** Definition (10.9 bootstrap distribution), Procedure (10.6 nonparametric bootstrap)

**Statement.**
The bootstrap's second clever idea is to estimate $G _ {n}^{\ast}$ by simulation. This is the bootstrap algorithm described in the previous sections. The essential idea is that simulation from $F _ {n}$ is sampling with replacement from the original data, which is computationally simple. Applying the estimation formula for $\widehat{\theta}$ we obtain i.i.d. draws from the distribution $G _ {n}^{\ast}(u)$. By making a large number $B$ of such draws we can estimate any feature of $G _ {n}^{\ast}$ of interest. The bootstrap combines these two ideas: (1) estimate $G _ {n}(u, F)$ by $G _ {n}\left(u, F _ {n}\right)$; (2) estimate $G _ {n}\left(u, F _ {n}\right)$ by simulation. These ideas are intertwined. Only by considering these steps together do we obtain a feasible method.

**Note (addendum).** Mathematical completion: Well-posedness of step 1 for vector observations $Y _ i \in ℝ^m$ with $m \ge 2$ treats $F _ n$ as the empirical probability measure $P _ n = \frac{1}{n}\sum _ {i=1}^n \delta _ {Y _ i}$ rather than via univariate inverse-CDF sampling (which applies directly only when $m = 1$, where $U^\ast \sim \mathop{\mathrm{Uniform}}\nolimits(0,1)$ mapped through $F _ n^{-1}(U^\ast) = Y _ {( \lceil n U^\ast \rceil )}$ generates an exact draw from $P _ n$). Conditionally on $𝒳 _ n$, the empirical distribution of the $B$ simulated values $\lbrace\widehat{\theta} _ b^\ast\rbrace _ {b=1}^B$ converges almost surely ($P^\ast$-a.s.) and uniformly on $ℝ$ (for $q = 1$) to $G _ n(\cdot, F _ n)$ as $B \to \infty$ by `hansen_2022_probabilitystatistics :: Theorem 18.1` applied on the conditional space $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$.

**Note.** Section 10.9 The Bootstrap Distribution. Source passage: Ch_10/Ch_10.md, lines 429-429; manuscript p. 268.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
