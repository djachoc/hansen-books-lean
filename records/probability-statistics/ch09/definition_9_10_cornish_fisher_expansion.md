[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition (9.10 Cornish-Fisher expansion)

**Depends on:** Definition (9.8 Edgeworth expansion)

**Statement.**
The previous two sections described expansions for distribution functions. For some purposes it is useful to have similar expansions for the quantiles of the distribution function. Such expansions are known as Cornish-Fisher expansions. Recall, the $\alpha^{th}$ quantile of a continuous distribution $F(x)$ is the solution to $F(q)=\alpha$. Suppose that a statistic $T$ has distribution $G _ {n}(x)=ℙ[T \leq x]$. For any $\alpha \in(0,1)$ its $\alpha^{th}$ quantile $q _ {n}$ is the solution to $G _ {n}\left(q _ {n}\right)=\alpha$. A Cornish-Fisher expansion expresses $q _ {n}$ in terms of the $\alpha^{th}$ normal quantile $q$ plus approximation error terms.

**Note (addendum).** Mathematical completion: Even for a continuous CDF $F$, $F(q) = \alpha$ (`Definition (2.9 quantiles and percentiles)`) has a unique root only if $F$ is strictly increasing at $q$ (true for $\Phi$, since $\Phi'(q) = \phi(q) \gt 0$), and a finite-sample statistic $T$ need not have a continuous CDF $G _ {n}$ (even under Cramér's condition, e.g., mixtures with atoms of size $o(n^{-1})$ or discrete studentized values), so $G _ {n}(q _ {n}) = \alpha$ need not admit an exact solution; well-posedness for every $\alpha \in (0, 1)$ is obtained via the generalized left-continuous quantile $q _ {n}(\alpha) := \inf\lbrace x \in ℝ : G _ {n}(x) \ge \alpha\rbrace$ (Hall (1992, Section 2.5); cf. `hansen_2022_econometrics :: Result (10.20 bootstrap quantile accuracy)`), which always lies in $ℝ$ and satisfies $G _ {n}(q _ {n}(\alpha)-) \le \alpha \le G _ {n}(q _ {n}(\alpha))$ by right-continuity of $G _ {n}$ (Theorem 2.2). Moreover, as proved in Hall (1992, Section 2.5), Cornish-Fisher expansions hold uniformly over compact interior quantile intervals $\alpha \in [\epsilon, 1 - \epsilon]$ ($0 \lt \epsilon \lt 1/2$), but *cannot* hold uniformly over all $\alpha \in (0, 1)$ because for a right-skewed sample mean (${\gamma \gt 0}$), $q + n^{-1/2}\frac{\gamma}{6}(q^{2} - 1) \to +\infty$ as ${\alpha \downarrow 0}$ ($q = \Phi^{-1}(\alpha) \to -\infty$), violating monotonicity.

**Note.** Section 9.10 Cornish-Fisher Expansions. Source passage: Ch_09/Ch_09.md, lines 415-415; manuscript p. 187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
