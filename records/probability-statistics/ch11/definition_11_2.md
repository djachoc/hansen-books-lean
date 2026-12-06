[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition 11.2

**Depends on:** none

**Statement.**
**Definition 11.2** For any $\alpha \in(0,1]$ the $\alpha^{t h}$ quantile of a distribution $F(x)$ is $q(\alpha)=\inf \lbrace x: F(x) \geq \alpha\rbrace$.

**Note (addendum).** Mathematical completion: For every $\alpha \in (0, 1)$, $\lim _ {x \to -\infty}F(x) = 0 \lt \alpha \lt 1 = \lim _ {x \to +\infty}F(x)$ (Theorem 2.2) ensures $\lbrace x \in ℝ : F(x) \ge \alpha\rbrace$ is nonempty and bounded below, so $q(\alpha) \in ℝ$ is finite; right-continuity of $F$ implies the infimum is attained with $F(q(\alpha)-) \le \alpha \le F(q(\alpha))$ and establishes the Galois switching equivalence $q(\alpha) \le x \iff \alpha \le F(x)$ for all $x \in ℝ$ (van der Vaart (1998, Lemma 21.1); cf. `hansen_2022_econometrics :: Definition (24.4 quantile and quantile operator)` and `hansen_2022_econometrics :: Theorem 24.2`), with $\alpha \mapsto q(\alpha)$ nondecreasing and left-continuous on $(0, 1)$. Note a subtle correction to the commentary following the definition: exact equality $F(q(\alpha)) = \alpha$ holds iff $\alpha$ lies in the range of $F$ (automatic when $F$ is *continuous* at $q(\alpha){}$), whereas *strict increase* of $F$ alone does not imply $F(q(\alpha)) = \alpha$ if $F$ has jump atoms (for $F(x) = \frac{1}{2}\Phi(x) + \frac{1}{2}\mathbb{1}\lbrace x \ge 0\rbrace$, $F$ is strictly increasing on all of $ℝ$ yet $q(0.5) = 0$ has $F(0) = 0.75 \gt 0.5$; strict increase instead gives $q(F(x)) = x$ for all $x \in ℝ$ by van der Vaart (1998, Lemma 21.1)). At $\alpha = 1$, $q(1) \in ℝ$ is finite if and only if $X$ is bounded above almost surely ($\exists M \in ℝ$ with $F(M) = 1$); otherwise $\lbrace x \in ℝ : F(x) \ge 1\rbrace = \emptyset$ and $q(1) = +\infty$ in $[-\infty, +\infty]$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 909-909; manuscript p. 241.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
