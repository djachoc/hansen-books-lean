[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 quantile interval)

**Depends on:** Definition 11.2

**Statement.**
While Defintion 11.2 is convenient because it defines quantiles uniquely, it may be more insightful to define the **quantile interval** as the set of solutions to $\alpha=F(q(\alpha))$. To handle this rigorously it is useful to define the left limit version of the probability function $F^{+}(q)=ℙ[X\lt x]$. We can then define the $\alpha^{t h}$ quantile interval as the set of numbers $q$ which satisfy $F^{+}(q) \leq \alpha \leq F(q)$. This equals $\left[q(\alpha), q^{+}(\alpha)\right]$ where $q(\alpha)$ is from Definition 11.2 and $q^{+}(\alpha)=\sup \left\lbrace x: F^{+}(x) \leq \alpha\right\rbrace$. We have the equality $q^{+}(\alpha)=q(\alpha)$ when $F(x)$ is strictly increasing (in both directions) at $q(\alpha)$.

**Note (printed slip).** The left-limit distribution function is printed as F⁺(q) = ℙ[X < x]; read F⁺(q) = ℙ[X < q] (or F⁺(x) = ℙ[X < x]) with the same argument on both sides.

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$ so both $q(\alpha)$ and $q^{+}(\alpha)$ are finite real numbers (at $\alpha = 1$, $q^{+}(1) = +\infty$ if $F^{+}(x) \lt 1$ for all $x \in ℝ$). To prove the asserted identity $\lbrace q \in ℝ : F^{+}(q) \le \alpha \le F(q)\rbrace = [q(\alpha), q^{+}(\alpha)]$: because $F^{+}(x) = ℙ[X \lt x]$ is nondecreasing and left-continuous ($x _ {k} \uparrow x \implies F^{+}(x _ {k}) \uparrow F^{+}(x){}$), the supremum $q^{+}(\alpha) = \sup\lbrace x : F^{+}(x) \le \alpha\rbrace$ is attained with $x \le q^{+}(\alpha) \iff F^{+}(x) \le \alpha$; combining this with $q(\alpha) \le x \iff \alpha \le F(x)$ from right-continuity of $F$ (van der Vaart (1998, Lemma 21.1)) gives $F^{+}(q) \le \alpha \le F(q) \iff q \in [q(\alpha), q^{+}(\alpha)]$. Furthermore, for all $x \lt q(\alpha)$ we have $F^{+}(x) \le F(x) \lt \alpha$, so left-continuity of $F^{+}$ as $x \uparrow q(\alpha)$ gives $F^{+}(q(\alpha)) \le \alpha$ and hence $q(\alpha) \le q^{+}(\alpha)$ (when $𝔼\vert X\vert \lt \infty$, $[q(\alpha), q^{+}(\alpha)]$ equals the exact set of population check-loss minimizers $\arg\min _ {\theta \in ℝ}𝔼[\rho _ {\alpha}(X - \theta)]$ in `hansen_2022_econometrics :: Theorem 24.2`).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 950-950; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
