[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.2 probability distribution)

**Depends on:** none

**Statement.**
Suppose that we are interested in wage rates in the United States. Since wage rates vary across workers we cannot describe wage rates by a single number. Instead, we can describe wages using a probability distribution. Formally, we view the wage of an individual worker as a random variable *wage* with the **probability distribution**

$$
    F(y)=ℙ[\mathit{wage} \leq y] .
$$

When we say that a person's wage is random we mean that we do not know their wage before it is measured, and we treat observed wage rates as realizations from the distribution $F$. Treating unobserved wages as random variables and observed wages as realizations is a powerful mathematical abstraction which allows us to use the tools of mathematical probability.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, viewing *wage* as a random variable requires measurability $\mathit{wage} : (\Omega, ℱ) \to (ℝ, ℬ(ℝ))$ (`Measurable` in `Mathlib`), which guarantees $\lbrace\mathit{wage} \le y\rbrace \in ℱ$ for every $y \in ℝ$. A function $F : ℝ \to [0, 1]$ is the cumulative distribution function of a real-valued random variable if and only if it is weakly increasing, right-continuous ($\lim _ {u \downarrow y} F(u) = F(y){}$), and satisfies $\lim _ {y \to -\infty} F(y) = 0$ and $\lim _ {y \to +\infty} F(y) = 1$ (`hansen_2022_probabilitystatistics :: Theorem 2.2` for the "only if" direction; conversely, $\inf\lbrace y : F(y) \ge U\rbrace$ with $U \sim \mathrm{U}[0, 1]$ has CDF $F$, since $\inf\lbrace y : F(y) \ge u\rbrace \le y \iff u \le F(y)$ by right-continuity); because $\lbrace(-\infty, y] : y \in ℝ\rbrace$ is a $\pi$-system generating $ℬ(ℝ)$, Dynkin's $\pi\text{-}\lambda$ theorem ensures $F$ uniquely determines the Borel probability law $ℙ _ {Y}(B) := ℙ[\mathit{wage} \in B]$ for all $B \in ℬ(ℝ)$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 13-19; manuscript p. 12.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
