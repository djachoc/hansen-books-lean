[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.2 median)

**Depends on:** Definition (2.2 probability distribution)

**Statement.**
Important measures of central tendency are the median and the mean. The **median** $m$ of a continuous distribution $F$ is the unique solution to

$$
    F(m)=\frac{1}{2} .
$$

The median U.S. wage is ${\char"24} 19.23$. The median is a robust ${ }^{2}$ measure of central tendency, but it is tricky to use for many calculations as it is not a linear operator.

${ }^{2}$ The median is not sensitive to pertubations in the tails of the distribution.

**Note (addendum).** Mathematical completion: Continuity of $F : ℝ \to [0, 1]$ together with $\lim _ {y \to -\infty} F(y) = 0$ and $\lim _ {y \to +\infty} F(y) = 1$ guarantees *existence* of at least one solution to $F(m) = 1/2$ by the Intermediate Value Theorem, whereas *uniqueness* additionally requires $F$ to be strictly increasing across the ${1}/2$ level, i.e., $\lbrace y \in ℝ : F(y) = 1/2\rbrace$ is a singleton (counterexample: if $Y$ has continuous piecewise-constant CDF with density $\frac{1}{2}\mathbb{1} _ {(-1, 0) \cup (1, 2)}(y)$, then $F$ is continuous everywhere yet $F(m) = 1/2$ for every $m \in [0, 1]$). For arbitrary right-continuous CDFs $F$, the canonical lower median $q _ {0.5} := \inf\lbrace y \in ℝ : F(y) \ge 1/2\rbrace$ always exists uniquely in $ℝ$ (`hansen_2022_probabilitystatistics :: Definition (2.9 quantiles and percentiles)`), and non-linearity is immediate: for independent $Y _ {1}, Y _ {2}$ with $ℙ[Y _ {j} = 0] = 2/3$ and $ℙ[Y _ {j} = 3] = 1/3$, $\mathop{\mathrm{med}}\nolimits(Y _ {1}) + \mathop{\mathrm{med}}\nolimits(Y _ {2}) = 0 + 0 = 0 \ne 3 = \mathop{\mathrm{med}}\nolimits(Y _ {1} + Y _ {2})$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 38-44, 2158-2158; manuscript p. 13.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
