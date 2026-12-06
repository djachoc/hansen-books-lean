[Probability and Statistics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.12

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.12** You have two samples (mathematics and literature) of size $n$ of the length of a Ph.D. thesis measured by the number of characters. You believe the Pareto model fits the distribution of "length" well. You want to test the hypothesis that the Pareto parameter is the same in the two disciplines. Construct an appropriate test.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Assume the mathematics and literature samples $\lbrace X _ {1,i}\rbrace _ {i=1}^{n}$ and $\lbrace X _ {2,i}\rbrace _ {i=1}^{n}$ are mutually independent i.i.d. continuous Pareto samples (`Definition (3.21 Pareto distribution)`, $f(x \mid \alpha _ {g}, \beta _ {g}) = \alpha _ {g}\beta _ {g}^{\alpha _ {g}}x^{-(\alpha _ {g}+1)}$ for $x \ge \beta _ {g}$, $\alpha _ {g} \gt 0$, $g \in \lbrace1, 2\rbrace$), fix an asymptotic significance level $\alpha _ {\mathrm{sig}} \in (0, 1)$ (distinct from the Pareto shape symbol $\alpha _ {g}$), and specify the minimum-length scale parameters $\beta _ {1}, \beta _ {2} \gt 0$—either treated as known positive lower bounds (reducing $X _ {g,i}/\beta _ {g} \ge 1$ to the single-parameter Pareto model of `Exercise 10.3`) or estimated consistently at rate $O _ {p}(n^{-1})$ by the sample minima $\widehat{\beta} _ {g} = \min _ {1 \le i \le n} X _ {g,i}$ with $n \ge 2$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 826-826; manuscript p. 295.
