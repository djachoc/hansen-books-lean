[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.2 probability density function)

**Depends on:** Definition (2.2 probability distribution)

**Statement.**
When a distribution function $F$ is differentiable we define the **probability density function**

$$
    f(y)=\frac{d}{d y} F(y) .
$$

The density contains the same information as the distribution function, but the density is typically easier to visually interpret.

**Note (addendum).** Mathematical completion: The statement that $f(y) = \frac{d}{dy}F(y)$ "contains the same information as the distribution function" ($F(y) = \int _ {-\infty}^{y} f(u)\thinspace du$ for all $y \in ℝ$) requires $F$ to be *absolutely continuous* with respect to Lebesgue measure $\lambda _ {1}$ on $ℝ$ (`MeasureTheory.Measure.AbsolutelyContinuous` in `Mathlib`; `hansen_2022_probabilitystatistics :: Definition 2.9` and Bass (2024, Theorem 14.16)), meaning there exists a Borel-measurable $f \in L^{1}(ℝ)$ with $f \ge 0$ and $\int _ {-\infty}^{\infty} f(u)\thinspace du = 1$ whose indefinite integral equals $F$ (in which case $F'(y) = f(y)$ holds $\lambda _ {1}$-almost everywhere, even if $F$ fails to be differentiable at boundary points such as $y \in \lbrace0, 1\rbrace$ for $\mathrm{Uniform}(0, 1){}$). Mere almost-everywhere differentiability or continuity of $F$ does not suffice: the Cantor–Lebesgue singular distribution function is continuous on $ℝ$ and differentiable $\lambda _ {1}$-a.e. with $F'(y) = 0$ $\lambda _ {1}$-a.e., yet $\int _ {-\infty}^{\infty} F'(u)\thinspace du = 0 \ne 1$ fails to recover $F$ (Bass (2024, Remark 14.9)).

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 23-29; manuscript p. 12.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
