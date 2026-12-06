[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.14 conditional mean from the joint density)

**Depends on:** Definition 4.14, Definition 4.9, Definition 4.5

**Regime.** Continuous random variables with conditional expectation at x.

**Delivers.** Ratio of joint-density integrals for the conditional expectation.

**Statement.**

$$
    𝔼[Y \mid X=x]=\frac{\int _ {-\infty}^{\infty} y f(y, x) d y}{\int _ {-\infty}^{\infty} f(x, y) d y} .
$$

**Proof.**
In the continuous case, using the definition of the conditional PDF we can write $𝔼[Y \mid X=x]$ as

**Note (printed slip).** The numerator prints f(y,x), whereas Definition 4.9 and the denominator use f(x,y).

**Note (addendum).** Mathematical completion: Complementing the printed argument-order slip in the numerator, this ratio (`hansen_2022_econometrics :: Definition (2.6 conditional expectation from a density)`) requires $(X, Y)$ to have joint Lebesgue density $f(x, y)$, $0 \lt f _ {X}(x) = \int _ {-\infty}^{\infty} f(x, y)\thinspace dy \lt \infty$, and $\int _ {-\infty}^{\infty} \vert y\vert f(x, y)\thinspace dy \lt \infty$ (both of which hold for $ℙ _ {X}$-almost every $x$ whenever $𝔼\vert Y\vert = \iint _ {ℝ^{2}} \vert y\vert f(x, y)\thinspace dy\thinspace dx \lt \infty$ by Tonelli's theorem, Bass (2024, Theorem 11.3)), so that factoring $1/f _ {X}(x)$ outside $\int _ {-\infty}^{\infty} y\thinspace\frac{f(x, y)}{f _ {X}(x)}\thinspace dy$ yields $\frac{\int _ {-\infty}^{\infty} y f(x, y)\thinspace dy}{\int _ {-\infty}^{\infty} f(x, y)\thinspace dy}$.

**Note.** The preceding sentence identifies substitution of the conditional density as the argument. Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 801-803; proof lines 799-799; manuscript p. 94.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L882-L912)
