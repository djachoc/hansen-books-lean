[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Procedure (4.10 visualizing conditional densities)

**Depends on:** Definition 4.9, Definition 4.5

**Statement.**
To visualize the conditional density $f _ {Y \mid X}(y \mid x)$, start with the joint density $f(x, y)$, which is a 2-D surface in 3-D space. Fix $x$. Slice through the joint density along $y$. This creates an unnormalized density in one dimension. It is unnormalized because it does not integrate to one. To normalize, divide by $f _ {X}(x)$.

**Proof.**
To verify that the conditional density integrates to one and is thus a valid density, observe that

$$
    \int _ {-\infty}^{\infty} f _ {Y \mid X}(y \mid x) d y=\int _ {-\infty}^{\infty} \frac{f(x, y)}{f _ {X}(x)} d y=\frac{f _ {X}(x)}{f _ {X}(x)}=1.
$$

**Note (addendum).** Mathematical completion: For $y \mapsto f _ {Y \mid X}(y \mid x) = f(x, y)/f _ {X}(x)$ to be a valid probability density on $ℝ$ (`Theorem 2.3`, `hansen_2022_econometrics :: Definition (2.6 conditional density)`), one requires $f(x, y) \ge 0$ for all $y \in ℝ$ (giving $f _ {Y \mid X}(y \mid x) \ge 0$) and $0 \lt f _ {X}(x) \lt \infty$ so that $1/f _ {X}(x)$ is finite and nonzero when pulled outside the integral and $f _ {X}(x)/f _ {X}(x) = 1$ avoids the indeterminate forms ${0}/0$ and $\infty/\infty$.

**Note.** The normalization check immediately follows the instructions for taking a slice of the joint density. Section 4.10 Visualizing Conditional Densities. Source passage: Ch_04/Ch_04.md, lines 439-439; proof lines 440-444; manuscript p. 87.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
