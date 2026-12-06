[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.11 log wage density)

**Depends on:** Theorem 2.4, Example (2.10 hourly wage density)

**Statement.**
**Example**: Let $f _ {X}(x)$ be the density function of wages from Figure 2.7. Let $Y=\log (X)$. If $X$ has support on $ℝ _ {+}$ then $Y$ has support on $ℝ$. The inverse function is $h(y)=\exp (y)$ and Jacobian is $\exp (y)$. The density of $Y$ is $f _ {Y}(y)=f _ {X}(\exp (y)) \exp (y)$. It is displayed in Figure 2.8. This density is more symmetric and less skewed than the density of wages in levels.

*[Figure 2.8: image not reproduced; see manuscript p. 37.]*
Figure 2.8: Density Function for Log Wage Distribution

**Note (addendum).** Mathematical completion: Requires strictly positive wages $ℙ[X \gt 0] = 1$ (reading $ℝ _ {+} = (0, \infty)$ so $\log(X)$ is well-defined and $g : (0, \infty) \to ℝ$ is a strictly increasing $C^{\infty}$ bijection in Theorem 2.4); compare `Definition (3.22 lognormal distribution)` and companion `hansen_2022_econometrics :: Result (2.4 percentage differences and logarithms)`.

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 526-526, 562-563; manuscript p. 36-37.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
