[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.2

**Depends on:** Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.2** Take the linear spline with three knots

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2}\left(x-\tau _ {1}\right) \mathbb{1}\left\lbrace x \geq \tau _ {1}\right\rbrace+\beta _ {3}\left(x-\tau _ {2}\right) \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace+\beta _ {4}\left(x-\tau _ {3}\right) \mathbb{1}\left\lbrace x \geq \tau _ {3}\right\rbrace .
$$

Find the inequality restrictions on the coefficients $\beta _ {j}$ so that $m _ {K}(x)$ is non-decreasing.

**Note (addendum).** Mathematical completion (problem hypotheses): For the coefficient inequalities characterizing global monotonicity of $m _ {K}(x)$ to be uniquely determined by $(\beta _ {0}, \beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4})$, assume the domain of $x$ is $ℝ$ (or an interval $[a, b]$ containing all three knots in its interior) and the knots are strictly ordered: $a \lt \tau _ {1} \lt \tau _ {2} \lt \tau _ {3} \lt b$ (if two knots coincide or a knot lies outside the domain, individual knot coefficients are not separately constrained).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1405-1411; manuscript p. 743.
