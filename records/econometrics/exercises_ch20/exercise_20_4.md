[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.4

**Depends on:** Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.4** Take the quadratic spline with three knots

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{3}+\beta _ {3}\left(x-\tau _ {1}\right)^{2} \mathbb{1}\left\lbrace x \geq \tau _ {1}\right\rbrace+\beta _ {4}\left(x-\tau _ {2}\right)^{2} \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace+\beta _ {5}\left(x-\tau _ {3}\right)^{2} \mathbb{1}\left\lbrace x \geq \tau _ {3}\right\rbrace .
$$

Find the inequality restrictions on the coefficients $\beta _ {j}$ so that $m _ {K}(x)$ is concave.

**Note (printed slip).** The displayed "quadratic spline with three knots" prints $\beta _ 2 x^3$ instead of $\beta _ 2 x^2$ in its baseline polynomial part.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the baseline quadratic term as $\beta _ {2}x^{2}$ in place of the printed $\beta _ {2}x^{3}$ (`Note (printed slip)`), and assume $m _ {K}$ is evaluated across the full real line $ℝ$ (so each outer segment $(-\infty, \tau _ {1})$ and $(\tau _ {3}, \infty)$ is unbounded; on a bounded interval $[a, b]$ with $a \lt \tau _ {1} \lt \tau _ {2} \lt \tau _ {3} \lt b$, obtain the conditions for concavity on $[a, b]$ by requiring $m _ {K}^{\prime\prime}(x) \le 0$ on every open knot subinterval since $m _ {K} \in C^{1}$).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1415-1421; manuscript p. 743.
