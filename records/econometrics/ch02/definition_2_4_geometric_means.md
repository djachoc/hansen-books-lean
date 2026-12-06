[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.4 geometric means)

**Depends on:** Definition (2.2 expectation)

**Statement.**
Now consider the difference in the expectation of log transformed random variables. Take two random variables $X _ {1}, X _ {2}\gt0$. Define their geometric means $\theta _ {1}=\exp \left(𝔼\left[\log X _ {1}\right]\right)$ and $\theta _ {2}=\exp \left(𝔼\left[\log X _ {2}\right]\right)$ and their percentage difference

$$
    p=100\left(\frac{\theta _ {2}-\theta _ {1}}{\theta _ {1}}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\theta _ {j} = \exp(𝔼[\log X _ {j}]) \in (0, \infty)$ ($j = 1, 2$) and $p = 100(\theta _ {2} - \theta _ {1})/\theta _ {1} \in (-100, \infty)$ requires $X _ {j} \gt 0$ $ℙ$-almost surely ($ℙ[X _ {j} \le 0] = 0$, since a positive probability of $X _ {j} = 0$ sends $𝔼[\log X _ {j}] \to -\infty$ and $\theta _ {j} \to 0$) together with integrability $𝔼\vert\log X _ {j}\vert \lt \infty$ for $j = 1, 2$, which guarantees $\theta _ {1} \gt 0$ and avoids division by zero.

**Note.** Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 180-184; manuscript p. 17.
