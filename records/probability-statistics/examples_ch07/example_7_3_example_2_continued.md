[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.3 Example 2 continued)

**Depends on:** Example (7.3 Example 2), Definition 7.2

**Statement.**
**Example 2**: Take any ${\delta\gt0}$ and any ${\epsilon\gt0}$. Since $Z$ is a random variable it has a distribution function $F(x)$. A distribution function has the property that there is a number $B$ sufficiently large so that $F(B) \geq 1-\epsilon$ and $F(-B) \leq \epsilon$. If $b _ {n} \rightarrow 0$ then there is an $n$ large enough so that $\delta / b _ {n} \geq B$. Then

$$
    \begin{aligned}
    ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right] & =ℙ\left[\vert Z\vert \leq \delta / b _ {n}\right] \cr
    & =F\left(\delta / b _ {n}\right)-F\left(-\delta / b _ {n}\right) \cr
    & \geq F(B)-F(-B) \cr
    & \geq 1-2 \epsilon .
    \end{aligned}
$$

Since $\epsilon$ is arbitrary this means $ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right] \rightarrow 1$ so (7.1) holds.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Three adjustments make the CDF derivation valid for arbitrary sequences $b _ {n} \to 0$ and arbitrary distributions $F(x) = ℙ[Z \le x]$: (1) $b _ {n}$ may be negative or zero, so $\delta / b _ {n}$ must be replaced by $M _ {n} = \delta / \vert b _ {n}\vert$ when $b _ {n} \ne 0$, while for $b _ {n} = 0$ we have $Z _ {n} = 0$ and $ℙ[\vert Z _ {n}\vert \le \delta] = 1$ directly; (2) for a general right-continuous CDF $F$ that may have a point mass at $-M _ {n}$, $ℙ[\vert Z\vert \le M _ {n}] = F(M _ {n}) - \lim _ {u \uparrow -M _ {n}} F(u) = F(M _ {n}) - F(-M _ {n}) + ℙ[Z = -M _ {n}]$, so the second line is an inequality $ℙ[\vert Z\vert \le M _ {n}] \ge ℙ[-M _ {n} \lt Z \le M _ {n}] = F(M _ {n}) - F(-M _ {n})$ rather than an equality whenever $ℙ[Z = -M _ {n}] \gt 0$; and (3) given ${\epsilon \gt 0}$, using $\lim _ {x \to +\infty} F(x) = 1$ and $\lim _ {x \to -\infty} F(x) = 0$ (Bass (2024, Proposition 21.1)) to choose $B \gt 0$ with $F(B) \ge 1 - \epsilon$ and $F(-B) \le \epsilon$, and choosing $N$ so that $\vert b _ {n}\vert \le \delta / B$ for all $n \ge N$, monotonicity of $F$ yields $1 \ge ℙ[\vert Z _ {n}\vert \le \delta] \ge 1 - 2\epsilon$ for all $n \ge N$, proving $\lim _ {n \to \infty} ℙ[\vert Z _ {n}\vert \le \delta] = 1$ (a special case of Slutsky's product rule $b _ {n}Z = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$; Bass (2024, Proposition 21.32); `hansen_2022_econometrics :: Result (6.7 stochastic order arithmetic)`).

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 79-90; manuscript p. 151-152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
