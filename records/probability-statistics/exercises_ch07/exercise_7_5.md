[Probability and Statistics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.5

**Depends on:** Definition 7.2, Definition 6.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.5** Find the probability limits (if they exist) of the following sequences of random variables

(a) $Z _ {n} \sim U[0,1 / n]$.

(b) $Z _ {n} \sim \mathop{\mathrm{Bernoulli}}\nolimits\left(p _ {n}\right)$ with $p _ {n}=1-1 / n$.

(c) $Z _ {n} \sim \mathop{\mathrm{Poisson}}\nolimits\left(\lambda _ {n}\right)$ with $\lambda _ {n}=1 / n$.

(d) $Z _ {n} \sim \mathop{\mathrm{exponential}}\nolimits\left(\lambda _ {n}\right)$ with $\lambda _ {n}=1 / n$.

(e) $Z _ {n} \sim \mathop{\mathrm{Pareto}}\nolimits\left(\alpha _ {n}, \beta\right)$ with $\beta=1$ and $\alpha _ {n}=n$.

(f) $Z _ {n} \sim \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {n}, \beta _ {n}\right)$ with $\alpha _ {n}=n$ and $\beta _ {n}=n$.

(g) $Z _ {n}=X _ {n} / n$ with $X _ {n} \sim \mathop{\mathrm{binomial}}\nolimits(n, p)$.

(h) $Z _ {n}$ has mean $\mu$ and variance $a / n^{r}$ for $a\gt0$ and $r\gt0$.

(i) $Z _ {n}=X _ {(n)}$, the $n^{t h}$ order statistic when $X \sim U[0,1]$.

(j) $Z _ {n}=X _ {n} / n$ where $X _ {n} \sim \chi _ {n}^{2}$.

(k) $Z _ {n}=1 / X _ {n}$ where $X _ {n} \sim \chi _ {n}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Follow Chapter 3's parameterizations throughout ($n \in ℕ _ {\gt0}$): in part (d), `Definition (3.9 exponential distribution)` uses scale parameter $\lambda _ {n} \gt 0$ with density $\lambda _ {n}^{-1}\exp(-x / \lambda _ {n})$ on $[0, \infty)$; in part (e), `Definition (3.21 Pareto distribution)` has density $\alpha _ {n}\beta^{\alpha _ {n}}x^{-\alpha _ {n}-1}$ on $[\beta, \infty)$; and in part (f), `Definition (3.17 gamma distribution)` uses rate parameter $\beta _ {n} \gt 0$ with density $\frac{\beta _ {n}^{\alpha _ {n}}}{\Gamma(\alpha _ {n})}x^{\alpha _ {n}-1}\exp(-\beta _ {n}x)$ on $[0, \infty)$. Assume $p \in [0, 1]$ is fixed in part (g), $\mu \in ℝ$ is fixed with $𝔼[Z _ {n}^{2}] \lt \infty$ in part (h), $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ is an i.i.d. random sample from $U[0, 1]$ in part (i) (completing `Definition 6.12`), and ${1} / 0 := 0$ on the null event $\lbrace X _ {n} = 0\rbrace$ in part (k) under `Definition (3.16 chi-square distribution)`.

**Note.** The distribution names and their parameterizations follow Chapter 3. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 651-673; manuscript p. 163.
