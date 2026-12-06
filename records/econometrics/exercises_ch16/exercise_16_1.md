[Econometrics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.1

**Depends on:** Definition (16.2 partial sum process), Theorem 16.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.1** Take $S _ {t}=S _ {t-1}+e _ {t}$ with $S _ {0}=0$ and $e _ {t}$ i.i.d. $\left(0, \sigma^{2}\right)$.

(a) Calculate $𝔼\left[S _ {t}\right]$ and $\mathop{\mathrm{var}}\nolimits\left[S _ {t}\right]$.
(b) Set $Y _ {t}=\left(S _ {t}-𝔼\left[S _ {t}\right]\right) / \sqrt{\mathop{\mathrm{var}}\nolimits\left[S _ {t}\right]}$. By construction $𝔼\left[Y _ {t}\right]=0$ and $\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=1$. Is $Y _ {t}$ stationary?
(c) Find the asymptotic distribution of $Y _ {\lfloor n r\rfloor}$ for $r \in[\delta, 1]$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $Y _ {t} = (S _ {t} - 𝔼[S _ {t}])/\sqrt{\mathop{\mathrm{var}}\nolimits[S _ {t}]}$ in part (b) to be well-defined without division by zero, assume $\sigma^{2} \gt 0$ and restrict the index to integers $t \ge 1$ (since $S _ {0} = 0$ has zero variance); in part (c), assume $\delta \in (0, 1]$ with $n \ge \lceil 1/\delta \rceil$ so $\lfloor nr \rfloor \ge 1$ for all $r \in [\delta, 1]$, and interpret the asymptotic distribution on $r \in [\delta, 1]$ as functional weak convergence in $\ell^{\infty}([\delta, 1])$ equipped with the uniform metric $\sup _ {\delta \le r \le 1}\vert\cdot\vert$.

**Note.** Section 16.23 Exercises. Source passage: Ch_16/Ch_16.md, lines 1790-1794; manuscript p. 599.
