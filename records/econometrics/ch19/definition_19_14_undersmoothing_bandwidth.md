[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.14 undersmoothing bandwidth)

**Depends on:** Definition (19.2 binned means estimator)

**Statement.**
The bias term in the asymptotic distribution of the kernel density estimator can be technically eliminated if the bandwidth is selected to converge to zero faster than the optimal rate $n^{-1 / 5}$, thus $h=o\left(n^{-1/ 5}\right)$. This is called an **under-smoothing** bandwidth. By using a small bandwidth the bias is reduced and the variance is increased. Thus the random component dominates the bias component (asymptotically).

**Note (printed slip).** The opening clause prints 'asymptotic distribution of the kernel density estimator'; read 'kernel regression estimator'.

**Note (addendum).** Mathematical completion: For an undersmoothing bandwidth sequence $h = h _ {n} \gt 0$ to remain consistent and asymptotically normal (`Theorem 19.8` and `Theorem 19.10`), it must satisfy the two-sided rate window $n h _ {n} \to \infty$ (`Assumption 19.1`, item 2) and $n h _ {n}^{5} \to 0$, i.e., $n^{-1} \ll h _ {n} \ll n^{-1/5}$ (cf. `hansen_2022_probabilitystatistics :: Definition (17.15 undersmoothing bandwidth)`). For power-law sequences $h _ {n} = c n^{-\gamma}$ ($c \gt 0$), this requires the strict exponent range $\frac{1}{5} \lt \gamma \lt 1$; equivalently, if one shrinks an AIMSE-rate bandwidth $h _ {\mathrm{rot}} \asymp n^{-1/5}$ via $h _ {n} = n^{-\alpha}h _ {\mathrm{rot}}$, one must enforce $0 \lt \alpha \lt \frac{4}{5}$, since $\alpha \ge \frac{4}{5}$ violates $nh _ {n} \to \infty$ and prevents estimation variance from vanishing.

**Note.** Section 19.14 Undersmoothing. Source passage: Ch_19/Ch_19.md, lines 596-596; manuscript p. 689.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
