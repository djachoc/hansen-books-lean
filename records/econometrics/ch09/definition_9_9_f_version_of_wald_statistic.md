[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.9 F version of Wald statistic)

**Depends on:** Definition (9.9 Wald statistic)

**Statement.**
Some packages (including Stata) and papers report $F$ versions of Wald statistics. For any Wald statistic $W$ which tests a $q$-dimensional restriction, the $F$ version of the test is

$$
    F=W / q .
$$

When $F$ is reported, it is conventional to use $F _ {q, n-k}$ critical values and p-values rather than $\chi _ {q}^{2}$ values. The connection between Wald and F statistics is demonstrated in Section 9.14 where we show that when Wald statistics are calculated using a homoskedastic covariance matrix then $F=W / q$ is identicial to the F statistic of (5.19). While there is no formal justification to using the $F _ {q, n-k}$ distribution for non-homoskedastic covariance matrices, the $F _ {q, n-k}$ distribution provides continuity with the exact distribution theory under normality and is a bit more conservative than the $\chi _ {q}^{2}$ distribution. (Furthermore, the difference is small when $n-k$ is moderately large.)

**Referenced equations:**

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

**Note (addendum).** Mathematical completion (proof of critical-value conservativeness $q F _ {q,n-k}(1 - \alpha) \gt \chi _ {q}^{2}(1 - \alpha)$ and asymptotic equivalence): Let $F _ {q,r} = \frac{Q _ {q}/q}{Q _ {r}/r}$ with independent $Q _ {q} \sim \chi _ {q}^{2}$ and $Q _ {r} \sim \chi _ {r}^{2}$ ($r = n - k \ge 1$, `hansen_2022_probabilitystatistics :: Definition (3.18 F distribution)`). As $n \to \infty$, $Q _ {r}/r \xrightarrow{p} 1$ by the WLLN (`Theorem 6.1`), so $q F _ {q,n-k} \xrightarrow{d} \chi _ {q}^{2}$ (`Theorem 6.7`) and $q c _ {F,q,n-k}(1 - \alpha) \to c _ {\chi _ {q}^{2}}(1 - \alpha)$, ensuring $\lbrace W/q \gt c _ {F,q,n-k}(1 - \alpha)\rbrace$ retains asymptotic size $\alpha$ under the assumptions of `Theorem 9.2`. To prove finite-sample conservativeness, set $S := Q _ {r}/r \gt 0$ ($𝔼[S] = 1$, $\mathop{\mathrm{var}}\nolimits[S] = 2/r \gt 0$); conditioning on $S$ gives $ℙ[q F _ {q,r} \le u] = 𝔼[G _ {q}(u S)]$ for $u \gt 0$. Because the $\chi _ {q}^{2}$ density $g _ {q}(x) \propto x^{q/2-1}e^{-x/2}$ satisfies $g _ {q}^{\prime}(x) = \frac{q - 2 - x}{2x}g _ {q}(x) \lt 0$ for all $x \gt \max(0, q - 2)$, $G _ {q}$ is strictly concave on $(0, \infty)$ when $q \in \lbrace1, 2\rbrace$, so strict Jensen's inequality (`Result (Jensen's Inequality B.27)`) yields $ℙ[q F _ {q,r} \le u] = 𝔼[G _ {q}(u S)] \lt G _ {q}(u𝔼[S]) = G _ {q}(u)$ for every $u \gt 0$ and hence $q c _ {F,q,n-k}(1 - \alpha) \gt c _ {\chi _ {q}^{2}}(1 - \alpha)$ for all $\alpha \in (0, 1)$ when $q \in \lbrace1, 2\rbrace$; for $q \ge 3$ ($G _ {q}$ convex on $(0, q - 2)$ and concave on $(q - 2, \infty){}$), the same inequality $q c _ {F,q,n-k}(1 - \alpha) \gt c _ {\chi _ {q}^{2}}(1 - \alpha)$ holds at all conventional upper-tail levels ${\alpha \le 0.25}$ (where $c _ {\chi _ {q}^{2}}(1 - \alpha) \gt q$, e.g. by Chu (1956, Theorem 1), whereas in the extreme lower tail ${\alpha \to 1}$ for $q \ge 3$ the inequality reverses).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 281-287; manuscript p. 230-231.

**Note (references).** (1) Chu, J. T. (1956): “Errors in normal approximations to the t, τ, and similar types of distribution,” *The Annals of Mathematical Statistics*, 27, 780-789. · [DOI 10.1214/aoms/1177728184](https://doi.org/10.1214/aoms/1177728184) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
