[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.13

**Depends on:** Definition (6.21 studentized ratio), Theorem 6.12

**Regime.** i.i.d. univariate normal observations.

**Delivers.** Exact Student t distribution with n−1 degrees of freedom.

**Statement.**
**Theorem 6.13** If $X _ {i}$ are i.i.d. $\mathrm{N}\left(\mu, \sigma^{2}\right)$ then

$$
    T=\frac{\sqrt{n}\left(\bar{X} _ {n}-\mu\right)}{s} \sim t _ {n-1}
$$

a student $t$ distribution with $n-1$ degrees of freedom.

**Proof.**
We can write it as

$$
    \frac{\sqrt{n}\left(\bar{X} _ {n}-\mu\right) / \sigma}{\sqrt{s^{2} / \sigma^{2}}} .
$$

From Theorem 6.12, $\sqrt{n}\left(\bar{X} _ {n}-\mu\right) / \sigma \sim \mathrm{N}(0,1)$ and $s^{2} / \sigma^{2} \sim \chi _ {n-1}^{2} /(n-1)$, and the two are independent. Therefore $T$ has the distribution

$$
    T \sim \frac{\mathrm{\nobreakspace N}(0,1)}{\sqrt{\chi _ {n-1}^{2} /(n-1)}} \sim t _ {n-1}
$$

a student $t$ distribution with $n-1$ degrees of freedom.

**Note (addendum).** Mathematical completion: Omitted hypotheses: requires $n \ge 2$ and $\sigma^{2} \gt 0$ (${\sigma \gt 0}$; Gosset (1908), companion `hansen_2022_econometrics :: Theorem 5.8` and `hansen_2022_econometrics :: Theorem 5.3` item 7 at $k = 1$). Under these conditions, Theorem 6.12 gives $Z := \sqrt{n}(\bar{X} _ {n} - \mu)/\sigma \sim \mathrm{N}(0, 1)$ and $Q := (n - 1)s^{2}/\sigma^{2} \sim \chi _ {n-1}^{2}$ independent; since $n - 1 \ge 1$, $\chi _ {n-1}^{2}$ is absolutely continuous on $(0, \infty)$ (`Definition (3.16 chi-square distribution)`), so $ℙ(Q \gt 0) = ℙ(s \gt 0) = 1$, making the scale-cancelling algebraic identity $T = Z / \sqrt{Q/(n - 1)}$ valid almost surely, and Theorem 5.20 with $r = n - 1 \ge 1$ yields $T \sim t _ {n-1}$ (establishing that $T$ is an exact location-and-scale pivotal quantity in the sense of `hansen_2022_econometrics :: Definition (5.9 pivotal distribution)`).

**Note.** The preceding passage writes the statistic as a standard normal divided by the square root of an independent scaled chi-square variable. Theorem 6.12 uses the variance identity associated with Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.21 Studentized Ratio. Source passage: Ch_06/Ch_06.md, lines 840-846; proof lines 826-838; manuscript p. 146.

**Note (references).** (1) Gosset, William S. (a.k.a. “Student”) (1908): “The probable error of a mean,” *Biometrika*, 6, 1-25. · [DOI 10.2307/2331554](https://doi.org/10.2307/2331554) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1372-L1435)
