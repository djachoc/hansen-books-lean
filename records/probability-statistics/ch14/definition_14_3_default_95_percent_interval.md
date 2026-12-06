[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition (14.3 default 95 percent interval)

**Depends on:** Definition 14.3, Definition 6.6, Definition 6.11

**Statement.**
Suppose we have a parameter $\theta$, an estimator $\widehat{\theta}$, and a standard error $s(\widehat{\theta})$. We describe three basic confidence intervals.

The default 95\% confidence interval for $\theta$ is the simple rule

$$
    C=[\widehat{\theta}-2 s(\widehat{\theta}), \quad \widehat{\theta}+2 s(\widehat{\theta})] . \qquad (14.1)
$$

This interval is centered at the parameter estimator $\widehat{\theta}$ and adds plus and minus twice the standard error.

**Note (addendum).** Mathematical completion: Well-posedness requires $s(\widehat{\theta}) \ge 0$ almost surely so $L \le U$. Under an asymptotically standard normal $t$-ratio $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$ with $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$ (`Result (14.6 interval for an asymptotically normal t-ratio)`), the exact asymptotic coverage probability of (14.1) is $\Phi(2) - \Phi(-2) = 2\Phi(2) - 1 \approx 0.95450 \gt 0.95$ because $2 \gt Z _ {0.975} = \Phi^{-1}(0.975) \approx 1.95996$, making (14.1) slightly conservative asymptotically. In the exact finite-sample $\text{Student-}t _ {r}$ regime $T \sim t _ {r}$ (`hansen_2022_econometrics :: Theorem 5.10`), exact coverage of (14.1) is $2G _ {r}(2) - 1$, which satisfies $2G _ {r}(2) - 1 \ge 0.95$ if and only if $r \ge 61$ (since $2G _ {61}(2) - 1 \approx 0.95004 \gt 0.95 \gt 2G _ {60}(2) - 1 \approx 0.94997$ and $2G _ {59}(2) - 1 \approx 0.94989$).

**Note.** Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 35-43; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
