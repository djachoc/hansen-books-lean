[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.4

**Depends on:** Assumption 7.1, Definition (7.5 error variance estimators), Theorem 7.1

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** Consistency of both residual-based error variance estimators.

**Statement.**
**Theorem 7.4** Under Assumption 7.1, $\widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$ and $s^{2} \xrightarrow[p]{ } \sigma^{2}$ as $n \rightarrow \infty$.

**Proof.**
The trick is to write the residual $\widehat{e} _ {i}$ as equal to the error $e _ {i}$ plus a deviation

$$
    \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}=e _ {i}-X _ {i}^{\prime}(\widehat{\beta}-\beta) .
$$

Thus the squared residual equals the squared error plus a deviation

$$
    \widehat{e} _ {i}^{2}=e _ {i}^{2}-2 e _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta)+(\widehat{\beta}-\beta)^{\prime} X _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta) . \qquad (7.17)
$$

So when we take the average of the squared residuals we obtain the average of the squared errors, plus two terms which are (hopefully) asymptotically negligible. This average is:

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2}-2\left(\frac{1}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta)+(\widehat{\beta}-\beta)^{\prime}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) . \qquad (7.18)
$$

The WLLN implies that

$$
    \begin{aligned}
    & \frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2} \underset{p}{\longrightarrow} \sigma^{2} \cr
    & \frac{1}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}^{\prime} \xrightarrow[p]{ } 𝔼\left[e X^{\prime}\right]=0 \cr
    & \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} .
    \end{aligned}
$$

Theorem 7.1 shows that $\widehat{\beta}\xrightarrow[p]{} \beta$. Hence (7.18) converges in probability to $\sigma^{2}$ as desired.

Finally, since $n /(n-k) \rightarrow 1$ as $n \rightarrow \infty$ it follows that $s^{2}=\left(\frac{n}{n-k}\right) \widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$. Thus both estimators are consistent.

**Note (addendum).** Mathematical completion: Under `Assumption 7.1`, part 6 of `Theorem 2.9` gives $\sigma^{2} := 𝔼[e^{2}] = 𝔼[Y^{2}] - \beta'𝑸 _ {XX}\beta \in [0, 𝔼[Y^{2}]]$, so $(e _ {i}^{2}) _ {i \ge 1}$ are i.i.d. in $L^{1}(ℙ)$ and `Theorem 6.1` yields $n^{-1}\sum _ {i=1}^{n} e _ {i}^{2} \xrightarrow{p} \sigma^{2}$. Combining this with $n^{-1}\sum _ {i=1}^{n} e _ {i}X _ {i}' \xrightarrow{p} 0$, $n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}' \xrightarrow{p} 𝑸 _ {XX}$, and $\widehat{\beta} - \beta \xrightarrow{p} 0$ (`Theorem 7.1`) via `Result (6.2 componentwise convergence in probability)` and `Theorem 6.6` applied to $(a, b, 𝑪, d) \mapsto a - 2b'd + d'𝑪d$ establishes $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$. For $s^{2}$ (defined for all $n \gt k$), fixed regressor dimension $k$ implies $c _ {n} := n/(n - k) = (1 - k/n)^{-1} \to 1$, so Slutsky's lemma (`Theorem 6.6` with $(c _ {n}, \widehat{\sigma}^{2}) \xrightarrow{p} (1, \sigma^{2}){}$) gives $s^{2} = c _ {n}\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$. Fixed dimension $k$ (or $k _ {n}/n \to 0$) is essential for $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$: if $k _ {n} = \lfloor n/2 \rfloor$ with orthonormal regressors and $Y _ {i} = e _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, \sigma^{2})$ ($\sigma^{2} \gt 0$), then $n\widehat{\sigma}^{2}/\sigma^{2} \sim \chi _ {n-k _ {n}}^{2}$ (`Theorem 5.7`), so $\widehat{\sigma}^{2} \xrightarrow{p} \frac{1}{2}\sigma^{2} \ne \sigma^{2}$ while $s^{2} \xrightarrow{p} \sigma^{2}$.

**Note.** Section 7.5 expands the squared residual and applies the weak law before accounting for the degrees-of-freedom adjustment. The target is the projection error variance. Section 7.5 gives both the divisor n and the degrees-of-freedom correction. Section 7.5 Consistency of Error Variance Estimators. Source passage: Ch_07/Ch_07.md, lines 416-416; proof lines 384-414; manuscript p. 171.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1696-L1848)
