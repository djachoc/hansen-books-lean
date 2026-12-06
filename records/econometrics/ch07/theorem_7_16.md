[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.16

**Depends on:** Assumption 7.2, Theorem 7.3, Theorem 6.15

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix and finite rth regressor moment. Inherited: Assumption 7.2.

**Delivers.** Uniform little-o probability bound for the difference between OLS residuals and projection errors.

**Statement.**
**Theorem 7.16** Under Assumption 7.2 and $𝔼\Vert X\Vert^{r}\lt\infty$, then

$$
    \max _ {1 \leq i \leq n}\left\vert\widehat{e} _ {i}-e _ {i}\right\vert=o _ {p}\left(n^{-1 / 2+1 / r}\right) . \qquad (7.41)
$$

**Referenced equations:**

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Proof.**
We can write the residual as

$$
    \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}=e _ {i}-X _ {i}^{\prime}(\widehat{\beta}-\beta) . \qquad (7.39)
$$

Since $\widehat{\beta}-\beta \xrightarrow[p]{ } 0$ it seems reasonable to guess that $\widehat{e} _ {i}$ will be close to $e _ {i}$ if $n$ is large.

We can bound the difference in (7.39) using the Schwarz inequality (B.12) to find

$$
    \left\vert\widehat{e} _ {i}-e _ {i}\right\vert=\left\vert X _ {i}^{\prime}(\widehat{\beta}-\beta)\right\vert \leq\left\Vert X _ {i}\right\Vert\Vert\widehat{\beta}-\beta\Vert . \qquad (7.40)
$$

To bound (7.40) we can use $\Vert\widehat{\beta}-\beta\Vert=O _ {p}\left(n^{-1 / 2}\right)$ from Theorem 7.3. We also need to bound the random variable $\left\Vert X _ {i}\right\Vert$. If the regressor is bounded, that is, $\left\Vert X _ {i}\right\Vert \leq B\lt\infty$, then $\left\vert\widehat{e} _ {i}-e _ {i}\right\vert \leq B\Vert\widehat{\beta}-\beta\Vert=O _ {p}\left(n^{-1 / 2}\right)$. However if the regressor does not have bounded support then we have to be more careful.

The key is Theorem 6.15 which shows that $𝔼\Vert X\Vert^{r}\lt\infty$ implies $X _ {i}=o _ {p}\left(n^{1 / r}\right)$ uniformly in $i$, or

$$
    n^{-1 / r} \max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert \xrightarrow[p]{ } 0 \text {. }
$$

Applied to (7.40) we obtain

$$
    \max _ {1 \leq i \leq n}\left\vert\widehat{e} _ {i}-e _ {i}\right\vert \leq \max _ {1 \leq i \leq n}\left\Vert X _ {i}\right\Vert\Vert\widehat{\beta}-\beta\Vert=o _ {p}\left(n^{-1 / 2+1 / r}\right) .
$$

We have shown the following.

**Note (addendum).** Mathematical completion: Requires $r \gt 0$ (under `Assumption 7.2` where $𝔼\Vert X\Vert^{4} \lt \infty$ is already maintained, the nontrivial regime is $r \ge 4$, yielding at least $o _ {p}(n^{-1/4})$, while uniform consistency $\max _ {1 \le i \le n}\vert\widehat{e} _ {i} - e _ {i}\vert = o _ {p}(1)$ holds under the weaker hypotheses $𝔼\Vert X\Vert^{r} \lt \infty$ for $r \ge 2$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$). Because $(X _ {i}) _ {i \ge 1}$ are identically distributed with $𝔼\Vert X\Vert^{r} \lt \infty$, the Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`) implies $\lim _ {M \to \infty}\sup _ {i \ge 1}𝔼[\Vert X _ {i}\Vert^{r}\mathbb{1}\lbrace\Vert X _ {i}\Vert^{r} \gt M\rbrace] = \lim _ {M \to \infty}𝔼[\Vert X\Vert^{r}\mathbb{1}\lbrace\Vert X\Vert^{r} \gt M\rbrace] = 0$, verifying uniform integrability (`Definition 6.4`) for `Theorem 6.15` (`hansen_2022_probabilitystatistics :: Theorem 9.7`) to give $n^{-1/r}\max _ {1 \le i \le n}\Vert X _ {i}\Vert = o _ {p}(1)$; multiplying by $\sqrt{n}\Vert\widehat{\beta} - \beta\Vert = O _ {p}(1)$ (`Theorem 7.3`) via `Result (6.7 stochastic order arithmetic)` proves (7.41). The polynomial exponent $-1/2 + 1/r$ is sharp across $L^{r}$ designs: if $\Vert X _ {i}\Vert$ has Pareto tail $ℙ(\Vert X _ {i}\Vert \gt t) = t^{-\alpha}$ (${\alpha \gt 4}$, so $𝔼\Vert X\Vert^{r} \lt \infty \iff r \lt \alpha$), $\max _ {1 \le i \le n}\Vert X _ {i}\Vert$ has exact order $n^{1/\alpha}$.

**Note.** Section 7.20 combines a bound for each residual with the maximum regressor norm and the root-n coefficient rate. Section 7.20 defines the residual–error difference by (7.39). Section 7.20 Uniformly Consistent Residuals. Source passage: Ch_07/Ch_07.md, lines 1287-1291; proof lines 1257-1285; manuscript p. 188.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2945-L3079)
