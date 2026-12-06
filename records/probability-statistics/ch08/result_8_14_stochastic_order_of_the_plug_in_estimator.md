[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.14 stochastic order of the plug-in estimator)

**Depends on:** Definition (8.14 boundedness in probability), Result (8.14 distributional convergence implies stochastic boundedness), Theorem 8.9

**Regime.** Root-n distributional convergence of the centered plug-in estimator, inherited: Theorem 8.9.

**Delivers.** Stochastic boundedness of the estimation error after multiplication by the square root of n.

**Statement.**
It follows that for estimators $\widehat{\beta}$ which satisfy the convergence of Theorem 8.9 we can write

$$
    \widehat{\beta}=\beta+O _ {p}\left(n^{-1 / 2}\right) . \qquad (8.8)
$$

In words, this statement says that the estimator $\widehat{\beta}$ equals the true coefficient $\beta$ plus a random component which is bounded when scaled by $n^{1 / 2}$. An equivalent way to write (8.8) is

$$
    n^{1 / 2}(\widehat{\beta}-\beta)=O _ {p}(1) .
$$

**Proof.**
If a random variable $Z _ {n}$ converges in distribution then $Z _ {n}=O _ {p}(1)$.

**Note (addendum).** Mathematical completion: Because $\widehat{\beta}$ and $\beta$ in `Theorem 8.9` are $k$-vectors ($k \ge 1$) whereas `Result (8.14 distributional convergence implies stochastic boundedness)` is stated for scalar random variables, the bridge to $k \gt 1$ applies `Theorem 8.6` with the continuous Euclidean norm $z \mapsto \Vert z\Vert$ to $n^{1/2}(\widehat{\beta} - \beta) \xrightarrow{d} \xi _ \beta \sim \mathrm{N}(0, 𝑽 _ \beta)$, giving $\Vert n^{1/2}(\widehat{\beta} - \beta)\Vert \xrightarrow{d} \Vert\xi _ \beta\Vert$ and hence $\Vert n^{1/2}(\widehat{\beta} - \beta)\Vert = O _ p(1)$ (cf. van der Vaart (1998, Theorem 2.4) and `hansen_2022_econometrics :: Theorem 6.10`). With $a _ n = n^{-1/2} \gt 0$, `Definition (8.14 boundedness in probability)` gives $\widehat{\beta} - \beta = O _ p(n^{-1/2})$, and since $n^{-1/2}/1 \to 0$, `Result (8.14 comparison of stochastic orders)` also recovers consistency $\widehat{\beta} - \beta = o _ p(1)$ (`Theorem 7.8`; cf. `hansen_2022_econometrics :: Result (7.2 stochastic-order form of OLS consistency)`).

**Note.** The immediately preceding sentence states that a distributionally convergent sequence is bounded in probability. That single sentence is also recorded as a general result. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 378-388; proof lines 377-377; manuscript p. 174.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L130-L163)
