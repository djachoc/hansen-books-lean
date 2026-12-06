[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.1 sub-sampling)

**Depends on:** Definition (10.1 resampling)

**Statement.**
There is a third category of resampling methods known as **sub-sampling** which we will not cover in this textbook. Sub-sampling is the distribution obtained by estimation on sub-samples (sampling without replacement) of the dataset. Sub-sampling can be used for most of same purposes as the bootstrap. See the excellent monograph by Politis, Romano and Wolf (1999).

**Note (addendum).** Mathematical completion: Formally (Politis, Romano, and Wolf (1999, Theorem 2.2.1)), for i.i.d. observations $(Y _ 1, \dots, Y _ n)$, subsampling draws subsets of size $b _ n \lt n$ *without* replacement across the $N _ n = \binom{n}{b _ n}$ subsets (or contiguous blocks of length $b _ n$ for stationary mixing time series) and evaluates the empirical distribution of $a _ {b _ n}(\widehat{\theta} _ {n,b _ n,j} - \widehat{\theta} _ n)$; whenever $b _ n \to \infty$, $b _ n / n \to 0$, $a _ {b _ n}/a _ n \to 0$, and $a _ n(\widehat{\theta} _ n - \theta _ 0) \xrightarrow{d} J(P)$ for any non-degenerate limit law $J(P)$, U-statistic Hoeffding/Bernstein concentration of the $N _ n$ subsample indicators yields conditional consistency at every continuity point of $J(P)$ under minimal weak-convergence assumptions alone, thereby succeeding in non-regular problems—such as extreme order statistics, cube-root $n^{1/3}$ asymptotics, heavy-tailed $\alpha$-stable domains (Athreya (1987)), and boundary parameters (Andrews (2000))—where the $n\text{-out-of-}n$ nonparametric bootstrap is inconsistent, at the cost of a slower finite-sample approximation error governed by $b _ n^{-1/2} + (b _ n/n)^{1/2}$ rather than $n^{-1/2}$.

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 18-18; manuscript p. 257.

**Note (references).** (1) Andrews, Donald W. K. (2000): “Inconsistency of the bootstrap when a parameter is on the boundary of the parameter space,” *Econometrica*, 68, 399-405. · [DOI 10.1111/1468-0262.00114](https://doi.org/10.1111/1468-0262.00114) (2) Athreya, Krishna B. (1987): “Bootstrap of the mean in the infinite variance case,” *The Annals of Statistics*, 15, 724-731. · [DOI 10.1214/aos/1176350371](https://doi.org/10.1214/aos/1176350371) (3) Politis, Dimitris N., Joseph P. Romano, and Michael Wolf (1999): *Subsampling*, Springer. · [DOI 10.1007/978-1-4612-1554-7](https://doi.org/10.1007/978-1-4612-1554-7)
