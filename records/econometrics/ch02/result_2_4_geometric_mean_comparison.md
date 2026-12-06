[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.4 geometric mean comparison)

**Depends on:** Definition (2.4 geometric means), Result (2.4 percentage differences and logarithms)

**Regime.** Positive random variables with defined expected logarithms, using the small-difference approximation.

**Delivers.** A difference of expected logarithms approximates the relative difference in geometric means.

**Statement.**
Let's summarize this analysis. It is common to take logarithms of variables and make comparisons between conditional means. We have shown that these differences are measures of the percentage difference in the geometric mean. Thus the common description that the difference between expected log transforms (such as the 0.24 difference between those for men and women's wages) is an approximate percentage difference (e.g. a 24\% difference in men's wages relative to women's) is correct, so long as we realize that we are implicitly comparing geometric means.

**Proof.**
The difference in the expectation of the log transforms (multiplied by 100) is

$$
    100\left(𝔼\left[\log X _ {2}\right]-𝔼\left[\log X _ {1}\right]\right)=100\left(\log \theta _ {2}-\log \theta _ {1}\right) \simeq p
$$

the percentage difference between $\theta _ {2}$ and $\theta _ {1}$. In words, the difference between the average of the log transformed variables is (approximately) the percentage difference in the geometric means.

**Note (addendum).** Mathematical completion: Assume $X _ {1} \gt 0$ and $X _ {2} \gt 0$ $ℙ$-almost surely with $𝔼\vert\log X _ {1}\vert \lt \infty$ and $𝔼\vert\log X _ {2}\vert \lt \infty$, so $\theta _ {j} = \exp(𝔼[\log X _ {j}]) \in (0, \infty)$ satisfies $\log\theta _ {2} - \log\theta _ {1} = 𝔼[\log X _ {2}] - 𝔼[\log X _ {1}]$ identically and $(\theta _ {2} - \theta _ {1})/\theta _ {1} = \exp(𝔼[\log X _ {2}] - 𝔼[\log X _ {1}]) - 1$ exactly. Note carefully that when conditional dispersion differs across groups, the geometric-mean ranking $\theta _ {2} \gtrless \theta _ {1}$ need not even share the same sign as the arithmetic-mean ranking $𝔼[X _ {2}] \gtrless 𝔼[X _ {1}]$: if $\log X _ {j} \sim \mathrm{N}(\mu _ {j}, \sigma _ {j}^{2})$, then $\log(\theta _ {2}/\theta _ {1}) = \mu _ {2} - \mu _ {1}$ whereas $\log(𝔼[X _ {2}]/𝔼[X _ {1}]) = (\mu _ {2} - \mu _ {1}) + \frac{1}{2}(\sigma _ {2}^{2} - \sigma _ {1}^{2})$ (`hansen_2022_probabilitystatistics :: Theorem 5.3`), so $(\mu _ {1}, \sigma _ {1}^{2}) = (0.1, 0)$ and $(\mu _ {2}, \sigma _ {2}^{2}) = (0, 1)$ give $𝔼[\log X _ {2}] - 𝔼[\log X _ {1}] = -0.1 \lt 0$ ($\theta _ {2} \lt \theta _ {1}$) while $𝔼[X _ {2}] = e^{0.5} \gt e^{0.1} = 𝔼[X _ {1}]$.

**Note.** The chapter compares the expected logarithms immediately after defining the two geometric means. Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 207-207; proof lines 186-192; manuscript p. 17.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L109-L136)
