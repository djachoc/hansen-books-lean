[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.2 sequential wage estimates)

**Depends on:** Theorem 7.1

**Statement.**
To illustrate the effect of sample size on the least squares estimator consider the least squares regression

$$
    \log ( \mathit{wage})=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2}+\beta _ {4}+e .
$$

We use the sample of 24,344 white men from the March 2009 CPS. We randomly sorted the observations and sequentially estimated the model by least squares starting with the first 5 observations and continuing until the full sample is used. The sequence of estimates are displayed in Figure 7.1. You can see how the least squares estimate changes with the sample size. As the number of observations increases it settles down to the full-sample estimate $\widehat{\beta} _ {1}=0.114$.

*[Figure 7.1: image not reproduced; see manuscript p. 164.]*
Figure 7.1: The Least-Squares Estimator as a Function of Sample Size

**Note (addendum).** Mathematical completion: Because the specification includes $k = 4$ regressors ($\mathit{education}$, $\mathit{experience}$, $\mathit{experience}^{2}$, and an intercept), starting sequential estimation at $m = 5 \gt k$ satisfies the necessary sample-size condition $m \ge k$ for $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1:m}) = 4$ (`Assumption 3.1`), though with discrete schooling and experience values small initial subsamples can still exhibit collinearity if fewer than three distinct experience values or two education values appear among the first $m$ draws. Mathematically, stabilization of an entire sequential trajectory $m \mapsto \widehat{\beta} _ {1,m}$ along a single random ordering illustrates almost-sure convergence $\widehat{\beta} _ {m} \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} \beta$ via Kolmogorov's Strong Law of Large Numbers (`hansen_2022_probabilitystatistics :: Theorem 7.12`) combined with continuous mapping on $\lbrace\det\widehat{𝑸} _ {XX,m} \gt 0\rbrace$, which is strictly stronger than $\text{pointwise-in-}m$ convergence in probability (`Theorem 7.1`).

**Note.** Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 96-105; manuscript p. 164.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
