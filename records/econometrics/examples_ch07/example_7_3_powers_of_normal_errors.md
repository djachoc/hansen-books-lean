[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.3 powers of normal errors)

**Depends on:** Theorem 7.3

**Statement.**
Another example is shown in Figure 7.2(b). Here the model is $Y=\beta+e$ where

$$
    e=\frac{u^{r}-𝔼\left[u^{r}\right]}{\left(𝔼\left[u^{2 r}\right]-\left(𝔼\left[u^{r}\right]\right)^{2}\right)^{1 / 2}} \qquad (7.12)
$$

and $u \sim \mathrm{\nobreakspace N}(0,1)$. We show the sampling distribution of $\sqrt{n}(\widehat{\beta}-\beta)$ for $n=100$, varying $r=1,4,6$ and 8. As $r$ increases, the sampling distribution becomes highly skewed and non-normal. The lesson from Figure 7.2 is that the N(0,1) asymptotic approximation is never guaranteed to be accurate.

*[Figure 7.2: image not reproduced; see manuscript p. 168.]*
(a) Double Pareto Error     (b) Error Process (7.12)

Figure 7.2: Density of Normalized OLS Estimator

**Note (addendum).** Mathematical completion: For $u \sim \mathrm{N}(0, 1)$ and any integer $r \ge 1$, `Theorem 5.1` gives finite moments $𝔼[u^{2r}] = (2r - 1)!!$, $𝔼[u^{r}] = 0$ for odd $r$, and $𝔼[u^{r}] = (r - 1)!!$ for even $r$; since $u^{r}$ is nonconstant a.s., strict Cauchy–Schwarz gives $\mathop{\mathrm{var}}\nolimits[u^{r}] = 𝔼[u^{2r}] - (𝔼[u^{r}])^{2} \gt 0$, so $e$ in (7.12) is well-defined with $𝔼[e] = 0$, $\mathop{\mathrm{var}}\nolimits[e] = 1$, and finite moments of all orders (`Assumption 7.2` holds with $X \equiv 1$, $\widehat{\beta} = \bar{Y}$, and $\sqrt{n}(\widehat{\beta} - \beta) = n^{-1/2}\sum _ {i=1}^{n} e _ {i} \xrightarrow{d} \mathrm{N}(0, 1){}$). For even powers $r \in \lbrace4, 6, 8\rbrace$, $u^{r} \ge 0$ makes $e$ bounded below at $-𝔼[u^{r}]/\sqrt{\mathop{\mathrm{var}}\nolimits[u^{r}]}$ with rapidly growing third cumulant $\kappa _ {3}(e) = 𝔼[e^{3}] \approx (3r - 1)!!/((2r - 1)!!)^{3/2}$ (e.g., $\kappa _ {3} \approx 4.57$ at $r = 4$ and $\kappa _ {3} \approx 67.0$ at $r = 8$), inflating the leading $-n^{-1/2}(\kappa _ {3}/6)(x^{2} - 1)\phi(x)$ Edgeworth skewness distortion at $n = 100$ (`hansen_2022_probabilitystatistics :: Result (9.8 Edgeworth expansion of the sample mean)`).

**Note.** Figure 7.2 contains both simulation panels. The Double Pareto simulation is described in the preceding passage. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 249-260; manuscript p. 167-168.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
