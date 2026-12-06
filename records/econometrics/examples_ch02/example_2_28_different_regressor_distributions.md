[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.28 different regressor distributions)

**Depends on:** Definition 2.5, Definition (2.5 conditional expectation function)

**Statement.**
*[Figure 2.7: image not reproduced; see manuscript p. 47.]*
Figure 2.7: Conditional Expectation and Two Linear Projections

Another defect of linear projection is that it is sensitive to the marginal distribution of the regressors when the conditional mean is nonlinear. We illustrate the issue in Figure 2.7 for a constructed ${ }^{11}$ joint distribution of $Y$ and $X$. The thick line is the nonlinear CEF of $Y$ given $X$. The data are divided in two groups – Group 1 and Group 2 – which have different marginal distributions for the regressor $X$, and Group 1 has a lower mean value of $X$ than Group 2. The separate linear projections of $Y$ on $X$ for these two groups are displayed in the figure by the thin lines. These two projections are distinct approximations to the CEF. A defect with linear projection is that it leads to the incorrect conclusion that the effect of $X$ on $Y$ is different for individuals in the two groups. This conclusion is incorrect because in fact there is no difference in the conditional expectation function. The apparent difference is a by-product of linear approximations to a nonlinear expectation combined with different marginal distributions for the conditioning variables.

${ }^{11}$ The $X$ in Group 1 are N(2, 1), those in Group 2 are N(4, 1), and the conditional distribution of $Y$ given $X$ is $\mathrm{N}(m(X), 1)$ where $m(x)=2 x-x^{2} / 6$. The functions are plotted over $0 \leq x \leq 6$.

**Note (addendum).** Mathematical completion: Derive the exact closed-form linear projections for the two groups in Footnote 11 ($m(x) = 2x - x^{2}/6$, $Y \mid X \sim \mathrm{N}(m(X), 1){}$): for $X \sim \mathrm{N}(\mu, \sigma^{2})$ with $\sigma^{2} = 1$, Stein's lemma (`hansen_2022_probabilitystatistics :: Theorem 15.4`, or direct normal moments $𝔼[X^{2}] = \mu^{2} + 1$ and $\mathop{\mathrm{cov}}\nolimits(X, X^{2}) = 𝔼[X^{3}] - \mu 𝔼[X^{2}] = (\mu^{3} + 3\mu) - \mu(\mu^{2} + 1) = 2\mu$) together with `Result (2.25 equivalence of linear approximation and prediction)` and `Theorem 2.10` yields slope $\beta(\mu) = \frac{\mathop{\mathrm{cov}}\nolimits(X, m(X))}{\mathop{\mathrm{var}}\nolimits[X]} = 𝔼[m^{\prime}(X)] = 2 - \frac{\mu}{3}$ and intercept $\alpha(\mu) = 𝔼[m(X)] - \beta(\mu)\mu = \bigl(2\mu - \frac{\mu^{2} + 1}{6}\bigr) - \bigl(2\mu - \frac{\mu^{2}}{3}\bigr) = \frac{\mu^{2} - 1}{6}$. Evaluating at $\mu _ {1} = 2$ (Group 1) gives $𝒫 _ {1}[Y \mid 1, X] = \frac{1}{2} + \frac{4}{3}X$, whereas evaluating at $\mu _ {2} = 4$ (Group 2) gives $𝒫 _ {2}[Y \mid 1, X] = \frac{5}{2} + \frac{2}{3}X$—halving the linear projection slope from ${4}/3$ to ${2}/3$ purely from shifting $𝔼[X]$ under a common nonlinear CEF.

**Note.** Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1606-1609, 2176-2176; manuscript p. 47.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
