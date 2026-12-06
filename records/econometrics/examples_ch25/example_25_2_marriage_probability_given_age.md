[Econometrics: records](../README.md) / [`examples_ch25`](README.md)

### Example (25.2 marriage probability given age)

**Depends on:** Definition (25.2 response probability)

**Statement.**
To illustrate, consider the probability of marriage given age. We use the cps09mar dataset, take the subset of men with a college degree $(n=6441)$, set $Y=1$ if the individual is married or widowed but not separated or divorced ${ }^{1}$ and set $Y=0$ otherwise. The regressor is age which takes values in [19,80].

In Figure 25.1(a) we plot two estimates of $P(x)$. The filled circles are nonparametric estimates - the empirical marriage frequency for each age - and the solid line is our preferred specification (a probit spline model, described below). What seems apparant is that the probability of marriage is near zero for age $=19$, increases linearly to 80\% around age $=35$, remains roughly flat at 80\% for ages 40-65, and increases for higher ages.

*[Figure 25.1: image not reproduced; see manuscript p. 812.]*
Figure 25.1: Probability of Marriage Given Age for College Educated Men

**Note (addendum).** Mathematical completion: Because `age` is recorded in integer years $a \in \lbrace19, \dots, 80\rbrace$, the nonparametric empirical marriage frequency at age $a$ is the cell mean $\widehat{P}(a) = n _ {a}^{-1}\sum _ {i=1}^{n}Y _ {i}\mathbb{1}\lbrace\mathit{age} _ {i} = a\rbrace$ where $n _ {a} := \sum _ {i=1}^{n}\mathbb{1}\lbrace\mathit{age} _ {i} = a\rbrace$, which is well-defined whenever $n _ {a} \ge 1$, coincides with saturated dummy-variable OLS on $\lbrace\mathbb{1}\lbrace\mathit{age} = a\rbrace\rbrace _ {a=19}^{80}$, automatically satisfies $0 \le \widehat{P}(a) \le 1$, and conditionally on $\lbrace\mathit{age} _ {i}\rbrace _ {i=1}^{n}$ under i.i.d. sampling has exact mean $P(a)$ and variance $P(a)(1 - P(a))/n _ {a}$ (`hansen_2022_probabilitystatistics :: Result (3.4 binomial moments)`).

**Note.** Footnote 1 specifies that marital equals 1, 2, 3, or 4. Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 32-37; manuscript p. 811-812.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
