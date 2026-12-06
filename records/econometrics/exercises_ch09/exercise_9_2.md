[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.2

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.2** You have two independent samples $\left(Y _ {1 i}, X _ {1 i}\right)$ and $\left(Y _ {2 i}, X _ {2 i}\right)$ both with sample sizes $n$ which satisfy $Y _ {1}=X _ {1}^{\prime} \beta _ {1}+e _ {1}$ and $Y _ {2}=X _ {2}^{\prime} \beta _ {2}+e _ {2}$, where $𝔼\left[X _ {1} e _ {1}\right]=0$ and $𝔼\left[X _ {2} e _ {2}\right]=0$. Let $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ be the OLS estimators of $\beta _ {1} \in ℝ^{k}$ and $\beta _ {2} \in ℝ^{k}$.

(a) Find the asymptotic distribution of $\sqrt{n}\left(\left(\widehat{\beta} _ {2}-\widehat{\beta} _ {1}\right)-\left(\beta _ {2}-\beta _ {1}\right)\right)$ as $n \rightarrow \infty$.

(b) Find an appropriate test statistic for $ℍ _ {0}: \beta _ {2}=\beta _ {1}$.

(c) Find the asymptotic distribution of this statistic under $ℍ _ {0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace(Y _ {1i}, X _ {1i})\rbrace _ {i=1}^{n}$ and $\lbrace(Y _ {2i}, X _ {2i})\rbrace _ {i=1}^{n}$ are mutually independent i.i.d. random samples, each satisfying `Assumption 7.2` ($𝔼[Y _ {m}^{4}] \lt \infty$, $𝔼\Vert X _ {m}\Vert^{4} \lt \infty$, and $𝑸 _ {XX,m} = 𝔼[X _ {m}X _ {m}^{\prime}] \gt 0$ for $m \in \lbrace1, 2\rbrace$), and for parts (b)–(c) assume $𝑽 _ {\beta _ {1}} + 𝑽 _ {\beta _ {2}} \gt 0$ together with consistent covariance estimators $\widehat{𝑽} _ {\beta _ {m}} \xrightarrow{p} 𝑽 _ {\beta _ {m}}$ ($m = 1, 2$).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1085-1091; manuscript p. 250.
