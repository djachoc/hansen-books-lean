[Econometrics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.21 exclusion restriction as overidentifying restriction)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
For example, take the linear model $Y=\beta _ {1}^{\prime} X _ {1}+\beta _ {2}^{\prime} X _ {2}+e$ with $𝔼\left[X _ {1} e\right]=0$ and $𝔼\left[X _ {2} e\right]=0$. It is possible that $\beta _ {2}=0$ so that the linear equation may be written as $Y=\beta _ {1}^{\prime} X _ {1}+e$. However, it is possible that $\beta _ {2} \neq 0$. In this case it is impossible to find a value of $\beta _ {1}$ such that both $𝔼\left[X _ {1}\left(Y-X _ {1}^{\prime} \beta _ {1}\right)\right]=0$ and $𝔼\left[X _ {2}\left(Y-X _ {1}^{\prime} \beta _ {1}\right)\right]=0$ hold simultaneously. In this sense an exclusion restriction can be seen as an overidentifying restriction.

**Note (addendum).** Mathematical completion: The assertion that when $\beta _ {2} \ne 0$ no $b _ {1} \in ℝ^{k _ {1}}$ can simultaneously satisfy $𝔼[X _ {1}(Y - X _ {1}^{\prime}b _ {1})] = 0$ and $𝔼[X _ {2}(Y - X _ {1}^{\prime}b _ {1})] = 0$ implicitly requires positive definiteness of the joint regressor second-moment matrix $𝑸 _ {XX} := 𝔼[XX^{\prime}] \gt 0$ with blocks $𝑸 _ {rs} := 𝔼[X _ {r}X _ {s}^{\prime}]$ ($r, s \in \lbrace1, 2\rbrace$; `Assumption 7.1`, with $𝔼[Y^{2}], 𝔼\Vert X\Vert^{2} \lt \infty$). Substituting $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + e$ and $𝔼[X _ {1}e] = 0$, $𝔼[X _ {2}e] = 0$ gives $𝔼[X _ {1}(Y - X _ {1}^{\prime}b _ {1})] = 𝑸 _ {11}(\beta _ {1} - b _ {1}) + 𝑸 _ {12}\beta _ {2} = 0 \iff b _ {1} = \beta _ {1} + 𝑸 _ {11}^{-1}𝑸 _ {12}\beta _ {2}$; plugging this unique candidate into the second block yields $𝔼[X _ {2}(Y - X _ {1}^{\prime}b _ {1})] = (𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12})\beta _ {2} = 𝑸 _ {22\cdot 1}\beta _ {2}$. Because $𝑸 _ {XX} \gt 0$ implies the Schur complement $𝑸 _ {22\cdot 1} \gt 0$ (Horn and Johnson (2012, Result (Eq. 7.7.5))), $𝑸 _ {22\cdot 1}\beta _ {2} \ne 0$ for every $\beta _ {2} \ne 0$ (counterexample without $𝑸 _ {XX} \gt 0$: if $X _ {2} = 𝑨^{\prime}X _ {1}$ is collinear with $X _ {1}$, then $𝑸 _ {22\cdot 1} = 0$ and $b _ {1} = \beta _ {1} + 𝑨\beta _ {2}$ solves both moment equations even when $\beta _ {2} \ne 0$).

**Note.** Section 13.21 OverIdentification Test. Source passage: Ch_13/Ch_13.md, lines 649-649; manuscript p. 429.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
