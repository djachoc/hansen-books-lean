[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.21 DFBETA)

**Depends on:** Definition (3.21 influential observation)

**Statement.**
To determine if any individual observations are influential in this sense several diagnostics have been proposed (some names include DFITS, Cook's Distance, and Welsch Distance). Unfortunately, from a statistical perspective it is difficult to recommend these diagnostics for applications as they are not based on statistical theory. Probably the most relevant measure is the change in the coefficient estimates given in (3.48).
The ratio of these changes to the coefficient's standard error is called its DFBETA, and is a postestimation diagnostic available in Stata. While there is no magic threshold, the concern is whether or not an individual observation meaningfully changes an estimated coefficient of interest.

**Referenced equations:**

$$
    \widehat{\beta}-\widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} . \qquad (3.48)
$$

**Note (addendum).** Mathematical completion: Formally, for observation $i \in \lbrace1, \dots, n\rbrace$ and regressor $j \in \lbrace1, \dots, k\rbrace$ under $n \gt k + 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$, Belsley, Kuh and Welsch (1980, p. 13) and Stata's `dfbeta` define $\mathrm{DFBETA} _ {ij} := \frac{\widehat{\beta} _ {j} - \widehat{\beta} _ {(-i),j}}{s _ {(-i)}\sqrt{[(𝑿^{\prime}𝑿)^{-1}] _ {jj}}} = \frac{[(𝑿^{\prime}𝑿)^{-1}X _ {i}] _ {j}\widehat{e} _ {i}}{(1 - h _ {ii})s _ {(-i)}\sqrt{[(𝑿^{\prime}𝑿)^{-1}] _ {jj}}}$, where $s _ {(-i)}^{2} := \frac{1}{n - k - 1}\sum _ {m \ne i}(Y _ {m} - X _ {m}^{\prime}\widehat{\beta} _ {(-i)})^{2} \gt 0$ is the leave-one-out bias-corrected error variance estimator (some texts replace $s _ {(-i)}$ with the full-sample $s \gt 0$; well-posedness requires positive residual variance on the deleted sample).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1202-1203; manuscript p. 85.

**Note (references).** (1) Belsley, David A., Edwin Kuh, and Roy E. Welsch (1980): *Regression Diagnostics: Identifying Influential Data and Sources of Collinearity*, Wiley. · [DOI 10.1002/0471725153](https://doi.org/10.1002/0471725153) · [ISBN 0-471-05856-4](https://openlibrary.org/books/OL4415962M)
