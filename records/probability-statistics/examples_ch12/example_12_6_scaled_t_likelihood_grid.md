[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.6 scaled t likelihood grid)

**Depends on:** Procedure (12.6 multidimensional grid search)

**Statement.**
To illustrate, Figure 12.4(a) displays a scaled student t negative log-likelihood function as a function of the degrees of freedom parameter $r$ and scale parameter $v$. The data are demeaned log wages for Hispanic women with 10 to 15 years of work experience $(n=511)$. This model nests the log normal distribution. By demeaning the series we eliminate the location parameter so we focus on an easy-to-display two-dimensional problem. Figure 12.4(a) displays a contour plot of the negative log-likelihood function for $r \in[2.1,20]$ and $v \in[.1, .7]$, with steps of 0.2 for $r$ and 0.001 for $v$. The number of gridpoints in the two dimensions are 90 and 401 respectively, with a total of 36,090 gridpoints calculated. (A simpler array of 1800 gridpoints are displayed in the figure by the dots.) The global minimum found by grid search is $\widehat{r}=5.4$ and $\widehat{v}=.211$, and is shown at the center of the contour sets.

**Note (addendum).** The text states the scale range [.1, .7] with step 0.001 and 401 scale gridpoints (36,090 total); [.1, .7] at step 0.001 has 601 points, whereas Figure 12.4(a) plots v over [0.1, 0.5], which gives 401 points.

**Note (addendum).** Mathematical completion: Modeling the demeaned log-wage observations $X _ {1}, \dots, X _ {n}$ as $X _ {i} = v T _ {i}$ with $T _ {i} \sim t _ {r}$ (`Definition (3.14 scaled Student t distribution)`) yields the negative log-likelihood $f(r, v) = -n\log\Gamma(\frac{r+1}{2}) + n\log\Gamma(\frac{r}{2}) + \frac{n}{2}\log(\pi r) + n\log v + \frac{r+1}{2}\sum _ {i=1}^{n}\log(1 + \frac{X _ {i}^{2}}{rv^{2}})$, which is $C^{\infty}$ and finite on all of $(r, v) \in (0, \infty)^{2}$ (restricting the grid to $r \ge 2.1 \gt 2$ imposes finite variance $\mathop{\mathrm{var}}\nolimits[X _ {i}] = \frac{r}{r - 2}v^{2}$ from `Result (3.14 scaled Student t variance)`, not domain existence of the likelihood). Also, the normal distribution $\mathrm{N}(0, v^{2})$ for log wages (log-normal raw wages) is nested on the boundary as $r \to \infty$ rather than at a finite $r \in (0, \infty)$, since Stirling's formula and $(1 + \frac{x^{2}}{rv^{2}})^{-(r+1)/2} \to e^{-x^{2}/(2v^{2})}$ give $\lim _ {r \to \infty}f(r, v) = \frac{n}{2}\log(2\pi) + n\log v + \frac{1}{2v^{2}}\sum _ {i=1}^{n}X _ {i}^{2}$.

**Note.** Section 3.14 introduces the Student t distribution. The grid in this passage varies degrees of freedom r and scale v. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 384-384; manuscript p. 259.
