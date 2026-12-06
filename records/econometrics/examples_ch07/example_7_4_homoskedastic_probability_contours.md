[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.4 homoskedastic probability contours)

**Depends on:** Result (7.4 correlation of two slope estimators)

**Statement.**
For illustration, Figure 7.3(a) displays the probability contours of the joint asymptotic distribution of $\widehat{\beta} _ {1}-\beta _ {1}$ and $\widehat{\beta} _ {2}-\beta _ {2}$ when $\beta _ {1}=\beta _ {2}=0$ and $\rho=0.5$. The coefficient estimators are negatively correlated because the regressors are positively correlated. This means that if $\widehat{\beta} _ {1}$ is unusually negative, it is likely that $\widehat{\beta} _ {2}$ is unusually positive, or conversely. It is also unlikely that we will observe both $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ unusually large and of the same sign.

**Note (addendum).** Mathematical completion: Assuming $\sigma^{2} \gt 0$, $\rho = 1/2$ gives $𝑽 _ {\beta}^{0} = \frac{4\sigma^{2}}{3}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr] \gt 0$ with precision matrix $(𝑽 _ {\beta}^{0})^{-1} = \sigma^{-2}𝑸 _ {XX} = \sigma^{-2}\bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1}\bigr]$, so the density contours of the Gaussian approximation to $\widehat{\beta} - \beta$ (`Definition (5.3 multivariate normal distribution)`) are the ellipses $\lbrace b \in ℝ^{2} : b _ {1}^{2} + b _ {1}b _ {2} + b _ {2}^{2} = c\rbrace$ ($c \gt 0$), whose major axis lies along the negatively sloped line $b _ {2} = -b _ {1}$ (eigenvalue $2\sigma^{2}$ of $𝑽 _ {\beta}^{0}$) and minor axis along $b _ {2} = b _ {1}$ (eigenvalue $\frac{2}{3}\sigma^{2}$).

**Note.** Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 275-275; manuscript p. 168.
