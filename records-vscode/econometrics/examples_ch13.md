<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 4 entries (4 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (13.3 estimators as method of moments)

**Depends on:** Definition (13.3 method of moments estimator)

**Statement.**
We now show how most of the estimators discussed so far in the textbook can be written as method of moments estimators.

**Mean**: Set $g_{i}(\mu)=Y_{i}-\mu$. The MME is $\widehat{\mu}=\frac{1}{n} \sum_{i=1}^{n} Y_{i}$.

**Mean and Variance**: Set

$$
g_{i}\left(\mu, \sigma^{2}\right)=\binom{Y_{i}-\mu}{\left(Y_{i}-\mu\right)^{2}-\sigma^{2}} .
$$

The MME are $\widehat{\mu}=\frac{1}{n} \sum_{i=1}^{n} Y_{i}$ and $\widehat{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n}\left(Y_{i}-\widehat{\mu}\right)^{2}$.

**OLS**: Set $g_{i}(\beta)=X_{i}\left(Y_{i}-X_{i}^{\prime} \beta\right)$. The MME is $\widehat{\beta}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \boldsymbol{Y}\right)$.

**OLS and Variance**: Set

$$
g_{i}\left(\beta, \sigma^{2}\right)=\binom{X_{i}\left(Y_{i}-X_{i}^{\prime} \beta\right)}{\left(Y_{i}-X_{i}^{\prime} \beta\right)^{2}-\sigma^{2}} .
$$

The MME is $\widehat{\beta}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \boldsymbol{Y}\right)$ and $\widehat{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n}\left(Y_{i}-X_{i}^{\prime} \widehat{\beta}\right)^{2}$.

**Multivariate Least Squares, vector form**: Set $g_{i}(\beta)=\bar{X}_{i}^{\prime}\left(Y_{i}-\bar{X}_{i} \beta\right)$. The MME is $\widehat{\beta}=\left(\sum_{i=1}^{n} \bar{X}_{i}^{\prime} \bar{X}_{i}\right)^{-1}\left(\sum_{i=1}^{n} \bar{X}_{i} Y_{i}\right)$ which is (11.4).

**Multivariate Least Squares, matrix form**: Set $g_{i}(\boldsymbol{B})=\operatorname{vec}\left(X_{i}\left(Y_{i}^{\prime}-X_{i}^{\prime} \boldsymbol{B}\right)\right)$. The MME is $\widehat{\boldsymbol{B}}=\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} Y_{i}^{\prime}\right)$ which is (11.6).

**Seemingly Unrelated Regression**: Set

$$
g_{i}(\beta, \Sigma)=\binom{\bar{X}_{i} \Sigma^{-1}\left(Y_{i}-\bar{X}_{i}^{\prime} \beta\right)}{\operatorname{vec}\left(\Sigma-\left(Y_{i}-\bar{X}_{i}^{\prime} \beta\right)\left(Y_{i}-\bar{X}_{i}^{\prime} \beta\right)^{\prime}\right)} .
$$

The MME is $\widehat{\beta}=\left(\sum_{i=1}^{n} \bar{X}_{i} \widehat{\Sigma}^{-1} \bar{X}_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} \bar{X}_{i} \widehat{\Sigma}^{-1} Y_{i}\right)$ and $\widehat{\Sigma}=n^{-1} \sum_{i=1}^{n}\left(Y_{i}-\bar{X}_{i}^{\prime} \widehat{\beta}\right)\left(Y_{i}-\bar{X}_{i}^{\prime} \widehat{\beta}\right)^{\prime}$.

**IV**: Set $g_{i}(\beta)=Z_{i}\left(Y_{i}-X_{i}^{\prime} \beta\right)$. The MME is $\widehat{\beta}=\left(\boldsymbol{Z}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{Z}^{\prime} \boldsymbol{Y}\right)$.

**Generated Regressors**: Set

$$
g_{i}(\beta, \boldsymbol{A})=\binom{\boldsymbol{A}^{\prime} Z_{i}\left(Y_{i}-Z_{i}^{\prime} \boldsymbol{A} \beta\right)}{\operatorname{vec}\left(Z_{i}\left(X_{i}^{\prime}-Z_{i}^{\prime} \boldsymbol{A}\right)\right)} .
$$

The MME is $\widehat{\boldsymbol{A}}=\left(\sum_{i=1}^{n} Z_{i} Z_{i}^{\prime}\right)^{-1}\left(\sum_{i=1}^{n} Z_{i} X_{i}^{\prime}\right)$ and $\widehat{\beta}=\left(\widehat{\boldsymbol{A}}^{\prime} \boldsymbol{Z}^{\prime} \boldsymbol{Z} \widehat{\boldsymbol{A}}\right)^{-1}\left(\widehat{\boldsymbol{A}}^{\prime} \boldsymbol{Z}^{\prime} \boldsymbol{Y}\right)$.

**Referenced equations:**

$$
\widehat{\beta}=\left(\overline{\boldsymbol{X}}^{\prime} \overline{\boldsymbol{X}}\right)^{-1}\left(\overline{\boldsymbol{X}}^{\prime} \boldsymbol{Y}\right)=\left(\sum_{i=1}^{n} \bar{X}_{i}^{\prime} \bar{X}_{i}\right)^{-1}\left(\sum_{i=1}^{n} \bar{X}_{i}^{\prime} Y_{i}\right) . \tag{11.4}
$$

$$
\widehat{\boldsymbol{B}}=\left(\widehat{\beta}_{1}, \widehat{\beta}_{2}, \cdots, \widehat{\beta}_{m}\right)=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \boldsymbol{Y}\right) . \tag{11.6}
$$

**Note (printed slip).** In the vector-form Multivariate Least Squares formula, the second factor prints $\sum_{i=1}^{n} \bar{X}_{i} Y_{i}$ with an untransposed regressor matrix; read $\sum_{i=1}^{n} \bar{X}_{i}^{\prime} Y_{i}$ as in (11.4).

**Note (addendum).** Mathematical completion: Finite-sample well-posedness and exact equation counting across the nine examples require three qualifications: (1) *Invertibility conditions*: OLS and OLS-with-variance require $\boldsymbol{X}^{\prime}\boldsymbol{X} > 0$ ($\operatorname{rank}(\boldsymbol{X}) = k$, $n \ge k$; note $\widehat{\sigma}^{2} \ge 0$ always, with $\widehat{\sigma}^{2} > 0$ when $\boldsymbol{Y} \notin \operatorname{col}(\boldsymbol{X})$); vector-form Multivariate Least Squares requires $\sum_{i=1}^{n}\bar{X}_{i}^{\prime}\bar{X}_{i} > 0$; matrix-form Multivariate Least Squares ($\operatorname{vec}(X_{i}(Y_{i}^{\prime} - X_{i}^{\prime}\boldsymbol{B})) = (\boldsymbol{I}_{m} \otimes X_{i})\operatorname{vec}(Y_{i}^{\prime} - X_{i}^{\prime}\boldsymbol{B})$ giving $mk$ equations in $mk$ entries of $\boldsymbol{B} \in \mathbb{R}^{k \times m}$) requires $\sum_{i=1}^{n}X_{i}X_{i}^{\prime} > 0$; IV requires square nonsingular $\det(\boldsymbol{Z}^{\prime}\boldsymbol{X}) \ne 0$; and Generated Regressors ($X_{i}, \beta \in \mathbb{R}^{k}$, $Z_{i} \in \mathbb{R}^{\ell}$, $\boldsymbol{A} \in \mathbb{R}^{\ell \times k}$, a triangular system of $k + \ell k$ equations in $k + \ell k$ unknowns) requires $\boldsymbol{Z}^{\prime}\boldsymbol{Z} > 0$ and $\operatorname{rank}(\boldsymbol{Z}^{\prime}\boldsymbol{X}) = k$ so $\widehat{\boldsymbol{A}}^{\prime}\boldsymbol{Z}^{\prime}\boldsymbol{Z}\widehat{\boldsymbol{A}} = \boldsymbol{X}^{\prime}\boldsymbol{Z}(\boldsymbol{Z}^{\prime}\boldsymbol{Z})^{-1}\boldsymbol{Z}^{\prime}\boldsymbol{X} > 0$ (yielding $\widehat{\beta} = \widehat{\beta}_{2\mathrm{sls}}$). (2) *SUR symmetry redundancy and transpose switch*: In the SUR display, $\bar{X}_{i}$ switches transpose convention relative to vector-form Multivariate Least Squares ($k \times m$ in $Y_{i} - \bar{X}_{i}^{\prime}\beta$ vs $m \times k$ in $Y_{i} - \bar{X}_{i}\beta$ above). Moreover, because $\Sigma \in \mathbb{R}^{m \times m}$ and $(Y_{i} - \bar{X}_{i}^{\prime}\beta)(Y_{i} - \bar{X}_{i}^{\prime}\beta)^{\prime}$ are symmetric, $\Sigma$ has only $m(m + 1)/2$ free parameters while $\operatorname{vec}(\Sigma - (Y_{i} - \bar{X}_{i}^{\prime}\beta)(Y_{i} - \bar{X}_{i}^{\prime}\beta)^{\prime})$ writes $m^{2}$ equations with $m(m - 1)/2$ duplicate off-diagonal pairs; a non-redundant just-identified $\ell = k + m(m + 1)/2$ representation replaces $\operatorname{vec}$ by the half-vectorization $\operatorname{vech}$. (3) *Coupled nonlinear SUR equations*: Unlike OLS-with-variance or Generated Regressors (which solve recursively in closed form), the SUR equations for $(\widehat{\beta}, \widehat{\Sigma})$ are mutually coupled fixed-point equations (matching the Gaussian SUR score equations / iterated FGLS), requiring $\widehat{\Sigma} > 0$ ($n \ge m + k_{\max}$) at the solution and potentially admitting multiple roots in finite samples.

**Note.** Section 13.3 Method of Moments Estimators. Source passage: Ch_13/Ch_13.md, lines 45-87; manuscript p. 415-416.

---

### Example (13.21 exclusion restriction as overidentifying restriction)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
For example, take the linear model $Y=\beta_{1}^{\prime} X_{1}+\beta_{2}^{\prime} X_{2}+e$ with $\mathbb{E}\left[X_{1} e\right]=0$ and $\mathbb{E}\left[X_{2} e\right]=0$. It is possible that $\beta_{2}=0$ so that the linear equation may be written as $Y=\beta_{1}^{\prime} X_{1}+e$. However, it is possible that $\beta_{2} \neq 0$. In this case it is impossible to find a value of $\beta_{1}$ such that both $\mathbb{E}\left[X_{1}\left(Y-X_{1}^{\prime} \beta_{1}\right)\right]=0$ and $\mathbb{E}\left[X_{2}\left(Y-X_{1}^{\prime} \beta_{1}\right)\right]=0$ hold simultaneously. In this sense an exclusion restriction can be seen as an overidentifying restriction.

**Note (addendum).** Mathematical completion: The assertion that when $\beta_{2} \ne 0$ no $b_{1} \in \mathbb{R}^{k_{1}}$ can simultaneously satisfy $\mathbb{E}[X_{1}(Y - X_{1}^{\prime}b_{1})] = 0$ and $\mathbb{E}[X_{2}(Y - X_{1}^{\prime}b_{1})] = 0$ implicitly requires positive definiteness of the joint regressor second-moment matrix $\boldsymbol{Q}_{XX} := \mathbb{E}[XX^{\prime}] > 0$ with blocks $\boldsymbol{Q}_{rs} := \mathbb{E}[X_{r}X_{s}^{\prime}]$ ($r, s \in \{1, 2\}$; `Assumption 7.1`, with $\mathbb{E}[Y^{2}], \mathbb{E}\|X\|^{2} < \infty$). Substituting $Y = X_{1}^{\prime}\beta_{1} + X_{2}^{\prime}\beta_{2} + e$ and $\mathbb{E}[X_{1}e] = 0$, $\mathbb{E}[X_{2}e] = 0$ gives $\mathbb{E}[X_{1}(Y - X_{1}^{\prime}b_{1})] = \boldsymbol{Q}_{11}(\beta_{1} - b_{1}) + \boldsymbol{Q}_{12}\beta_{2} = 0 \iff b_{1} = \beta_{1} + \boldsymbol{Q}_{11}^{-1}\boldsymbol{Q}_{12}\beta_{2}$; plugging this unique candidate into the second block yields $\mathbb{E}[X_{2}(Y - X_{1}^{\prime}b_{1})] = (\boldsymbol{Q}_{22} - \boldsymbol{Q}_{21}\boldsymbol{Q}_{11}^{-1}\boldsymbol{Q}_{12})\beta_{2} = \boldsymbol{Q}_{22\cdot 1}\beta_{2}$. Because $\boldsymbol{Q}_{XX} > 0$ implies the Schur complement $\boldsymbol{Q}_{22\cdot 1} > 0$ (Horn and Johnson (2012, Result (Eq. 7.7.5))), $\boldsymbol{Q}_{22\cdot 1}\beta_{2} \ne 0$ for every $\beta_{2} \ne 0$ (counterexample without $\boldsymbol{Q}_{XX} > 0$: if $X_{2} = \boldsymbol{A}^{\prime}X_{1}$ is collinear with $X_{1}$, then $\boldsymbol{Q}_{22\cdot 1} = 0$ and $b_{1} = \beta_{1} + \boldsymbol{A}\beta_{2}$ solves both moment equations even when $\beta_{2} \ne 0$).

**Note.** Section 13.21 OverIdentification Test. Source passage: Ch_13/Ch_13.md, lines 649-649; manuscript p. 429.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (13.27 conditional moment models)

**Depends on:** Definition (13.27 conditional moment equation model)

**Statement.**
For example, the linear model $Y=X^{\prime} \beta+e$ with instruments $Z$ falls into this class under the assumption $\mathbb{E}[e \mid Z]=0$. In this case $e_{i}(\beta)=Y_{i}-X_{i}^{\prime} \beta$.

It is also helpful to realize that conventional regression models also fall into this class except that in this case $X=Z$. For example, in linear regression $e_{i}(\beta)=Y_{i}-X_{i}^{\prime} \beta$, while in a nonlinear regression model $e_{i}(\beta)=Y_{i}-m\left(X_{i}, \beta\right)$. In a joint model of the conditional expectation $\mathbb{E}[Y \mid X=x]=x^{\prime} \beta$ and variance $\operatorname{var}[Y \mid X=x]=f(x)^{\prime} \gamma$, then

$$
e_{i}(\beta, \gamma)=\left\{\begin{array}{c}
Y_{i}-X_{i}^{\prime} \beta \\
\left(Y_{i}-X_{i}^{\prime} \beta\right)^{2}-f\left(X_{i}\right)^{\prime} \gamma
\end{array} .\right.
$$

Here $s=2$.

**Note (addendum).** Mathematical completion: In the joint conditional mean and variance system ($s = 2$), well-posedness of $\mathbb{E}[e_{i}(\beta, \gamma) \mid X_{i}] = 0$ $\mathbb{P}$-a.s. requires $\mathbb{E}[Y_{i}^{2} \mid X_{i}] < \infty$ a.s. (guaranteed when $\mathbb{E}[Y_{i}^{2}] < \infty$) and Borel measurability of $f(X_{i})$: at $(\beta_{0}, \gamma_{0})$, $\mathbb{E}[Y_{i} - X_{i}^{\prime}\beta_{0} \mid X_{i}] = 0$ a.s. means $\mathbb{E}[Y_{i} \mid X_{i}] = X_{i}^{\prime}\beta_{0}$ a.s., and substituting this into the second coordinate gives $\mathbb{E}[(Y_{i} - X_{i}^{\prime}\beta_{0})^{2} - f(X_{i})^{\prime}\gamma_{0} \mid X_{i}] = \operatorname{var}[Y_{i} \mid X_{i}] - f(X_{i})^{\prime}\gamma_{0} = 0$ a.s., which additionally requires $f(X_{i})^{\prime}\gamma_{0} \ge 0$ a.s. (and $f(X_{i})^{\prime}\gamma_{0} > 0$ a.s. for nondegenerate optimal weighting in `Definition (13.27 optimal instrument in conditional moment models)`).

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 847-858; manuscript p. 434.

---

### Example (13.27 optimal instrument in linear IV and regression)

**Depends on:** Definition (13.27 optimal instrument in conditional moment models), Definition (13.8 efficient GMM estimator)

**Statement.**
In the linear model $e_{i}(\beta)=Y_{i}-X_{i}^{\prime} \beta$ note that $R_{i}=-\mathbb{E}\left[X_{i} \mid Z_{i}\right]$ and $\sigma_{i}^{2}=\mathbb{E}\left[e_{i}^{2} \mid Z_{i}\right]$. This means the optimal instrument is $A_{i}=\sigma_{i}^{-2} \mathbb{E}\left[X_{i} \mid Z_{i}\right]$. In the case of linear regression $X_{i}=Z_{i}$ so $A_{i}=\sigma_{i}^{-2} Z_{i}$. Hence efficient GMM is equivalent to GLS!

In the case of endogenous variables note that the efficient instrument $A_{i}$ involves the estimation of the conditional mean of $X$ given $Z$. In other words, to get the best instrument for $X$ we need the best conditional mean model for $X$ given $Z$ not just an arbitrary linear projection. The efficient instrument is also inversely proportional to the conditional variance of $e$. This is the same as the GLS estimator; namely that improved efficiency can be obtained if the observations are weighted inversely to the conditional variance of the errors.

**Note (addendum).** Mathematical completion: Well-posedness of $A_{i} = \sigma_{i}^{-2}\mathbb{E}[X_{i} \mid Z_{i}]$ requires $\mathbb{E}\|X_{i}\| < \infty$, strict conditional variance positivity $\sigma_{i}^{2} = \mathbb{E}[e_{i}^{2} \mid Z_{i}] > 0$ a.s., and nonsingularity/finiteness of $\boldsymbol{V}_{*}^{-1} := \mathbb{E}[\sigma_{i}^{-2}\mathbb{E}[X_{i} \mid Z_{i}]\mathbb{E}[X_{i} \mid Z_{i}]^{\prime}] > 0$. When $X_{i} = Z_{i}$, measurability gives $\mathbb{E}[X_{i} \mid X_{i}] = X_{i}$ a.s., so the sample moment equation $n^{-1}\sum_{i=1}^{n}\sigma_{i}^{-2}X_{i}(Y_{i} - X_{i}^{\prime}\widehat{\beta}) = 0$ has exact closed-form solution $\widehat{\beta}_{\mathrm{gls}} = (\sum_{i=1}^{n}\sigma_{i}^{-2}X_{i}X_{i}^{\prime})^{-1}(\sum_{i=1}^{n}\sigma_{i}^{-2}X_{i}Y_{i})$ with asymptotic variance $(\mathbb{E}[\sigma_{i}^{-2}X_{i}X_{i}^{\prime}])^{-1}$. With endogenous $X_{i}$, linear efficient GMM on $Z_{i}$ attains Chamberlain's bound $\boldsymbol{V}_{*}$ if and only if $\sigma_{i}^{-2}\mathbb{E}[X_{i} \mid Z_{i}] = \boldsymbol{C}\Omega^{-1}Z_{i}$ a.s. for a nonsingular $k \times k$ matrix $\boldsymbol{C}$ (for instance when $\mathbb{E}[X_{i} \mid Z_{i}] = \Gamma^{\prime}Z_{i}$ is linear and $\sigma_{i}^{2} \equiv \sigma^{2}$ is constant, where 2SLS is semiparametrically efficient; Newey and McFadden (1994, Section 5.4)).

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 874-876; manuscript p. 435.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
