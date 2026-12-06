[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.3 method of moments estimator)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
In this section we consider the just-identified case $\ell=k$.

Define the sample analog of (13.5)

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) . \qquad (13.2)
$$

The **method of moments estimator (MME)** $\widehat{\beta} _ {\mathrm{mm}}$ is the parameter value which sets $\bar{g} _ {n}(\beta)=0$. Thus

$$
    \bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{mm}}\right)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}\left(\widehat{\beta} _ {\mathrm{mm}}\right)=0 . \qquad (13.3)
$$

The equations (13.3) are known as the **estimating equations** as they are the equations which determine the estimator $\widehat{\beta} _ {\mathrm{mm}}$.

**Referenced equations:**

$$
    𝔼\left[g _ {i}(\beta)\right]=0 \qquad (13.1)
$$

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

**Note (printed slip).** The text introduces (13.2) as the sample analog of (13.5); read (13.1), the general population moment equation.

**Note (addendum).** Mathematical completion: Even in the just-identified case $\ell = k$, finite-sample existence, uniqueness, and Borel measurability of an exact root $\widehat{\beta} _ {\mathrm{mm}} \in B$ solving $\bar{g} _ {n}(\beta) = 0$ are not automatic (`hansen_2022_probabilitystatistics :: Definition (11.9 moment equation estimator)`): in linear IV $\bar{g} _ {n}(\beta) = n^{-1}(𝒁^{\prime}𝒀 - 𝒁^{\prime}𝑿\beta) = 0$, existence and uniqueness require $\det(𝒁^{\prime}𝑿) \ne 0$ (which can fail with positive probability for discrete regressors/instruments), while for nonlinear moments on $B \subseteq ℝ^{k}$ (such as $g _ {i}(\beta) = Y _ {i} - e^{\beta}$ on $B = ℝ$ when $\bar{Y} _ {n} \le 0$), $\bar{g} _ {n}(\beta) = 0$ may have no solution or multiple solutions. Rigorously, one defines $\widehat{\beta} _ {\mathrm{mm}}$ as a measurable approximate root satisfying $\Vert\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{mm}})\Vert \le \inf _ {\beta \in B}\Vert\bar{g} _ {n}(\beta)\Vert + o _ {p}(n^{-1/2})$; under $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B)$, continuous differentiability of $\bar{g} _ {n}$ near $\beta _ {0}$, $\sup _ {\beta \in 𝒩}\Vert\frac{\partial}{\partial\beta^{\prime}}\bar{g} _ {n}(\beta) - 𝑸(\beta)\Vert \xrightarrow{p} 0$ with $\det 𝑸(\beta _ {0}) \ne 0$, and $\bar{g} _ {n}(\beta _ {0}) \xrightarrow{p} 0$, the Inverse Function Theorem guarantees an exact locally unique root $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{mm}}) = 0$ with probability approaching ${1}$.

**Note.** Section 13.3 Method of Moments Estimators. Source passage: Ch_13/Ch_13.md, lines 27-41; manuscript p. 415.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
