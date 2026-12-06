[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.4 local linear estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition 19.1, Definition (19.3 Nadaraya-Watson estimator)

**Statement.**
The Nadaraya-Watson (NW) estimator is often called a **local constant** estimator as it locally (about $x)$ approximates $m(x)$ as a constant function. One way to see this is to observe that $\widehat{m} _ {\mathrm{nw}}(x)$ solves the minimization problem

$$
    \widehat{m} _ {\mathrm{nw}}(x)=\underset{m}{\mathop{\mathrm{argmin}}\nolimits} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(Y _ {i}-m\right)^{2} .
$$

This is a weighted regression of $Y$ on an intercept only.

This means that the NW estimator is making the local approximation $m(X) \simeq m(x)$ for $X \simeq x$, which means it is making the approximation

$$
    Y=m(X)+e \simeq m(x)+e .
$$

The NW estimator is a local estimator of this approximate model using weighted least squares.

This interpretation suggests that we can construct alternative nonparametric estimators of $m(x)$ by alternative local approximations. Many such local approximations are possible. A popular choice is the **Local Linear (LL)** approximation. Instead of the approximation $m(X) \simeq m(x)$, LL uses the linear approximation $m(X) \simeq m(x)+m^{\prime}(x)(X-x)$. Thus

$$
    Y=m(X)+e \simeq m(x)+m^{\prime}(x)(X-x)+e .
$$

The LL estimator then applies weighted least squares similarly as in NW estimation.

One way to represent the LL estimator is as the solution to the minimization problem

$$
    \left\lbrace\widehat{m} _ {\mathrm{LL}}(x), \widehat{m} _ {\mathrm{LL}}^{\prime}(x)\right\rbrace=\underset{\alpha, \beta}{\mathop{\mathrm{argmin}}\nolimits} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(Y _ {i}-\alpha-\beta\left(X _ {i}-x\right)\right)^{2} .
$$

Another is to write the approximating model as

$$
    Y \simeq Z(X, x)^{\prime} \beta(x)+e
$$

where $\beta(x)=\left(m(x), m^{\prime}(x)\right)^{\prime}$ and

$$
    Z(X, x)=\binom{1}{X-x} .
$$

This is a linear regression with regressor vector $Z _ {i}(x)=Z\left(X _ {i}, x\right)$ and coefficient vector $\beta(x)$. Applying weighted least squares with the kernel weights we obtain the LL estimator

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{LL}}(x) & =\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime}\right)^{-1} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i} \cr
    & =\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} 𝒁^{\prime} 𝑲 𝒀
    \end{aligned}
$$

where $𝑲=\mathop{\mathrm{diag}}\nolimits\left\lbrace K\left(\left(X _ {1}-x\right) / h\right), \ldots, K\left(\left(X _ {n}-x\right) / h\right)\right\rbrace, 𝒁$ is the stacked $Z _ {i}(x)^{\prime}$, and $𝒀$ is the stacked $Y _ {i}$. This expression generalizes the Nadaraya-Watson estimator as the latter is obtained by setting $Z _ {i}(x)=1$ or constraining $\beta=0$. Notice that the matrices $𝒁$ and $𝑲$ depend on $x$ and $h$.

**Note (addendum).** Mathematical completion: Write $S _ {n,r}(x) := \sum _ {i=1}^{n} K((X _ {i} - x)/h)(X _ {i} - x)^{r}$ ($r = 0, 1, 2$) so

$$
    𝒁^{\prime}𝑲𝒁 = \begin{pmatrix} S _ {n,0}(x) & S _ {n,1}(x) \cr S _ {n,1}(x) & S _ {n,2}(x) \end{pmatrix} .
$$

Because $K \ge 0$, Lagrange's identity gives $\det(𝒁^{\prime}𝑲𝒁) = S _ {n,0}(x)S _ {n,2}(x) - S _ {n,1}(x)^{2} = \frac{1}{2}\sum _ {i=1}^{n}\sum _ {j=1}^{n} K\bigl(\frac{X _ {i}-x}{h}\bigr)K\bigl(\frac{X _ {j}-x}{h}\bigr)(X _ {i} - X _ {j})^{2} \ge 0$, proving that $𝒁^{\prime}𝑲𝒁$ is symmetric positive definite (hence invertible, with a unique global minimizer $(\widehat{m} _ {\mathrm{LL}}(x), \widehat{m} _ {\mathrm{LL}}^{\prime}(x))$ of the weighted least-squares objective) if and only if at least two observations $i \ne j$ have distinct regressor values $X _ {i} \ne X _ {j}$ inside the active support $\lbrace v : K((v - x)/h) \gt 0\rbrace$. Whenever $\det(𝒁^{\prime}𝑲𝒁) \gt 0$, ${2 \times 2}$ inversion yields the explicit linear-smoother representation $\widehat{m} _ {\mathrm{LL}}(x) = \sum _ {i=1}^{n} w _ {ni}^{\mathrm{LL}}(x) Y _ {i}$ with weights $w _ {ni}^{\mathrm{LL}}(x) = \frac{K((X _ {i} - x)/h)(S _ {n,2}(x) - (X _ {i} - x)S _ {n,1}(x))}{S _ {n,0}(x)S _ {n,2}(x) - S _ {n,1}(x)^{2}}$, which satisfy the exact finite-sample "conditional second-order kernel" identities $\sum _ {i=1}^{n} w _ {ni}^{\mathrm{LL}}(x) = 1$ and $\sum _ {i=1}^{n} w _ {ni}^{\mathrm{LL}}(x)(X _ {i} - x) = 0$ at every $x$ (Ruppert and Wand (1994, eq. (2.2))), though $w _ {ni}^{\mathrm{LL}}(x)$ can be negative under asymmetric local designs. If $K$ is continuous at ${0}$ with $K(0) \gt 0$ and $\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{2} \gt 0$, then as $h \to \infty$, $K(0)^{-1}𝑲 \to 𝑰 _ {n}$ and $\widehat{\beta} _ {\mathrm{LL}}(x) \to (\widehat{\alpha} _ {\mathrm{OLS}} + \widehat{\beta} _ {\mathrm{OLS}} x,\thinspace \widehat{\beta} _ {\mathrm{OLS}})^{\prime}$.

**Note.** As $h \rightarrow \infty$, $\widehat{m} _ {\mathrm{LL}}(x)$ approaches the full-sample linear OLS fit $\widehat{\alpha} + \widehat{\beta} x$; at any finite $h$, the second component of $\widehat{\beta} _ {\mathrm{LL}}(x)$ simultaneously estimates the slope $m'(x)$. Section 19.4 Local Linear Estimator. Source passage: Ch_19/Ch_19.md, lines 95-146; manuscript p. 674-676.

**Note (references).** (1) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)
