[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.5 local polynomial estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator)

**Statement.**
The NW and LL estimators are both special cases of the **local polynomial estimator**. The idea is to approximate the regression function $m(x)$ by a polynomial of fixed degree $p$, and then estimate locally using kernel weights.

The approximating model is a $p^{t h}$ order Taylor series approximation

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    & \simeq m(x)+m^{\prime}(x)(X-x)+\cdots+m^{(p)}(x) \frac{(X-x)^{p}}{p!}+e \cr
    & =Z(X, x)^{\prime} \beta(x)+e _ {i}
    \end{aligned}
$$

where

$$
    Z(X, x)=\left(\begin{array}{c}
    1 \cr
    X-x \cr
    \vdots \cr
    \frac{(X-x)^{p}}{p!}
    \end{array}\right) \quad \beta(x)=\left(\begin{array}{c}
    m(x) \cr
    m^{\prime}(x) \cr
    \vdots \cr
    m^{(p)}(x)
    \end{array}\right) .
$$

The estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{LP}}(x) & =\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{Y _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i}\right) \cr
    & =\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} 𝒁^{\prime} 𝑲 𝒀
    \end{aligned}
$$

where $Z _ {i}(x)=Z\left(X _ {i}, x\right)$ Notice that this expression includes the Nadaraya-Watson and local linear estimators as special cases with $p=0$ and $p=1$, respectively.

**Note (printed slip).** The third line of the Taylor approximation display prints $+ e _ i$ with an observation subscript in an unindexed population equation; read $+ e$.

**Note (printed slip).** The second sum in the explicit formula for $\widehat{\beta} _ {\mathrm{LP}}(x)$ prints $K((Y _ i - x)/h)$ in the kernel weight; read $K((X _ i - x)/h)$.

**Note (addendum).** Mathematical completion: Fix integer degree $p \ge 0$ and bandwidth $h \gt 0$, and repair $K((Y _ {i} - x)/h)$ to $K((X _ {i} - x)/h)$ in the numerator sum. Because $Z _ {i}(x) = 𝑭 _ {p}^{-1}(1, X _ {i} - x, \dots, (X _ {i} - x)^{p})^{\prime}$ with $𝑭 _ {p} := \mathop{\mathrm{diag}}\nolimits(0!, 1!, \dots, p!)$ and $K \ge 0$, for every nonzero $c \in ℝ^{p+1}$, $c^{\prime}(𝒁^{\prime}𝑲𝒁)c = \sum _ {i=1}^{n} K((X _ {i} - x)/h)(P _ {c}(X _ {i} - x))^{2} \ge 0$, where $P _ {c}(t) = \sum _ {r=0}^{p} c _ {r+1} t^{r}/r!$ is a nonzero polynomial of degree at most $p$ and hence has at most $p$ real roots. Consequently, the $(p + 1) \times (p + 1)$ matrix $𝒁^{\prime}𝑲𝒁$ is symmetric positive definite (so $\widehat{\beta} _ {\mathrm{LP}}(x)$ is uniquely defined) if and only if the active window $\lbrace i \in \lbrace1, \dots, n\rbrace : K((X _ {i} - x)/h) \gt 0\rbrace$ contains at least $p + 1$ distinct values of $X _ {i}$. When invertible, the factorial scaling in $Z(X, x)$ ensures that the $(r + 1)$-th coordinate of $\widehat{\beta} _ {\mathrm{LP}}(x)$ directly estimates $m^{(r)}(x)$ ($0 \le r \le p$) without an extra $r!$ multiplier, and for any polynomial $m(v) = \sum _ {r=0}^{p} \beta _ {r}(v - x)^{r}/r!$ of degree at most $p$, $𝒎 = 𝒁\beta$ yields exact finite-sample reproduction $𝔼[\widehat{\beta} _ {\mathrm{LP}}(x) \mid 𝑿] = (𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁\beta = \beta$.

**Note.** Section 19.5 Local Polynomial Estimator. Source passage: Ch_19/Ch_19.md, lines 158-195; manuscript p. 676.
