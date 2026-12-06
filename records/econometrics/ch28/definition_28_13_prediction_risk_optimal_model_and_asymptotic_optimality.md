[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.13 prediction risk optimal model and asymptotic optimality)

**Depends on:** Definition (28.6 Mallows criterion), Definition (28.6 prediction accuracy and adjusted Mallows criterion)

**Statement.**
Our analysis will be in the homoskedastic regression model conditioning on the regressor matrix $𝑿$. We write the regression model as

$$
    \begin{aligned}
    Y & =m+e \cr
    m & =\sum _ {j=1}^{\infty} X _ {j} \beta _ {j} \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

where $X=\left(X _ {1}, X _ {2}, \ldots\right)$. We can also write the regression equation in matrix notation as $𝒀=𝒎+𝒆$.

The $K^{t h}$ regression model uses the first $K$ regressors $X _ {K}=\left(X _ {1}, X _ {2}, \ldots, X _ {K}\right)$. The least squares estimates in matrix notation are

$$
    𝒀=𝑿 _ {K} \widehat{\beta} _ {K}+\widehat{𝒆} _ {K} .
$$

As in Section 28.6 define the fitted values $\widehat{𝒎}=𝑿 _ {K} \widehat{\beta} _ {K}$ and regression fit (sum of expected squared prediction errors) as

$$
    R _ {n}(K)=𝔼\left[(\widehat{𝒎}-𝒎)^{\prime}(\widehat{𝒎}-𝒎) \mid 𝑿\right] \qquad (28.17)
$$

though now we index $R$ by sample size $n$ and model $K$.

In any sample there is an optimal model $K$ which minimizes $R _ {n}(K)$ :

$$
    K _ {n}^{\mathrm{opt}}=\underset{K}{\mathop{\mathrm{argmin}}\nolimits} R _ {n}(K) .
$$

Model $K _ {n}^{\text {opt }}$ obtains the minimized value of $R _ {n}(K)$

$$
    R _ {n}^{\mathrm{opt}}=R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)=\min _ {K} R _ {n}(K) .
$$

Now consider model selection using the Mallow's criterion for regression models

$$
    C _ {p}(K)=\widehat{𝒆} _ {K}^{\prime} \widehat{𝒆} _ {K}+2 \sigma^{2} K
$$

where we explicitly index by $K$, and for simplicity we assume the error variance $\sigma^{2}$ is known. (The results are unchanged if it is replaced by a consistent estimator.) Let the selected model be

$$
    \widehat{K} _ {n}=\underset{K}{\mathop{\mathrm{argmin}}\nolimits} C _ {p}(K) .
$$

Prediction accuracy using the Mallows-selected model is $R _ {n}\left(\widehat{K} _ {n}\right)$. We say that a selection procedure is **asymptotically optimal** if the prediction accuracy is asymptotically equivalent with the infeasible optimum. This can be written as

$$
    \frac{R _ {n}\left(\widehat{K} _ {n}\right)}{R _ {n}^{\text {opt }}} \xrightarrow[p]{ } 1 . \qquad (28.18)
$$

**Note (addendum).** Mathematical completion: Well-posedness at sample size $n$ requires: (1) $m(X) = \sum _ {j=1}^{\infty}X _ {j}\beta _ {j}$ converges in $L^{2}(P _ {X})$ ($𝔼[m(X)^{2}] \lt \infty$, so $𝒎^{\prime}𝒎 \lt \infty$ $ℙ$-a.s.); (2) $K$ ranges over a nonempty finite candidate set $𝒦 _ {n} = \lbrace1, \dots, \overline{K} _ {n}\rbrace$ with $1 \le \overline{K} _ {n} \le n$ and $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {\overline{K} _ {n}}) = \overline{K} _ {n}] = 1$ (OLS projection $𝑷 _ {K} = 𝑿 _ {K}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑿 _ {K}^{\prime}$ of rank $K$ cannot be formed for $K \gt n$), ensuring both $K _ {n}^{\mathrm{opt}} \in \mathop{\mathrm{argmin}}\nolimits _ {K \in 𝒦 _ {n}}R _ {n}(K)$ and $\widehat{K} _ {n} \in \mathop{\mathrm{argmin}}\nolimits _ {K \in 𝒦 _ {n}}C _ {p}(K)$ exist and $R _ {n}^{\mathrm{opt}} \ge \sigma^{2} \gt 0$ when $\sigma^{2} \gt 0$; and (3) $R _ {n}(\widehat{K} _ {n})$ denotes the random variable obtained by evaluating the $\sigma(𝑿)$-measurable function $K \mapsto R _ {n}(K) = 𝔼[\Vert\widehat{𝒎} _ {K} - 𝒎\Vert^{2} \mid 𝑿]$ at $K = \widehat{K} _ {n}$ (not $𝔼[\Vert\widehat{𝒎} _ {\widehat{K} _ {n}} - 𝒎\Vert^{2} \mid 𝑿]$), while Li (1987, Theorem 2.1) also proves loss optimality $\Vert\widehat{𝒎} _ {\widehat{K} _ {n}} - 𝒎\Vert^{2} / \min _ {K \in 𝒦 _ {n}}\Vert\widehat{𝒎} _ {K} - 𝒎\Vert^{2} \xrightarrow{p} 1$.

**Note.** Sets up the infinite-order homoskedastic regression model, conditional prediction risk $R _ n(K)$ (28.17), infeasible optimal model $K _ n^{\mathrm{opt}}$ and optimal risk $R _ n^{\mathrm{opt}}$, Mallows-selected model $\widehat{K} _ n$, and asymptotic optimality $R _ n(\widehat{K} _ n)/R _ n^{\mathrm{opt}}\xrightarrow{p}1$ (28.18). Section 28.13 Asymptotic Selection Optimality. Source passage: Ch_28/Ch_28.md, lines 612-667; manuscript p. 885-886.

**Note (references).** (1) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)
