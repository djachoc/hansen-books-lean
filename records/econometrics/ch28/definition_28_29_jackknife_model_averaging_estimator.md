[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.29 Jackknife Model Averaging estimator)

**Depends on:** Definition (28.8 leave-one-out cross-validation criterion), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
A disadvantage of Mallows selection is that the criterion is valid only when the errors are conditionally homoskedastic. In constrast, selection by cross-validation does not require homoskedasticity. Therefore it seems sensible to use cross-validation rather than Mallows to select the weight vectors. It turns out that this is a simple extension with excellent finite sample performance. In the Machine Learning literature this method is called **stacking**.

A fitted averaging regression (with fixed weights) can be written as

$$
    Y _ {i}=\sum _ {m=1}^{M} w _ {m} X _ {m i}^{\prime} \widehat{\beta} _ {m}+\widehat{e} _ {i}(w)
$$

where $\widehat{\beta} _ {m}$ are the least squares coefficient estimates from Model $m$. The corresponding leave-one-out equation is

$$
    Y _ {i}=\sum _ {m=1}^{M} w _ {m} X _ {m i}^{\prime} \widehat{\beta} _ {m,(-i)}+\widetilde{e} _ {i}(w)
$$

where $\widehat{\beta} _ {m,(-i)}$ are the least squares coefficient estimates from Model $m$ when observation $i$ is deleted. The leave-one-out prediction errors satisfy the simple relationship

$$
    \widetilde{e} _ {i}(w)=\sum _ {m=1}^{M} w _ {m} \widetilde{e} _ {m i}
$$

where $\widetilde{e} _ {m i}$ are the leave-one-out prediction errors for model $m$. In matrix notation $\widetilde{𝒆}(w)=\widetilde{𝑬} w$ where $\widetilde{𝑬}$ is the $n \times M$ matrix of leave-one-out prediction errors.

This means that the jackknife estimate of variance (or equivalently the cross-validation criterion) equals

$$
    \mathrm{CV}(w)=w^{\prime} \widetilde{𝑬}^{\prime} \widetilde{𝑬} w
$$

which is a quadratic function of the weight vector. The cross-validation choice for weight vector is the minimizer

$$
    \widehat{w} _ {\text {jma }}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(w) . \qquad (28.31)
$$

Given the weights the coefficient estimates (and any other parameter of interest) are found by taking weighted averages of the model estimates using the weight vector $\widehat{w} _ {\text {jma }}$. B. E. Hansen and Racine (2012) call this the **Jackknife Model Averaging (JMA)** estimator.

**Referenced equations:**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = K _ {m} \le n$ and leverage $h _ {m,ii} = X _ {mi}^{\prime}(𝑿 _ {m}^{\prime}𝑿 _ {m})^{-1}X _ {mi} \lt 1$ for all $i = 1, \dots, n$ and $m = 1, \dots, M$ so $\widetilde{𝒆} _ {m} = 𝑫 _ {m}\widehat{𝒆} _ {m}$ ($𝑫 _ {m} = \mathop{\mathrm{diag}}\nolimits((1 - h _ {m,11})^{-1}, \dots, (1 - h _ {m,nn})^{-1}){}$) is uniquely defined from a single full-sample OLS fit per model (`Theorem 3.7`). Crucially, the linear identity $\widetilde{e} _ {i}(w) = Y _ {i} - \sum _ {m=1}^{M}w _ {m}X _ {mi}^{\prime}\widehat{\beta} _ {m,(-i)} = \sum _ {m=1}^{M}w _ {m}\widetilde{e} _ {mi}$ ($\widetilde{𝒆}(w) = \widetilde{𝑬}w$) *requires* $\sum _ {m=1}^{M}w _ {m} = 1$ (otherwise an extra $(1 - \sum _ {m=1}^{M}w _ {m})Y _ {i}$ term appears). Because $\widetilde{𝑬}^{\prime}\widetilde{𝑬} \ge 0$ is symmetric positive semidefinite, $\mathrm{CV}(w) = w^{\prime}\widetilde{𝑬}^{\prime}\widetilde{𝑬}w = \Vert\widetilde{𝑬}w\Vert^{2}$ is convex and continuous on compact $𝒮$, guaranteeing existence of a global minimizer $\widehat{w} _ {\mathrm{jma}} \in 𝒮$ (and $n^{-1}\mathrm{CV}(w)$ has identical minimizers). To see why JMA remains valid under arbitrary *conditional heteroskedasticity* $𝔼[𝒆 \mid 𝑿] = 0$, $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ with independent errors (Hansen and Racine (2012, Theorem 1) and Hansen and Racine (2012, Theorem 2)), write the leave-one-out predictor vector as $\widetilde{𝒎}(w) = 𝒀 - \widetilde{𝒆}(w) = \widetilde{𝑷}(w)𝒀$ where $\widetilde{𝑷}(w) = \sum _ {m=1}^{M}w _ {m}(𝑰 _ {n} - 𝑫 _ {m}(𝑰 _ {n} - 𝑷 _ {m}))$ has *identically zero diagonal* $[\widetilde{𝑷}(w)] _ {ii} = \sum _ {m=1}^{M}w _ {m}(1 - (1 - h _ {m,ii})^{-1}(1 - h _ {m,ii})) = 0$ for all $i$. Hence $\widetilde{m} _ {i}(w)$ is conditionally independent of $e _ {i}$ given $𝑿$, so $𝔼[\mathrm{CV}(w) - 𝒆^{\prime}𝒆 \mid 𝑿] = 𝔼[\Vert\widetilde{𝒎}(w) - 𝒎\Vert^{2} \mid 𝑿] - 2𝔼[𝒆^{\prime}(\widetilde{𝒎}(w) - 𝒎) \mid 𝑿] = 𝔼[\Vert\widetilde{𝒎}(w) - 𝒎\Vert^{2} \mid 𝑿]$ exactly without estimating $\sigma _ {i}^{2}$; under $\max _ {1 \le m \le M}\max _ {1 \le i \le n}h _ {m,ii} \to 0$, $𝔼[\vert e _ {i}\vert^{4r} \mid X _ {i}] \le B \lt \infty$, and $\xi _ {n} = \inf _ {w \in 𝒮}R _ {n}(w) \to \infty$ (with finite $M$ or $M^{2}/\xi _ {n}^{2r} \to 0$), $\Vert\widetilde{𝒎}(w) - \widehat{𝒎}(w)\Vert^{2}/R _ {n}(w) \to 0$ uniformly on $𝒮$ and $L _ {n}(\widehat{w} _ {\mathrm{jma}})/\inf _ {w \in 𝒮}L _ {n}(w) \xrightarrow{p} 1$.

**Note.** Defines cross-validation model averaging (stacking / Jackknife Model Averaging, JMA) with criterion $\mathrm{CV}(w)=w'\widetilde{𝑬}'\widetilde{𝑬}w$, simplex minimizer $\widehat{w} _ {\text{jma}}$ (28.31), and weighted parameter estimator. Section 28.29 Jackknife (CV) Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1475-1509; manuscript p. 911-912.

**Note (references).** (1) Hansen, Bruce E. and Jeffrey Racine (2012): “Jackknife model averaging,” *Journal of Econometrics*, 167, 38-46. · [DOI 10.1016/j.jeconom.2011.06.019](https://doi.org/10.1016/j.jeconom.2011.06.019)
