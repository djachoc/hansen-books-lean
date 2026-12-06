[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.11

**Depends on:** Definition (28.29 Jackknife Model Averaging estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.11** You estimate $M$ linear regressions $Y=X _ {m}^{\prime} \beta _ {m}+e _ {m}$ by least squares. Let $\widetilde{Y} _ {m i}=X _ {m i}^{\prime} \widehat{\beta} _ {m(-i)}$ be the predicted values from the leave-one-out regressions. Show that the JMA criterion equals

$$
    \sum _ {i=1}^{n}\left(Y _ {i}-w _ {1} \widetilde{Y} _ {1 i}-w _ {2} \widetilde{Y} _ {2 i}-\cdots-w _ {M} \widetilde{Y} _ {M i}\right)^{2} .
$$

**Referenced equations:**

$$
    \widehat{w} _ {\text {jma }}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(w) . \qquad (28.31)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume every leave-one-out design matrix $𝑿 _ {m(-i)}$ has full column rank $k _ {m}$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = k _ {m} \le n$ and leverage $h _ {m,ii} \lt 1$) for all $i = 1, \dots, n$ and $m = 1, \dots, M$ so $\widetilde{Y} _ {mi}$ is uniquely defined, and assume the weight vector satisfies $w \in 𝒮$—specifically the unit-sum constraint $\sum _ {m=1}^{M}w _ {m} = 1$ (`Definition 28.4`, with $w _ {m} \ge 0$ per its printed-slip note)—which is required to equate $\sum _ {m=1}^{M}w _ {m}\widetilde{e} _ {mi}$ with $Y _ {i} - \sum _ {m=1}^{M}w _ {m}\widetilde{Y} _ {mi}$.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1978-1982; manuscript p. 921.
