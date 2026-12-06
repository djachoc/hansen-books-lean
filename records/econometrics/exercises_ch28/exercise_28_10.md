[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.10

**Depends on:** Definition 28.4, Definition (28.28 Mallows model averaging estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.10** You estimate $M$ linear regressions $Y=X _ {m}^{\prime} \beta _ {m}+e _ {m}$ by least squares. Let $\widehat{Y} _ {m i}=X _ {m i}^{\prime} \widehat{\beta} _ {m}$ be the fitted values.

(a) Show that the Mallows averaging criterion is the same as

$$
    \sum _ {i=1}^{n}\left(Y _ {i}-w _ {1} \widehat{Y} _ {1 i}-w _ {2} \widehat{Y} _ {2 i}-\cdots-w _ {M} \widehat{Y} _ {M i}\right)^{2}+2 \sigma^{2} \sum _ {m=1}^{M} w _ {m} k _ {m} .
$$

(b) Assume the models are nested with $M$ the largest model. If the previous criterion were minimized over $w$ in the probability simplex but the penalty was omitted, what would be the solution? (What would be the minimizing weight vector?)

**Referenced equations:**

$$
    \widehat{w} _ {\mathrm{mma}}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} C(w) . \qquad (28.30)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each candidate design matrix $𝑿 _ {m} \in ℝ^{n \times k _ {m}}$ ($m = 1, \dots, M$, where $k _ {m}$ corresponds to $K _ {m}$ in Section 28.28) has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = k _ {m} \le n$, read $\sigma^{2}$ in part (a) as matching $\widetilde{\sigma}^{2}$ in `Definition (28.28 Mallows model averaging estimator)` (known $\sigma^{2}$ or preliminary $\widetilde{\sigma}^{2}$), and in part (b) note that $w = e _ {M} = (0, \dots, 0, 1)^{\prime} \in 𝒮$ is always a global minimizer of the unpenalized criterion on $𝒮$ when $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subseteq \dots \subseteq \mathop{\mathrm{col}}\nolimits(𝑿 _ {M})$, and is the *unique* minimizer on $𝒮$ if and only if $\widehat{𝒀} _ {M} \notin \mathop{\mathrm{conv}}\nolimits\lbrace\widehat{𝒀} _ {1}, \dots, \widehat{𝒀} _ {M-1}\rbrace$ (for nested models with $\mathop{\mathrm{col}}\nolimits(𝑿 _ {M-1}) \subsetneq \mathop{\mathrm{col}}\nolimits(𝑿 _ {M})$, iff $\widehat{𝒀} _ {M} \ne \widehat{𝒀} _ {M-1}$).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1970-1976; manuscript p. 921.
