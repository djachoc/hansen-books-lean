[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.22 positive-part James-Stein estimator)

**Depends on:** Definition (28.20 James-Stein estimator)

**Statement.**
The simple James-Stein estimator has the odd property that it can "over-shrink". When $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2$ then $\widetilde{\theta}$ has the opposite sign from $\widehat{\theta}$. This does not make sense and suggests that further improvements can be made. The standard solution is to use "positive-part" trimming by bounding the shrinkage weight (28.24) between zero and one. This estimator can be written as

$$
    \begin{aligned}
    \widetilde{\theta}^{+} & = \begin{cases}\tilde{\theta}, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta} \geq K-2 \cr
    0, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2\end{cases} \cr
    & =\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {+} \widehat{\theta}
    \end{aligned}
$$

where $(a) _ {+}=\max [a, 0]$ is the "positive-part" function. Alternatively, it can be written as

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{K-2}{\hat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {1} \widehat{\theta}
$$

where $(a) _ {1}=\min [a, 1]$

**Referenced equations:**

$$
    \widehat{w}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (28.24)
$$

**Note (addendum).** Mathematical completion: Note that the opening prose refers to bounding "the shrinkage weight (28.24)" (which has numerator $K$), whereas the displayed formulas trim the James–Stein weight $a := (K - 2)/(\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta})$ (numerator $K - 2$). Assuming $𝑽 \gt 0$, for every $\widehat{\theta} \ne 0$ the identity $1 - \min[a, 1] = \max[1 - a, 0] = (1 - a) _ {+}$ confirms that all three representations coincide (`hansen_2022_probabilitystatistics :: Definition (15.7 positive-part James-Stein estimator)`), while setting $\widetilde{\theta}^{+} = 0$ on $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K - 2\rbrace$ removes the origin pole of $\widetilde{\theta}$, making $\widetilde{\theta}^{+}$ continuous and globally Lipschitz on $ℝ^{K}$. Nevertheless, because $\widetilde{\theta}^{+}$ is non-analytic along the kink ellipsoid $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = K - 2\rbrace$, $\widetilde{\theta}^{+}$ itself remains inadmissible and is strictly dominated by smooth generalized Bayes estimators (Brown (1971); Strawderman (1971); Lehmann and Casella (1998, p. 357)).

**Note.** Defines the positive-part James-Stein estimator $\widetilde{\theta}^+$ by trimming the shrinkage factor at zero via $(a) _ +=\max[a,0]$ (equivalently capping the shrinkage weight at one via $(a) _ 1=\min[a,1]$). Section 28.22 Positive Part Estimator. Source passage: Ch_28/Ch_28.md, lines 1051-1067; manuscript p. 898.

**Note (references).** (1) Brown, L. D. (1971). "Admissible estimators, recurrent diffusions, and insoluble boundary value problems." The Annals of Mathematical Statistics, 42(3), 855-903. · [DOI 10.1214/aoms/1177693318](https://doi.org/10.1214/aoms/1177693318) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (4) Strawderman, William E. (1971): “Proper Bayes minimax estimators of the multivariate normal mean,” *The Annals of Mathematical Statistics*, 42, 385-388. · [DOI 10.1214/aoms/1177693528](https://doi.org/10.1214/aoms/1177693528)
