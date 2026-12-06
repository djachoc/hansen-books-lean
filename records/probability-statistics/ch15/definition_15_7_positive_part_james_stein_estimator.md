[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Definition (15.7 positive-part James-Stein estimator)

**Depends on:** Definition (15.4 James-Stein estimator)

**Statement.**
The simple James-Stein estimator has the odd property that it can “over-shrink”. When $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2$ then $\widetilde{\theta}$ has the opposite sign from $\widehat{\theta}$. This does not make sense and suggests that further improvements can be made. The standard solution is to use “positive-part” trimming by bounding the shrinkage weight (15.4) below one. This estimator can be written as

$$
    \begin{aligned}
    \widetilde{\theta}^{+} & = \begin{cases}\tilde{\theta}, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta} \geq K-2 \cr
    0, & \widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}\lt K-2\end{cases} \cr
    & =\left(1-\frac{K-2}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {+} \widehat{\theta}
    \end{aligned}
$$

where $(a) _ {+}=\max [a, 0]$ is the “positive-part” function. Alternatively, it can be written as

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{K-2}{\hat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) _ {1} \widehat{\theta}
$$

where $(a) _ {1}=\min [a, 1]$.

**Referenced equations:**

$$
    \widehat{w}=\frac{K}{K+\widehat{\lambda}}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (15.4)
$$

**Note (printed slip).** The text describes positive-part trimming as bounding “the shrinkage weight (15.4)” below one. The weight in (15.4) has numerator $K$; the weight bounded in the two displays that follow is $(K-2) /(\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta})$, the one in the James-Stein estimator (15.6).

**Note (addendum).** Mathematical completion: Introduced by Baranchik (1964) (cf. Lehmann and Casella (1998, Section 5.5); Tsybakov (2009, Section 3.4.2); companion `hansen_2022_econometrics :: Definition (28.22 positive-part James-Stein estimator)`). Assuming $𝑽 \gt 0$ and $K \gt 2$, for any $\widehat{\theta} \ne 0$ set $a = (K - 2)/(\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}) \gt 0$; the scalar identity $1 - \min[a, 1] = \max[1 - a, 0] = (1 - a) _ {+}$ verifies that all three displayed expressions agree on $\lbrace\widehat{\theta} \ne 0\rbrace$. Setting $\widetilde{\theta}^{+} = 0$ on $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K - 2\rbrace$ removes the origin singularity of $\widetilde{\theta}$: in whitened coordinates $z = 𝑽^{-1/2}x$ ($c = K - 2 \gt 0$), $z \mapsto (1 - c/\Vert z\Vert^{2}) _ {+}z$ vanishes on $\lbrace\Vert z\Vert^{2} \le c\rbrace$, is continuous across $\lbrace\Vert z\Vert^{2} = c\rbrace$, and on $\lbrace\Vert z\Vert^{2} \gt c\rbrace$ has symmetric Jacobian $(1 - c/\Vert z\Vert^{2})𝑰 _ {K} + \frac{2c}{\Vert z\Vert^{4}}zz^{\prime}$ with eigenvalues $1 - c/\Vert z\Vert^{2} \in (0, 1)$ and $1 + c/\Vert z\Vert^{2} \in (1, 2)$, making $\widetilde{\theta}^{+}$ globally ${2}$-Lipschitz in the $𝑽^{-1/2}$-norm on $ℝ^{K}$. Nevertheless, because $\widetilde{\theta}^{+}$ has a derivative kink along $\lbrace\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} = K - 2\rbrace$, it remains inadmissible and is strictly dominated by smooth generalized Bayes estimators (Brown (1971); Strawderman (1971); Lehmann and Casella (1998, p. 357)).

**Note.** Section 15.7 Positive Part Estimator. Source passage: Ch_15/Ch_15.md, lines 209-225; manuscript p. 310.

**Note (references).** (1) Baranchik, Alvin J. (1964): “Multiple regression and estimation of the mean of a multivariate normal distribution,” Technical Report 51, Department of Statistics, Stanford University. · No DOI, ISBN or JSTOR identifier found. (2) Brown, L. D. (1971). "Admissible estimators, recurrent diffusions, and insoluble boundary value problems." The Annals of Mathematical Statistics, 42(3), 855-903. https://doi.org/10.1214/aoms/1177693318. (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (5) Strawderman, William E. (1971): “Proper Bayes minimax estimators of the multivariate normal mean,” *The Annals of Mathematical Statistics*, 42, 385-388. · [DOI 10.1214/aoms/1177693528](https://doi.org/10.1214/aoms/1177693528) (6) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
