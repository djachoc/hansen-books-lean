[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.13 joint exclusion restriction)

**Depends on:** Definition (5.5 normal regression model)

**Statement.**
Partition the regressors as $X=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ and similarly partition the coefficient vector as $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$. The regression model can be written as

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (5.15)
$$

Let $k=\mathop{\mathrm{dim}}\nolimits(X), k _ {1}=\mathop{\mathrm{dim}}\nolimits\left(X _ {1}\right)$, and $q=\mathop{\mathrm{dim}}\nolimits\left(X _ {2}\right)$, so that $k=k _ {1}+q$. Partition the variables so that the hypothesis is that the second set of coefficients are zero, or

$$
    ℍ _ {0}: \beta _ {2}=0 . \qquad (5.16)
$$

If $ℍ _ {0}$ is true then the regressors $X _ {2}$ can be omitted from the regression. In this case we can write (5.15) as

$$
    Y=X _ {1}^{\prime} \beta _ {1}+e . \qquad (5.17)
$$

We call (5.17) the null model. The alternative hypothesis is that at least one element of $\beta _ {2}$ is non-zero and is written as $ℍ _ {1}: \beta _ {2} \neq 0$.

**Note (printed slip).** The partition of the regressors is printed as $X=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$, without the outer transpose. Read $X=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)^{\prime}$, a column vector partitioned like $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$.

**Note (addendum).** Mathematical completion: Well-posedness of the partitioned exclusion test in Section 5.13 requires $q = \mathop{\mathrm{dim}}\nolimits(X _ {2}) \ge 1$, $k _ {1} = \mathop{\mathrm{dim}}\nolimits(X _ {1}) \ge 1$ (if $k _ {1} = 0$, so $q = k$ tests $ℍ _ {0} : \beta = 𝟎$, the null model $Y = e$ has no regressors and sets $𝑷 _ {1} = 𝟎$, $\widetilde{𝒆} = 𝒀$, $\widetilde{\sigma}^{2} = n^{-1}𝒀'𝒀$ without inverting $𝑿 _ {1}'𝑿 _ {1}$), and $n \gt k = k _ {1} + q$. More generally, any full-row-rank linear hypothesis $ℍ _ {0} : 𝑹'\beta = 𝒓$ ($𝑹 \in ℝ^{k \times q}$ of rank $q \le k$) reduces algebraically to (5.16) after subtracting $𝑿\beta^{\ast}$ (for any $\beta^{\ast}$ solving $𝑹'\beta^{\ast} = 𝒓$) and applying a nonsingular $k \times k$ basis transformation to the columns of $𝑿$.

**Note.** Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 589-607; manuscript p. 151.
