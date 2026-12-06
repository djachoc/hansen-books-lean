[Econometrics: records](../README.md) / [`ch28`](README.md)

### Procedure (28.9 K-fold cross-validation)

**Depends on:** Definition (28.8 leave-one-out cross-validation criterion)

**Statement.**
There are two deficiencies with the CV criterion which can be alleviated by the closely related **K-fold cross-validation** criterion. The first deficiency is that CV calculation can be computationally costly when sample sizes are very large or the estimation method is other than least squares. For estimators other than least squares it may be necessary to calculate $n$ separate estimations. This can be computationally prohibitive in some contexts. A second deficiency is that the CV criterion, viewed as an estimator of $\mathop{\mathrm{MSFE}}\nolimits _ {n}$, has a high variance. The source is that the leave-one-out estimators $\widehat{\beta} _ {(-i)}$ have minimal variation across $i$ and are therefore highly correlated.

An alternative is is to split the sample into $K$ groups (or "folds") and treat each group as a hold-out sample. This effectively reduces the number of estimations from $n$ to $K$. (This $K$ is not the number of estimated coefficients. I apologize for the possible confusion in notation but this is the standard label.) A common choice is $K=10$, leading to what is known as **10-fold cross-validation**.

The method works by the following steps. This description is for estimation of a regression model $Y=g(X, \theta)+e$ with estimator $\widehat{\theta}$.

1. Randomly sort the observations.
2. Split the observations into **folds** $k=1, \ldots, K$ of (roughly) equal size $n _ {k} \simeq n / K$. Let $I _ {k}$ denote the observations in fold $k$.
3. For $k=1, . ., K$
    (a) Exclude fold $I _ {k}$ from the dataset. This produces a sample with $n-n _ {k}$ observations.
    (b) Calculate the estimator $\widehat{\theta} _ {(-k)}$ on this sample.
    (c) Calculate the prediction errors $\widetilde{e} _ {i}=Y _ {i}-g\left(X _ {i}, \widehat{\theta} _ {(-k)}\right)$ for $i \in I _ {k}$.
    (d) Calculate $\mathrm{CV} _ {k}=n _ {k}^{-1} \sum _ {i \in I _ {k}} \tilde{e} _ {i}^{2}$
4. Calculate $\mathrm{CV}=K^{-1} \sum _ {k=1}^{K} \mathrm{CV} _ {k}$.

If $K=n$ the method is identical to leave-one-out cross validation.

**Note (addendum).** Mathematical completion: Well-posedness requires $2 \le K \le n$ and partitioning $\lbrace1, \dots, n\rbrace$ into pairwise disjoint nonempty folds $I _ {1}, \dots, I _ {K}$ with $\bigsqcup _ {k=1}^{K}I _ {k} = \lbrace1, \dots, n\rbrace$: writing $n = q K + r$ ($q = \lfloor n/K \rfloor \ge 1$, $0 \le r \lt K$), $r$ folds have size $n _ {k} = q + 1$ and $K - r$ folds have size $n _ {k} = q$, assuming every training complement $\lbrace1, \dots, n\rbrace \setminus I _ {k}$ of size $n - n _ {k}$ identifies $\widehat{\theta} _ {(-k)}$. Note that Step 4 defines $\mathrm{CV} = K^{-1}\sum _ {k=1}^{K}\mathrm{CV} _ {k}$ as the unweighted fold average, which equals the observation-weighted average $n^{-1}\sum _ {i=1}^{n}\widetilde{e} _ {i}^{2} = n^{-1}\sum _ {k=1}^{K}n _ {k}\mathrm{CV} _ {k}$ whenever $K$ divides $n$ ($n _ {k} = n/K$ for all $k$, including $K = n$), and differs slightly by $O(n^{-1})$ weights when $r \ne 0$.

**Note.** Four-step K-fold cross-validation algorithm for a general regression estimator $\widehat{\theta}$, specializing to 10-fold CV when $K=10$ and to leave-one-out CV when $K=n$. Here $K$ denotes the number of folds rather than the parameter dimension. Section 28.9 K-Fold Cross-Validation. Source passage: Ch_28/Ch_28.md, lines 426-441; manuscript p. 880.
