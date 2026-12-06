[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.15 honest tree)

**Depends on:** Definition (29.15 regression tree and terminology), Procedure (29.15 regression tree growth algorithm)

**Statement.**
A method which breaks this dependence is the **honest tree** proposal of Wager and Ather (2018). Split the sample into two halves $A$ and $B$. Use the $A$ sample to place the splits and the $B$ sample to do within-leaf estimation. While reducing estimation efficiency (the sample is effectively halved) the estimated conditional mean will not be distorted by the correlation between the estimated splits and means.

**Note (addendum).** Mathematical completion: In Wager and Athey (2018, Section 2.2) (printed here as "Wager and Ather (2018)"), given an i.i.d. sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and an independent partition $\lbrace1, \dots, n\rbrace = A \sqcup B$, let $𝒫 _ {A} = \lbrace R _ {1}, \dots, R _ {N}\rbrace$ be the tree partition built using $(Y _ {i}, X _ {i}) _ {i \in A}$ (and possibly covariate locations $(X _ {i}) _ {i \in B}$, but *never* outcomes $(Y _ {i}) _ {i \in B}$, which allows enforcing $n _ {\ell,B} := \sum _ {i \in B}\mathbb{1}\lbrace X _ {i} \in R _ {\ell}\rbrace \ge 1$ on every leaf so $\widehat{\mu} _ {\ell,B} = n _ {\ell,B}^{-1}\sum _ {i \in B : X _ {i} \in R _ {\ell}} Y _ {i}$ avoids ${0}/0$). Because $(Y _ {i}) _ {i \in B}$ is conditionally independent of $𝒫 _ {A}$ given $(X _ {i}) _ {i \in B}$, every leaf with $n _ {\ell,B} \ge 1$ satisfies $𝔼[\widehat{\mu} _ {\ell,B} \mid 𝒫 _ {A}, (X _ {i}) _ {i \in B}] = n _ {\ell,B}^{-1}\sum _ {i \in B : X _ {i} \in R _ {\ell}} m(X _ {i})$ a.s. and $𝔼[\widehat{\mu} _ {\ell,B} \mid 𝒫 _ {A}, n _ {\ell,B} \ge 1] = 𝔼[Y \mid X \in R _ {\ell}]$, eliminating adaptive split-selection bias.

**Note.** Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 610-610; manuscript p. 940.

**Note (references).** (1) Wager, Stefan, and Susan Athey (2018): “Estimation and inference of heterogeneous treatment effects using random forests,” *Journal of the American Statistical Association*, 113, 1228-1242. · [DOI 10.1080/01621459.2017.1319839](https://doi.org/10.1080/01621459.2017.1319839)
