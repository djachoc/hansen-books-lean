[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.15 regression tree and terminology)

**Depends on:** none

**Statement.**
Regression trees were introduced by Breiman, Friedman, Olshen, and Stone (1984), and are also known by the acronym CART for **Classification and Regression Trees**. A regression tree is a nonparametric regression using a large number of step functions. The idea is that with a sufficiently large number of split points, a step function can approximate any function. Regression trees may be especially useful when there are a combination of continuous and discrete regressors so that traditional kernel and series methods are challenging to implement.

Regression trees can be thought of as a $0^{t h}$-order spline with free knots. They are also similar to threshold regression with intercepts only (no slope coefficients) and a very large number of thresholds.

The goal is to estimate $m(x)=𝔼[Y \mid X=x]$ for scalar $Y$ and vector $X$. The elements of $X$ can be continuous, binary, or ordinal. If a regressor is categorical is should be first transformed to a set of binary variables.

The literature on regression trees has developed some colorful language to describe the tools based on the metaphor of a living tree.

1. A subsample is a **branch**.
2. Terminal branches are **nodes** or **leaves**.
3. Increasing the number of branches is **growing** a tree.
4. Decreasing the number of branches is **pruning** a tree.

**Note (addendum).** Mathematical completion: Formally, a CART regression tree (Breiman, Friedman, Olshen, and Stone (1984)) pairs a finite measurable partition $𝒫 = \lbrace R _ {1}, \dots, R _ {N}\rbrace$ of the regressor domain $𝒳 \subset ℝ^{p}$ into disjoint axis-aligned hyperrectangles $R _ {\ell} = \prod _ {d=1}^{p} I _ {\ell,d}$ ($𝒳 = \bigsqcup _ {\ell=1}^{N} R _ {\ell}$) with a step function $m _ {𝒫, \mu}(x) = \sum _ {\ell=1}^{N} \mu _ {\ell}\mathbb{1}\lbrace x \in R _ {\ell}\rbrace$. Because the leaf indicators $\lbrace\mathbb{1}\lbrace\cdot \in R _ {\ell}\rbrace\rbrace _ {\ell=1}^{N}$ have disjoint supports and are mutually orthogonal in $L^{2}(ℙ _ {n})$, for any fixed partition $𝒫$ with nonempty leaf counts $n _ {\ell} := \sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \in R _ {\ell}\rbrace \ge 1$, the least-squares criterion $\sum _ {i=1}^{n}(Y _ {i} - m _ {𝒫, \mu}(X _ {i}))^{2} = \sum _ {\ell=1}^{N}\sum _ {i : X _ {i} \in R _ {\ell}}(Y _ {i} - \mu _ {\ell})^{2}$ is uniquely minimized by the within-leaf sample mean $\widehat{\mu} _ {\ell} = n _ {\ell}^{-1}\sum _ {i : X _ {i} \in R _ {\ell}} Y _ {i}$.

**Note.** Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 549-560; manuscript p. 938-939.

**Note (references).** (1) Breiman, Leo, Jerry Friedman, Richard A. Olshen, and Charles J. Stone (1984): *Classification and Regression Trees*, Taylor & Francis. · [Digital reprint DOI 10.1201/9781315139470](https://doi.org/10.1201/9781315139470) · [1984 Wadsworth hardcover ISBN 0-534-98053-8](https://openlibrary.org/isbn/0534980538)
