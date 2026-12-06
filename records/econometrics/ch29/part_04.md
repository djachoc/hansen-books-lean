[Econometrics: records](../README.md) / [`ch29`](../ch29.md) / part 4 of 6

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

---

### Procedure (29.15 regression sample split algorithm)

**Depends on:** Definition (29.15 regression tree and terminology)

**Statement.**
The regression tree algorithm makes extensive use of the **regression sample split algorithm**. This is a simplified version of threshold regression (Section 23.7). The method uses NLLS to estimate the model

$$
    \begin{aligned}
    Y & =\mu _ {1} \mathbb{1}\left\lbrace X _ {d} \leq \gamma\right\rbrace+\mu _ {2} \mathbb{1}\left\lbrace X _ {d}\gt\gamma\right\rbrace+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

with the index $d$ and parameter $\gamma$ as free parameters ${ }^{2}$. The NLLS criterion is minimized over $(d, \gamma)$ by grid search. The estimates produce a sample split. The regression tree algorithm applies sequential sample splitting to make a large number of splits, each on a sub-sample of observations.

**Note (addendum).** Mathematical completion: Although $\gamma \in ℝ$ is continuous, for any fixed coordinate $d \in \lbrace1, \dots, p\rbrace$ with $m _ {d}$ distinct sorted sample values $x _ {d,(1)} \lt x _ {d,(2)} \lt \dots \lt x _ {d,(m _ {d})}$ on the current branch ($n _ {b}$ observations), the induced partition $(\lbrace i : X _ {di} \le \gamma\rbrace, \lbrace i : X _ {di} \gt \gamma\rbrace)$ is constant on each half-open interval $[x _ {d,(r)}, x _ {d,(r+1)})$ ($r = 1, \dots, m _ {d} - 1$). Thus "grid search" over $(d, \gamma)$ subject to child sizes $n _ {L}, n _ {R} \ge N _ {\min}$ is an *exact* finite minimization over at most $\sum _ {d=1}^{p}\max(m _ {d} - 1, 0) \le p(n _ {b} - 1)$ canonical midpoints $\gamma _ {d,r} = \frac{1}{2}(x _ {d,(r)} + x _ {d,(r+1)})$ (if $m _ {d} = 1$, coordinate $d$ is constant on the branch and admits no non-empty split), equivalently maximizing the between-child SSE reduction $\mathop{\mathrm{SSE}}\nolimits _ {\mathrm{parent}} - (\mathop{\mathrm{SSE}}\nolimits _ {L} + \mathop{\mathrm{SSE}}\nolimits _ {R}) = \frac{n _ {L}n _ {R}}{n _ {L} + n _ {R}}(\bar{Y} _ {L} - \bar{Y} _ {R})^{2} \ge 0$.

**Note.** Footnote 2 notes that when $X _ {d} \in \lbrace0,1\rbrace$ is binary, the split threshold $\gamma=0$ is fixed. Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 564-573; manuscript p. 939.

---

### Procedure (29.15 regression tree growth algorithm)

**Depends on:** Definition (29.15 regression tree and terminology), Procedure (29.15 regression sample split algorithm)

**Statement.**
The basic growth algorithm is as follows. The observations are $\left\lbrace Y _ {i}, X _ {1 i}, \ldots, X _ {k i}: i=1, \ldots, n\right\rbrace$.

1. Select a minimum node size $N _ {\text {min }}$ (say 5). This is the minimal number of observations on each leaf.
2. Sequentially apply regression sample splits.
    (a) Apply the regression sample split algorithm to split each branch into two sub-branches, each with size at least $N _ {\text {min }}$.
    (b) On each sub-branch $b$ :
        i. Take the sample mean $\widehat{\mu} _ {b}$ of $Y _ {i}$ for observations on the sub-branch.
        ii. This is the estimator of the regression function on this sub-branch.
        iii. The residuals on the sub-branch are $\widehat{e} _ {i}=Y _ {i}-\widehat{\mu} _ {b}$.
    (c) Select the branch whose split most reduces the sum of squared errors.
    (d) Split this branch into two branches. Make no other split.
    (e) Repeat (a)-(d) until each branch cannot be further split. The terminal (unsplit) branches are the leaves.

After the growth algorithm has been run, the estimated regression is a multi-dimensional step function with a large number of branches and leaves.

**Note (addendum).** Mathematical completion: With $N _ {\min} \ge 1$ (and regressor dimension $p$ printed here as $k$), if $n \lt 2N _ {\min}$ no valid split exists at Step 2(a) and the algorithm terminates immediately with a single root leaf ($N = 1$, $\widehat{\mu} _ {1} = \bar{Y}$). For $n \ge 2N _ {\min}$, every greedy split replaces one branch of size $n _ {b} \ge 2N _ {\min}$ by two disjoint sub-branches of sizes $n _ {L}, n _ {R} \ge N _ {\min}$ ($n _ {L} + n _ {R} = n _ {b}$), increasing the leaf count $N$ by ${1}$ and weakly decreasing total SSE; since $n = \sum _ {\ell=1}^{N} n _ {\ell} \ge N \cdot N _ {\min}$, the growth stage necessarily terminates in at most $\lfloor n/N _ {\min} \rfloor - 1$ splits with $1 \le N \le \lfloor n/N _ {\min} \rfloor$ leaves (noting that if discrete or tied covariates prevent splitting a branch with $n _ {b} \ge 2N _ {\min}$ into two children of size $\ge N _ {\min}$, a terminal leaf can contain $\ge 2N _ {\min}$ observations; also, in case of ties in maximal SSE reduction at Step 2(c), a deterministic tie-breaking rule is needed for uniqueness).

**Note.** Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 575-588; manuscript p. 939.

---

### Procedure (29.15 regression tree pruning algorithm)

**Depends on:** Definition (29.15 regression tree and terminology), Procedure (29.15 regression tree growth algorithm)

**Statement.**
The basic pruning algorithm is as follows.

1. Define the Mallows-type information criterion

$$
    C=\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+\alpha N
$$

where $N$ is the number of leaves and $\alpha$ is a penalty parameter.

2. Compute the criterion $C$ for the current tree.
3. Use backward stepwise regression to reduce the number of leaves:
    (a) Identify the leaf whose removal most decreases $C$.
    (b) Prune (remove) this leaf.
    (c) If there is no leaf whose removal decreases $C$ then stop pruning.
    (d) Otherwise, repeat (a)-(c).

The penalty parameter $\alpha$ is typically selected by K-fold cross-validation. The Mallows-type criterion is used because of its simplicity, but to my knowledge does not have a theoretical foundation for regression tree penalty selection.

**Note (addendum).** Mathematical completion: In a binary partition tree, one cannot delete a single leaf in isolation without leaving its sub-region uncovered in $𝒳$; rather, Step 3(a)–(b) collapses an internal node $t$ whose two children are leaves $(R _ {L}, R _ {R})$ (or, in full weakest-link cost-complexity pruning, collapses an entire branch subtree $T _ {t}$ rooted at internal node $t$ with $\vert T _ {t}\vert \ge 2$ leaves into a single leaf at $t$), increasing SSE by $\Delta\mathop{\mathrm{SSE}}\nolimits(t) = \frac{n _ {L}n _ {R}}{n _ {L} + n _ {R}}(\bar{Y} _ {L} - \bar{Y} _ {R})^{2} \ge 0$ while decreasing the complexity penalty $\alpha N$ by $\alpha$ (or $\alpha(\vert T _ {t}\vert - 1){}$), so $C$ strictly decreases iff $\Delta\mathop{\mathrm{SSE}}\nolimits(t)/(\vert T _ {t}\vert - 1) \lt \alpha$. Breiman, Friedman, Olshen, and Stone (1984, Theorem 3.7 and Theorem 10.7) prove that for every ${\alpha \ge 0}$ there is a unique smallest optimal pruned subtree $T(\alpha) \preceq T _ {\max}$, that the family $\lbrace T(\alpha)\rbrace _ {\alpha \ge 0}$ forms a finite nested sequence, and that sequential weakest-link internal-node collapse recovers the exact global minimizers of $C(T) = \mathop{\mathrm{SSE}}\nolimits(T) + \alpha\vert T\vert$ over all pruned subtrees of $T _ {\max}$.

**Note.** Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 590-605; manuscript p. 939-940.

**Note (references).** (1) Breiman, Leo, Jerry Friedman, Richard A. Olshen, and Charles J. Stone (1984): *Classification and Regression Trees*, Taylor & Francis. · [Digital reprint DOI 10.1201/9781315139470](https://doi.org/10.1201/9781315139470) · [1984 Wadsworth hardcover ISBN 0-534-98053-8](https://openlibrary.org/isbn/0534980538)

---

### Definition (29.15 honest tree)

**Depends on:** Definition (29.15 regression tree and terminology), Procedure (29.15 regression tree growth algorithm)

**Statement.**
A method which breaks this dependence is the **honest tree** proposal of Wager and Ather (2018). Split the sample into two halves $A$ and $B$. Use the $A$ sample to place the splits and the $B$ sample to do within-leaf estimation. While reducing estimation efficiency (the sample is effectively halved) the estimated conditional mean will not be distorted by the correlation between the estimated splits and means.

**Note (addendum).** Mathematical completion: In Wager and Athey (2018, Section 2.2) (printed here as "Wager and Ather (2018)"), given an i.i.d. sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and an independent partition $\lbrace1, \dots, n\rbrace = A \sqcup B$, let $𝒫 _ {A} = \lbrace R _ {1}, \dots, R _ {N}\rbrace$ be the tree partition built using $(Y _ {i}, X _ {i}) _ {i \in A}$ (and possibly covariate locations $(X _ {i}) _ {i \in B}$, but *never* outcomes $(Y _ {i}) _ {i \in B}$, which allows enforcing $n _ {\ell,B} := \sum _ {i \in B}\mathbb{1}\lbrace X _ {i} \in R _ {\ell}\rbrace \ge 1$ on every leaf so $\widehat{\mu} _ {\ell,B} = n _ {\ell,B}^{-1}\sum _ {i \in B : X _ {i} \in R _ {\ell}} Y _ {i}$ avoids ${0}/0$). Because $(Y _ {i}) _ {i \in B}$ is conditionally independent of $𝒫 _ {A}$ given $(X _ {i}) _ {i \in B}$, every leaf with $n _ {\ell,B} \ge 1$ satisfies $𝔼[\widehat{\mu} _ {\ell,B} \mid 𝒫 _ {A}, (X _ {i}) _ {i \in B}] = n _ {\ell,B}^{-1}\sum _ {i \in B : X _ {i} \in R _ {\ell}} m(X _ {i})$ a.s. and $𝔼[\widehat{\mu} _ {\ell,B} \mid 𝒫 _ {A}, n _ {\ell,B} \ge 1] = 𝔼[Y \mid X \in R _ {\ell}]$, eliminating adaptive split-selection bias.

**Note.** Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 610-610; manuscript p. 940.

**Note (references).** (1) Wager, Stefan, and Susan Athey (2018): “Estimation and inference of heterogeneous treatment effects using random forests,” *Journal of the American Statistical Association*, 113, 1228-1242. · [DOI 10.1080/01621459.2017.1319839](https://doi.org/10.1080/01621459.2017.1319839)

---

### Definition (29.16 bagging estimator)

**Depends on:** none

**Statement.**
Bagging (**b**ootstrap **agg**regat**ing**) was introduced by Breiman (1996) as a method to reduce the variance of a predictor. We focus here on its use for estimation of a conditional expectation. The basic idea is simple. You generate a large number $B$ of bootstrap samples, estimate your regression model on each bootstrap sample, and take the average of the bootstrap regression estimates. The average of the bootstrap estimates is the bagging estimator of the CEF.

We first describe the estimation algorithm. Let $m(x)=𝔼[Y \mid X=x]$ be the CEF and $\widehat{m}(x)$ an estimator such as a regression tree. Let $\widehat{m} _ {b}^{\ast}(x)$ be the same estimator constructed on a bootstrap sample. The bagging estimator of $m(x)$ is

$$
    \widehat{m} _ {\mathrm{bag}}(x)=\frac{1}{B} \sum _ {B=1}^{b} \widehat{m} _ {b}^{\ast}(x) .
$$

As $B$ increases this converges in bootstrap probability to the ideal bagging estimator $𝔼^{\ast}\left[\hat{m}^{\ast}(x)\right]$.

**Note (printed slip).** The display for $\widehat{m} _ {\mathrm{bag}}(x)$ prints the summation limits reversed as $\sum _ {B=1}^{b}$; read $\sum _ {b=1}^{B}$.

**Note (addendum).** Mathematical completion: Correcting $\sum _ {B=1}^{b}$ to $\sum _ {b=1}^{B}$, conditional on the observed sample $𝒟 _ {n} = \lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$, the bootstrap estimators $(\widehat{m} _ {1}^{\ast}(x), \dots, \widehat{m} _ {B}^{\ast}(x))$ are i.i.d. under the bootstrap measure $ℙ^{\ast}$; assuming $𝔼^{\ast}\vert\widehat{m} _ {1}^{\ast}(x)\vert \lt \infty$ (automatic on a finite discrete bootstrap support whenever each $\widehat{m} _ {b}^{\ast}(x)$ is finite), Kolmogorov's SLLN (`hansen_2022_probabilitystatistics :: Theorem 7.12`, applied under $ℙ^{\ast}$ given $𝒟 _ {n}$) gives $\widehat{m} _ {\mathrm{bag}}(x) \to \widehat{m} _ {\infty}(x) := 𝔼^{\ast}[\widehat{m} _ {1}^{\ast}(x)]$ $ℙ^{\ast}$-a.s. (and in $L^{2}(ℙ^{\ast}){}$) as $B \to \infty$. Unconditionally across both $𝒟 _ {n}$ and the $B$ conditionally i.i.d. draws, assume $\sigma^{2} := \mathop{\mathrm{var}}\nolimits[\widehat{m} _ {1}^{\ast}(x)] \in (0, \infty)$ and define the pairwise inter-tree correlation $\rho := \mathop{\mathrm{corr}}\nolimits(\widehat{m} _ {1}^{\ast}(x), \widehat{m} _ {2}^{\ast}(x))$; by the law of total covariance and conditional independence given $𝒟 _ {n}$, $\mathop{\mathrm{cov}}\nolimits(\widehat{m} _ {1}^{\ast}(x), \widehat{m} _ {2}^{\ast}(x)) = 𝔼[\mathop{\mathrm{cov}}\nolimits^{\ast}(\widehat{m} _ {1}^{\ast}(x), \widehat{m} _ {2}^{\ast}(x))] + \mathop{\mathrm{var}}\nolimits[𝔼^{\ast}[\widehat{m} _ {1}^{\ast}(x)]] = \mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\infty}(x)] \ge 0$, so $\rho = \mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\infty}(x)]/\sigma^{2} \in [0, 1]$ and $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{bag}}(x)] = B^{-2}(B\sigma^{2} + B(B - 1)\rho\sigma^{2}) = \rho\sigma^{2} + \frac{1 - \rho}{B}\sigma^{2} \to \rho\sigma^{2} \le \sigma^{2}$ as $B \to \infty$ (Breiman (1996, Section 4); Breiman (2001)). Note that if $\widehat{m}(x) = n^{-1}\sum _ {i=1}^{n}\psi(Y _ {i}, X _ {i}; x)$ is symmetric and linear in the empirical measure, $𝔼^{\ast}[\widehat{m} _ {1}^{\ast}(x)] = \widehat{m}(x)$, so $\widehat{m} _ {\infty}(x) = \widehat{m}(x)$ and bagging gives no variance reduction relative to $\widehat{m}(x)$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 616-616, 620-626; manuscript p. 940.

**Note (references).** (1) Breiman, Leo (1996): “Bagging predictors,” *Machine Learning*, 24, 123-140. · [DOI 10.1023/a:1018054314350](https://doi.org/10.1023/a:1018054314350) (2) Breiman, Leo (2001): “Random forests,” *Machine Learning*, 45, 5-32. · [DOI 10.1023/a:1010933404324](https://doi.org/10.1023/a:1010933404324) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (29.16 out-of-bag prediction error and CV criterion)

**Depends on:** Definition (29.16 bagging estimator)

**Statement.**
One convenient by-product of bagging is a CV proxy called the **out-of-bag (OOB)** prediction error. A typical nonparametric bootstrap sample contains about 63\% of the original observations, meaning that about 37\% of the observations are not present in that bootstrap sample. Therefore a bootstrap estimate of the regression function $m(x)$ constructed on this bootstrap sample has "left out" about 37\% of the observations, meaning that valid prediction errors can be calculated on these "left out" observations. Alternatively, for any given observation $i$, out of the $B$ bootstrap samples about $0.63 \times B$ samples will contain this observation and about $0.37 \times B$ samples will not include this observation. The bagging "leave $i$ out" estimator $\widehat{m} _ {-i}(x)$ of $m(x)$ is obtained by averaging just this second set (the 37\% which exclude the observation). The **out-of-bag error** is $\widetilde{e} _ {i}=Y _ {i}-\widehat{m} _ {-i}\left(X _ {i}\right)$. The **out-of-bag CV** criterion is $\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}$. This can be used as an estimator of out-of-sample MSFE and can be used to compare and select models.

**Note (addendum).** Mathematical completion: In a nonparametric bootstrap sample of size $n \ge 2$ drawn uniformly with replacement from $\lbrace1, \dots, n\rbrace$, the multiplicity $N _ {ib} \sim \mathop{\mathrm{Binomial}}\nolimits(n, 1/n)$ of observation $i$ in draw $b$ satisfies $ℙ^{\ast}(N _ {ib} = 0) = (1 - 1/n)^{n}$, which increases strictly toward $\lim _ {n \to \infty}(1 - 1/n)^{n} = e^{-1} \approx 0.36788$ ($36.8{\char"25}$, with inclusion probability $1 - (1 - 1/n)^{n} \to 1 - e^{-1} \approx 0.63212$). Letting $ℬ _ {-i} := \lbrace b \in \lbrace1, \dots, B\rbrace : N _ {ib} = 0\rbrace$, the out-of-bag predictor $\widehat{m} _ {-i}(X _ {i}) := \vert ℬ _ {-i}\vert^{-1}\sum _ {b \in ℬ _ {-i}}\widehat{m} _ {b}^{\ast}(X _ {i})$ is well-defined on the event $\bigcap _ {i=1}^{n}\lbrace\vert ℬ _ {-i}\vert \ge 1\rbrace$, whose conditional probability satisfies $ℙ^{\ast}\bigl(\bigcap _ {i=1}^{n}\lbrace\vert ℬ _ {-i}\vert \ge 1\rbrace\bigr) \ge 1 - n\bigl(1 - (1 - 1/n)^{n}\bigr)^{B} \ge 1 - n(1 - 1/4)^{B} \to 1$ exponentially fast as $B \to \infty$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 639-639; manuscript p. 942.

---

### Definition (29.16 infinitesimal jackknife variance estimator)

**Depends on:** Definition (29.16 bagging estimator)

**Statement.**
Wager, Hastie, and Efron (2014) propose estimators of $V _ {n}(x)=\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\text {bag }}(x)\right]$. Let $N _ {i b}$ denote the number of times observation $i$ appears in the bootstrap sample $b$ and $N _ {i}=B^{-1} \sum _ {b=1}^{B} N _ {i b}$. The **infinitesimal jackknife** estimator of $V _ {n}$ is

$$
    \widehat{V} _ {n}(x)=\sum _ {i=1}^{n} \mathop{\mathrm{cov}}\nolimits^{\ast}\left(N _ {i}, \widehat{m} _ {\mathrm{bag}}(x)\right)^{2}=\sum _ {i=1}^{n}\left(\frac{1}{B} \sum _ {b=1}^{B}\left(N _ {i b}-N _ {i}\right)\left(\widehat{m} _ {b}^{\ast}(x)-\widehat{m} _ {\mathrm{bag}}(x)\right)\right)^{2} . \qquad (29.18)
$$

This variance estimator is based on Efron (2014).

**Note (printed slip).** In (29.18), the middle expression prints $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {i}, \widehat{m} _ {\mathrm{bag}}(x))^{2}$, where $N _ {i}$ and $\widehat{m} _ {\mathrm{bag}}(x)$ are already averaged over $b=1,\ldots,B$; as shown by the explicit sum on the right, read $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {i b}, \widehat{m} _ {b}^{\ast}(x))^{2}$ across bootstrap draws $b$.

**Note (addendum).** Mathematical completion: Correcting $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {i}, \widehat{m} _ {\mathrm{bag}}(x))^{2}$ to $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {ib}, \widehat{m} _ {b}^{\ast}(x))^{2}$, as $B \to \infty$ the estimator (29.18) converges $ℙ^{\ast}$-a.s. to the ideal bootstrap infinitesimal jackknife functional $V _ {\mathrm{IJ}}^{\infty}(x) := \sum _ {i=1}^{n}\bigl(\mathop{\mathrm{cov}}\nolimits _ {\ast}(N _ {i1}, \widehat{m} _ {1}^{\ast}(x))\bigr)^{2}$ (Efron (2014, Theorem 1)), which coincides with the directional-derivative jackknife variance of the smoothed bootstrap functional $P \mapsto 𝔼 _ {P}[\widehat{m}^{\ast}(x)]$ at the empirical measure $P _ {n}$. However, for *finite* $B$, because $\sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits _ {\ast}(N _ {i1}) = n(1 - 1/n) = n - 1$ sums across all $n$ observations, expanding the squared sample covariance across $b = 1, \dots, B$ reveals an upward Monte Carlo bias $𝔼^{\ast}[\widehat{V} _ {n}(x)] = \frac{(B - 1)^{2}}{B^{2}}V _ {\mathrm{IJ}}^{\infty}(x) + \frac{B - 1}{B^{2}}\sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits _ {\ast}\bigl((N _ {i1} - 1)(\widehat{m} _ {1}^{\ast}(x) - \widehat{m} _ {\infty}(x))\bigr) \approx V _ {\mathrm{IJ}}^{\infty}(x) + \frac{n}{B}\mathop{\mathrm{var}}\nolimits _ {\ast}(\widehat{m} _ {1}^{\ast}(x))$; thus raw (29.18) requires $B \gg n$ for consistency unless one subtracts the Wager, Hastie, and Efron (2014, eq. (6)) bias correction $\frac{n - 1}{B^{2}}\sum _ {b=1}^{B}(\widehat{m} _ {b}^{\ast}(x) - \widehat{m} _ {\mathrm{bag}}(x))^{2}$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 641-647; manuscript p. 942.

**Note (references).** (1) Efron, Bradley (2014): “Estimation and accuracy after model selection,” (with discussion), *Journal of the American Statistical Association*, 109, 991-1007. · [DOI 10.1080/01621459.2013.823775](https://doi.org/10.1080/01621459.2013.823775) (2) Wager, Stefan, Trevor Hastie, and Bradley Efron (2014): “Confidence intervals for random forests: The jackknife and the infinitesimal jackknife,” *The Journal of Machine Learning Research*, 15, 1625-1651. · [Preprint DOI 10.48550/arXiv.1311.4555](https://doi.org/10.48550/arXiv.1311.4555)

---

### Definition (29.16 subsampling bagging estimator)

**Depends on:** Definition (29.16 bagging estimator)

**Statement.**
While Breiman's proposal and most applications of bagging are implemented using the nonparametric bootstrap, an alternative is to use subsampling. A subsampling estimator is based on sampling without replacement rather than with replacement as done in the conventional bootstrap. Samples of size $s\lt n$ are drawn from the original sample and used to construct the estimator $\hat{m} _ {b}^{\ast}(x)$. Otherwise the methods are identical. It turns out that it is somewhat easier to develop a distribution theory for bagging under subsampling, so a subsampling assumption is frequently employed in theoretical treatments.

**Note (addendum).** Mathematical completion: When subsets $S _ {b} \subset \lbrace1, \dots, n\rbrace$ of fixed cardinality $s \in \lbrace1, \dots, n - 1\rbrace$ are drawn uniformly *without* replacement, the ideal bagged estimator $𝔼^{\ast}[\widehat{m}^{\ast}(x)] = \binom{n}{s}^{-1}\sum _ {\vert S\vert = s}\widehat{m} _ {S}(x)$ is a complete $\text{order-}s$ symmetric U-statistic (and the $\text{finite-}B$ average is an incomplete U-statistic; Bühlmann and Yu (2002, Section 3.3); Mentch and Hooker (2016)). Sampling without replacement eliminates duplicate observations within each subsample and enables direct application of the Hoeffding–ANOVA decomposition (`Efron and Stein (1981)` Decomposition Lemma and Theorem 1) when $s = s _ {n} \to \infty$ with $s _ {n}/n \to 0$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 649-649; manuscript p. 942.

**Note (references).** (1) Bühlmann, Peter and Bin Yu (2002): “Analyzing bagging,” *The Annals of Statistics*, 30, 927-961 . · [DOI 10.1214/aos/1031689014](https://doi.org/10.1214/aos/1031689014) (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (3) Mentch, Lucas and Giles Hooker (2016): “Quantifying uncertainty in random forests via confidence intervals and hypothesis tests,” *Journal of Machine Learning Research*, 17(26), 1-41. · No DOI, ISBN or JSTOR identifier found.

---

### Procedure (29.17 random forest algorithm)

**Depends on:** Procedure (29.15 regression tree growth algorithm), Definition (29.16 bagging estimator)

**Statement.**
The basic random forest algorithm is as follows. The recommended defaults are taken from the description in Hastie, Tibshirani, and Friedman (2008).

1. Pick a minimum leaf size $N _ {\text {min }}$ (default $=5$), a minimal split fraction $\alpha \in[0,1)$, and a sampling number $m\lt p$ (default $=p / 3$).
2. For $b=1, \ldots, B$ :
    (a) Draw a nonparametric bootstrap sample.
    (b) Grow a regression tree on the bootstrap sample using the following steps:
        i. Select $m$ variables at random from the $p$ regressors.
        ii. Among these $m$ variables, pick the one which produces the best regression split, where each split subsample has at least $N _ {\text {min }}$ observations and at least a fraction $\alpha$ of the observations in the branch.
        iii. Split the bootstrap sample accordingly.
    (c) Stop when each leaf has between $N _ {\min }$ and $2 N _ {\min }-1$ observations.
    (d) Set $\widehat{m} _ {b}(x)$ as the sample mean of $Y$ on each leaf of the bootstrap tree.
3. $\widehat{m} _ {\mathrm{rf}}(x)=B^{-1} \sum _ {B=1}^{b} \widehat{m} _ {b}(x)$.

**Note (printed slip).** Step 3 prints the summation limits reversed as $\sum _ {B=1}^{b}$; read $\sum _ {b=1}^{B}$.

**Note (addendum).** Mathematical completion: Three parameter constraints are needed for well-posedness of Steps 1–3 (after correcting $\sum _ {B=1}^{b}$ to $\sum _ {b=1}^{B}$ in Step 3): (1) the feature-subsampling count must be an integer $m \in \lbrace1, \dots, p\rbrace$ (e.g., $m = \max(1, \lfloor p/3 \rfloor){}$); (2) the minimal split fraction must satisfy $\alpha \in [0, 1/2]$ rather than $\alpha \in [0, 1)$, because any binary partition $n _ {L} + n _ {R} = n _ {\mathrm{branch}}$ satisfies $\min(n _ {L}, n _ {R}) \le \frac{1}{2}n _ {\mathrm{branch}}$, so *no* split can place strictly more than half of the branch into both children; and (3) Step 2(c)'s terminal leaf range $[N _ {\min}, 2N _ {\min} - 1]$ holds guaranteedly only when $\alpha = 0$ and candidate regressors have untied values—when $\alpha \in (0, 1/2]$ or all $m$ drawn regressors are constant/tied on a branch of size $\ge 2N _ {\min}$, no valid split satisfying Step 2(b)(ii) may exist, so termination must be read as "stop splitting a branch when no candidate split among the $m$ drawn regressors satisfies $n _ {L}, n _ {R} \ge \max(N _ {\min}, \lceil \alpha n _ {\mathrm{branch}} \rceil)$". By Breiman (2001, Theorem 1.2), $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{rf}}(x)] = \rho(m)\sigma^{2}(m) + \frac{1 - \rho(m)}{B}\sigma^{2}(m)$, where restricting each split to $m \lt p$ random coordinates reduces inter-tree correlation $\rho(m)$ relative to bagged trees ($m = p$) by preventing a few dominant covariates from dictating top-level splits across all $B$ trees.

**Note.** Section 29.17 Random Forests. Source passage: Ch_29/Ch_29.md, lines 657-668; manuscript p. 942-943.

**Note (references).** (1) Breiman, Leo (2001): “Random forests,” *Machine Learning*, 45, 5-32. · [DOI 10.1023/a:1010933404324](https://doi.org/10.1023/a:1010933404324) (2) Hastie, Trevor, Robert Tibshirani, and Jerome Friedman (2008): *The Elements of Statistical Learning: Data Mining, Inference, and Prediction,* Springer. · [DOI 10.1007/978-0-387-84858-7](https://doi.org/10.1007/978-0-387-84858-7)

---

### Result (29.17 Wager and Athey asymptotic normality of honest random forests)

**Depends on:** Definition (29.15 honest tree), Definition (29.16 subsampling bagging estimator), Procedure (29.17 random forest algorithm)

**Regime.** i.i.d.; X ~ U[0,1]^p with fixed p, Lipschitz-continuous conditional mean and variance, subsampling random forest built with honest trees, and minimal split fraction 0 < alpha <= 0.2.

**Delivers.** Pointwise asymptotic standard normality of the studentized random forest regression estimator.

**Statement.**
A variant proposed by Wager and Athey (2018) is to use **honest trees** (see the discussion at the end of Section 29.15) to remove the dependence between the sample splits and the sample means.

Consistency and asymptotic normality has been established by Wager and Athey (2018). They assume that the conditional expectation and variance are Lipschitz-continuous in $x, X \sim U[0,1]^{p}$, and $p$ is fixed ${ }^{5}$. They assume that the random forest is created by subsampling, estimated by honest trees, and that the minimal split fraction satisfies ${0\lt\alpha \leq 0.2}$. Under these conditions they establish that pointwise in $x$

$$
    \frac{\hat{m} _ {\mathrm{rf}}(x)-m(x)}{\sqrt{V _ {n}(x)}} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1)
$$

for some variance sequence $V _ {n}(x) \rightarrow 0$. These results justify inference for random forest estimation of the regression function and standard error calculation. The asymptotic distribution does not contain a bias component, indicating that the estimator is undersmoothed. The Wager-Athey conditions for asymptotic normality are surprisingly weak. The theory does not give insight, however, into the convergence rate of the estimator. The essential idea of the result is as follows. The splitting algorithm and restrictions ensure that the regressor space is (in a rough sense) evenly split into $N \sim n^{\gamma}$ leaves which grows at a power rate. This ensures that the estimator is asymptotically unbiased. With suitable control over $\gamma$ the squared bias can be made smaller than the variance. The assumption that ${\alpha\gt0}$ ensures that the number of observations per leaf increases with $n$. When combined with the honest tree construction, this ensures asymptotic normality of the estimator.

**Proof.** Not proved in source. The book says: "Consistency and asymptotic normality has been established by Wager and Athey (2018)."

**Note (addendum).** Mathematical completion (complete hypothesis list and Hoeffding–Hájek U-statistic proof architecture): Beyond i.i.d. sampling $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with $X _ {i}$ having density bounded away from ${0}$ and $\infty$ on $[0, 1]^{p}$ ($p$ fixed), Lipschitz continuity of $m(x) = 𝔼[Y \mid X = x]$ and $x \mapsto 𝔼[Y^{2} \mid X = x]$, honest double-sample trees (`Definition (29.15 honest tree)`), and $\alpha$-regular splits (${0 \lt \alpha \le 0.2}$), Wager and Athey (2018, Theorem 3.1) also require symmetric trees (the tree's randomized output does not depend on the order of the training sample) and three additional load-bearing conditions omitted from the text's summary: (i) *random-split positivity*: at every split, each coordinate $j \in \lbrace1, \dots, p\rbrace$ is selected to split with probability at least $\pi/p$ ($\pi \in (0, 1]$), ensuring leaf diameters shrink to ${0}$ in *every* coordinate (otherwise an unsplit relevant coordinate leaves $O(1)$ asymptotic bias!); (ii) *conditional Lyapunov moment & non-degeneracy*: $𝔼[\vert Y - m(X)\vert^{2+\delta} \mid X = x] \le M \lt \infty$ (${\delta \gt 0}$) and $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] \gt 0$ (if $Y = m(X)$ is noiseless, $V _ {n}(x)$ can degenerate); and (iii) *undersmoothed subsample rate*: subsample size $s _ {n} \asymp n^{\beta}$ with $\beta _ {\min} \lt \beta \lt 1$, where $\beta _ {\min} := \bigl(1 + \frac{\pi}{p}\frac{\log((1 - \alpha)^{-1})}{\log(\alpha^{-1})}\bigr)^{-1} \in (0, 1)$ (and Monte Carlo count $B = B _ {n}$ large enough that incomplete-U-statistic resampling error $(B _ {n}V _ {n}(x))^{-1}\mathop{\mathrm{var}}\nolimits(T) \to 0$). *Proof derivation*: Treating the ideal subsampled forest $\widehat{m} _ {\mathrm{rf}}(x) = \binom{n}{s _ {n}}^{-1}\sum _ {\vert S\vert=s _ {n}}𝔼 _ {\xi}[T(x; \xi; Z _ {S})]$ as a generalized U-statistic of diverging order $s _ {n}$, decompose $\widehat{m} _ {\mathrm{rf}}(x) - m(x) = (\widehat{m} _ {\mathrm{rf}}(x) - 𝔼[\widehat{m} _ {\mathrm{rf}}(x)]) + (𝔼[\widehat{m} _ {\mathrm{rf}}(x)] - m(x))$. First (*Bias*): $\alpha$-regularity keeps leaf sample sizes at depth $d$ between $\alpha^{d}s _ {n}$ and $(1 - \alpha)^{d}s _ {n}$, forcing $d \ge c _ {1}\log s _ {n}$, while marginal coordinate split probability $\ge \pi/p$ shrinks expected leaf diameter along each axis at rate $O(s _ {n}^{-(\pi/(2p))\log((1-\alpha)^{-1})/\log(\alpha^{-1})})$; by honesty and Lipschitz continuity of $m$, $\vert 𝔼[\widehat{m} _ {\mathrm{rf}}(x)] - m(x)\vert = O(s _ {n}^{-(\pi/(2p))\log((1-\alpha)^{-1})/\log(\alpha^{-1})})$ (Wager and Athey (2018, Lemma 3.2)). Second (*Hájek projection & CLT*): define the first-order Hájek projection $\mathring{m} _ {\mathrm{rf}}(x) := 𝔼[\widehat{m} _ {\mathrm{rf}}(x)] + \frac{s _ {n}}{n}\sum _ {i=1}^{n} T _ {1}(Z _ {i})$ with $T _ {1}(z) := 𝔼[T(x; \xi; z, Z _ {2}, \dots, Z _ {s _ {n}})] - 𝔼[T]$ and $V _ {n}(x) := \mathop{\mathrm{var}}\nolimits[\mathring{m} _ {\mathrm{rf}}(x)] = \frac{s _ {n}^{2}}{n}\mathop{\mathrm{var}}\nolimits[T _ {1}(Z _ {1})]$. By the Hoeffding (ANOVA) decomposition (Efron and Stein (1981, Decomposition Lemma)) bound $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{rf}}(x) - \mathring{m} _ {\mathrm{rf}}(x)] = \sum _ {k \ge 2}\binom{s _ {n}}{k}^{2}\mathop{\mathrm{var}}\nolimits[T _ {k}]/\binom{n}{k} \le \frac{s _ {n}(s _ {n} - 1)}{n(n - 1)}\mathop{\mathrm{var}}\nolimits[T] \le (\frac{s _ {n}}{n})^{2}\mathop{\mathrm{var}}\nolimits[T]$ (with $T _ {k}$ the $k$-th order ANOVA term of $T$, extending $T _ {1}$, so that $\sum _ {k=1}^{s _ {n}}\binom{s _ {n}}{k}\mathop{\mathrm{var}}\nolimits[T _ {k}] = \mathop{\mathrm{var}}\nolimits[T]$) combined with the local leaf-concentration lower bound $\mathop{\mathrm{var}}\nolimits[T _ {1}(Z _ {1})] \gtrsim (s _ {n}\log^{p}s _ {n})^{-1}\mathop{\mathrm{var}}\nolimits[T]$ (Wager and Athey (2018, Theorem 3.3)), $\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{rf}}(x) - \mathring{m} _ {\mathrm{rf}}(x)]/V _ {n}(x) = O((s _ {n}/n)\log^{p}s _ {n}) \to 0$ since ${\beta \lt 1}$. Meanwhile $\beta \gt \beta _ {\min}$ forces $\vert 𝔼[\widehat{m} _ {\mathrm{rf}}(x)] - m(x)\vert/\sqrt{V _ {n}(x)} \to 0$, and Lyapunov's triangular-array CLT (`hansen_2022_probabilitystatistics :: Result (9.2 Lyapunov condition implies the CLT)`) applied to $V _ {n}(x)^{-1/2}\frac{s _ {n}}{n}\sum _ {i=1}^{n}T _ {1}(Z _ {i})$ yields $\mathrm{N}(0, 1)$. Finally, contrary to the subsequent paragraph's remark that ratio-consistency of $\widehat{V} _ {n}(x)$ is asserted without proof, Wager and Athey (2018, Theorem 4.1) *do* prove $\widehat{V} _ {\mathrm{IJ}}(x)/V _ {n}(x) \xrightarrow{p} 1$ for subsampled honest random forests.

**Note.** Footnote 5 notes that Wager and Athey (2018) replace uniformity of $X$ by a joint density bounded away from zero and infinity, and the subsequent paragraph notes their unproved assertion that the infinitesimal jackknife estimator (29.18) is ratio-consistent for $V _ {n}(x)$. Section 29.17 Random Forests. Source passage: Ch_29/Ch_29.md, lines 676-684; manuscript p. 943.

**Note (references).** (1) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Wager, Stefan, and Susan Athey (2018): “Estimation and inference of heterogeneous treatment effects using random forests,” *Journal of the American Statistical Association*, 113, 1228-1242. · [DOI 10.1080/01621459.2017.1319839](https://doi.org/10.1080/01621459.2017.1319839)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/HonestForestWagerAtheyAsymptoticNormality.lean#L24-L156)

---

### Definition (29.18 ensembling and stacking)

**Depends on:** none

**Statement.**
Ensembling is the term used in machine learning for model averaging across machine learning algorithms. Ensembling is popular in applied machine learning.

We discussed model averaging models in Sections 28.26-28.31. Ensembling for machine learning can use many of the same methods. One popular method known as **stacking** is the same as Jackknife Model Averaging discussed in Section 28.29. This selects the model averaging weights by minimizing a cross-validation criterion, subject to the constraint that the weights are non-negative and sum to one.

**Note (addendum).** Mathematical completion: Given $M \ge 2$ candidate learners $(\widehat{m} _ {1}, \dots, \widehat{m} _ {M})$ and $K$-fold cross-fitted out-of-fold predictions $\widetilde{Y} _ {im} := \widehat{m} _ {m}^{(-k(i))}(X _ {i})$ (which generalize linear leave-one-out JMA to arbitrary nonlinear/tree/regularized learners where Sherman–Morrison shortcuts do not apply; Wolpert (1992); Breiman (1996b)), stacking selects weights on the compact convex probability simplex $𝒮 _ {M} := \lbrace w \in ℝ^{M} : w _ {m} \ge 0,\mkern5mu \sum _ {m=1}^{M} w _ {m} = 1\rbrace$ by solving the convex quadratic program $\widehat{w} _ {\mathrm{stack}} \in \mathop{\mathrm{argmin}}\nolimits _ {w \in 𝒮 _ {M}} \sum _ {i=1}^{n}(Y _ {i} - \sum _ {m=1}^{M} w _ {m}\widetilde{Y} _ {im})^{2}$. Because the objective is continuous and convex on compact $𝒮 _ {M}$, a measurable minimizer always exists (unique whenever the centered prediction differences $\lbrace\widetilde{𝒀} _ {m} - \widetilde{𝒀} _ {M}\rbrace _ {m=1}^{M-1}$ are linearly independent), and imposing $w \in 𝒮 _ {M}$ prevents extreme collinearity inflation when candidate learners produce nearly identical predictions (`Definition (28.30 Granger-Ramanathan weights)`). Moreover, van der Laan, Polley, and Hubbard (2007, Theorem 1) establish a finite-sample oracle inequality for $K$-fold cross-validated stacking (Super Learner) under uniformly bounded losses, proving it achieves the risk of the infeasible best simplex combination up to $O((\log M)/n)$.

**Note.** Section 29.18 Ensembling. Source passage: Ch_29/Ch_29.md, lines 692-692, 696-696; manuscript p. 943-944.

**Note (references).** (1) Breiman, Leo (1996): “Stacked regressions,” *Machine Learning*, 24, 49-64. · [DOI 10.1023/a:1018046112532](https://doi.org/10.1023/a:1018046112532) (2) van der Laan, Mark J., Eric C. Polley, and Alan E. Hubbard (2007): “Super learner,” *Statistical Applications in Genetics and Molecular Biology*, 6, Issue 1. · [DOI 10.2202/1544-6115.1309](https://doi.org/10.2202/1544-6115.1309) (3) Wolpert, David H. (1992): “Stacked generalization,” *Neural Networks*, 5, 241-259. · [DOI 10.1016/S0893-6080(05)80023-1](https://doi.org/10.1016/S0893-6080%2805%2980023-1)

---

### Definition (29.19 linear IV model with high-dimensional instruments and Lasso IV)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.14 Post-Lasso estimator)

**Statement.**
The model is linear IV

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid Z] & =0 \cr
    X & =\Gamma^{\prime} Z+U \cr
    𝔼[U \mid Z] & =0
    \end{aligned}
$$

where $\beta$ is $k \times 1$ (fixed) and $\Gamma$ is $p \times n$ with $p$ large. If $p\gt n$ the 2SLS estimator equals least squares. If $p\lt n$ but large the 2SLS estimator suffers from the "many instruments" problem. The authors' recommendation is to estimate $\Gamma$ by Lasso or post-Lasso ${ }^{6}$.

The reduced form equations for the endogenous regressors are $X _ {j}=\gamma _ {j}^{\prime} Z+U _ {j}$. Each is estimated separately by Lasso yielding coefficient estimates $\widehat{\gamma} _ {j}$ which are stacked into the matrix $\widehat{\Gamma} _ {\text {Lasso }}$ and used to form the predicted values $\widehat{𝑿} _ {\text {Lasso }}=𝒁 \widehat{\Gamma} _ {\text {Lasso }}$. The Lasso IV estimator is

$$
    \widehat{\beta} _ {\text {Lasso-IV }}=\left(\widehat{𝑿} _ {\text {Lasso }}^{\prime} 𝑿\right)^{-1}\left(\widehat{𝑿} _ {\text {Lasso }}^{\prime} 𝒀\right) .
$$

**Note (printed slip).** The text following the linear IV display states that $\Gamma$ is $p \times n$; since $X=\Gamma^{\prime} Z+U$ with $k \times 1$ endogenous regressor vector $X$ and $p \times 1$ instrument vector $Z$, read $p \times k$.

**Note (addendum).** Mathematical completion: Correcting the dimension of $\Gamma = [\gamma _ {1}, \dots, \gamma _ {k}]$ from $p \times n$ to $p \times k$, two exact algebraic facts govern (29.19)'s motivation and well-posedness: (1) whenever $p \ge n$ and $\mathop{\mathrm{rank}}\nolimits(𝒁) = n$ (so $\mathop{\mathrm{col}}\nolimits(𝒁) = ℝ^{n}$), the orthogonal projection onto $\mathop{\mathrm{col}}\nolimits(𝒁)$ is $𝑷 _ {𝒁} = 𝒁𝒁^{\dagger} = 𝑰 _ {n}$, whence $\widehat{𝑿} _ {\mathrm{2SLS}} = 𝑷 _ {𝒁}𝑿 = 𝑿$ and $\widehat{\beta} _ {\mathrm{2SLS}} = (𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝒀 = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta} _ {\mathrm{ols}}$ identically (assuming $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$), reproducing the full endogeneity bias of OLS (and when $p \lt n$ with $p/n \to \alpha \in (0, 1)$, Bekker (1994, Theorem 1) shows 2SLS remains inconsistent); (2) finite-sample existence of $\widehat{\beta} _ {\mathrm{Lasso\text{-}IV}} = (\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿)^{-1}\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝒀$ requires $\det(\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿) \ne 0$—in particular $\mathop{\mathrm{rank}}\nolimits(\widehat{\Gamma} _ {\mathrm{Lasso}}) = k$ so at least $k$ instruments are active (if all instruments are weak/irrelevant so $\widehat{\Gamma} _ {\mathrm{Lasso}} = 0$, $\widehat{𝑿} _ {\mathrm{Lasso}} = 0$ makes $\widehat{\beta} _ {\mathrm{Lasso\text{-}IV}}$ undefined, which Belloni, Chen, Chernozhukov, and Hansen (2012, Section 2.3) note usefully flags weak identification rather than reporting spurious 2SLS estimates; note also that $\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿$ is asymmetric under shrinkage Lasso, whereas Post-Lasso 2SLS satisfies $\widehat{𝑿} _ {\mathrm{PL}}^{\prime}𝑿 = \widehat{𝑿} _ {\mathrm{PL}}^{\prime}\widehat{𝑿} _ {\mathrm{PL}} \ge 0$).

**Note.** Footnote 6 notes that any machine learning first-stage estimator can be used in principle, although the cited regularity conditions are for Lasso. Section 29.19 Lasso IV. Source passage: Ch_29/Ch_29.md, lines 704-721; manuscript p. 944.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)

---

### Definition (29.19 split-sample and cross-fit Lasso SSIV estimators)

**Depends on:** Definition (29.19 linear IV model with high-dimensional instruments and Lasso IV)

**Statement.**
The paper discusses alternative formulations. One is obtained by split-sample estimation as in Angrist and Krueger (1995) (see Section 12.14). Divide the sample randomly into two independent halves $A$ and $B$. Use $A$ to estimate the reduce form equations by Lasso. Then use $B$ to estimate the structural coefficient $\beta$. Specifically, using sample $A$ construct the Lasso coefficient estimate matrix $\widehat{\Gamma} _ {\text {Lasso, } A}$. Combine this with sample $B$ to create the predicted values $\widehat{𝑿} _ {\text {Lasso }, B}=𝒁 _ {B} \widehat{\Gamma} _ {\text {Lasso }, A}$. Finally, using $B$ construct the estimator

$$
    \widehat{\beta} _ {\text {Lasso }, B}=\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝑿 _ {B}\right)^{-1}\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝒀 _ {B}\right) .
$$

We can reverse the procedure. Use $B$ to estimate the reduced form coefficient matrix $\widehat{\Gamma} _ {\text {Lasso, } B}$ by Lasso and use $A$ to estimate the structural coefficient, thus $\widehat{𝑿} _ {\text {Lasso, } A}=𝒁 _ {A} \widehat{\Gamma} _ {\text {Lasso }, B}$. The moments are averaged to obtain the Lasso SSIV estimator

$$
    \widehat{\beta} _ {\text {Lasso-SSIV }}=\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝑿 _ {B}+\widehat{𝑿} _ {\text {Lasso }, A}^{\prime} 𝑿 _ {A}\right)^{-1}\left(\widehat{𝑿} _ {\text {Lasso }, B}^{\prime} 𝒀 _ {B}+\widehat{𝑿} _ {\text {Lasso }, A}^{\prime} 𝒀 _ {A}\right) .
$$

In later work (see Section 29.22) the authors describe $\widehat{\beta} _ {\text {Lasso }, B}$ as a "sample split" and $\widehat{\beta} _ {\text {Lasso-SSIV }}$ as a "cross-fit" estimator.

**Note (addendum).** Mathematical completion: Given a random partition $\lbrace1, \dots, n\rbrace = A \sqcup B$ drawn independently of $\lbrace(Y _ {i}, X _ {i}, Z _ {i})\rbrace _ {i=1}^{n}$ with $\vert A\vert = \lfloor n/2 \rfloor$ and $\vert B\vert = n - \vert A\vert$, well-posedness of $\widehat{\beta} _ {\mathrm{Lasso},B}$ requires $\det(\widehat{𝑿} _ {\mathrm{Lasso},B}^{\prime}𝑿 _ {B}) \ne 0$, while $\widehat{\beta} _ {\mathrm{Lasso\text{-}SSIV}}$ requires only $\det(\widehat{𝑿} _ {\mathrm{Lasso},B}^{\prime}𝑿 _ {B} + \widehat{𝑿} _ {\mathrm{Lasso},A}^{\prime}𝑿 _ {A}) \ne 0$ (both holding w.p.a. 1 under `Theorem 29.4` since $n^{-1}(\widehat{𝑿} _ {\mathrm{Lasso},B}^{\prime}𝑿 _ {B} + \widehat{𝑿} _ {\mathrm{Lasso},A}^{\prime}𝑿 _ {A}) \xrightarrow{p} 𝑸 \gt 0$). Whereas the one-way split-sample estimator $\widehat{\beta} _ {\mathrm{Lasso},B}$ uses only $\vert B\vert \approx n/2$ second-stage observations and has asymptotic variance $2n^{-1}𝑸^{-1}\Omega 𝑸^{-1}$, pooling the two cross-fitted moment equations in $\widehat{\beta} _ {\mathrm{Lasso\text{-}SSIV}}$ recovers the full-sample optimal-IV asymptotic variance $n^{-1}𝑸^{-1}\Omega 𝑸^{-1}$ (`Theorem 29.4`, an early $K = 2$ instance of DML2 in Chernozhukov et al. (2018, Definition 3.2)).

**Note.** Section 29.19 Lasso IV. Source passage: Ch_29/Ch_29.md, lines 723-735; manuscript p. 944-945.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1995): “Split sample instrumental variables estimates of the return to schooling,” *Journal of Business and Economic Statistics*, 13, 225-235. · [DOI 10.1080/07350015.1995.10524597](https://doi.org/10.1080/07350015.1995.10524597) (2) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)

---

[Previous part](part_03.md) · [Next part](part_05.md)
