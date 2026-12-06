[Econometrics: records](../README.md) / [`ch29`](README.md)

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
