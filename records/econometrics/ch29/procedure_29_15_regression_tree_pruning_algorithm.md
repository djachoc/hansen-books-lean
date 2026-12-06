[Econometrics: records](../README.md) / [`ch29`](README.md)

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
