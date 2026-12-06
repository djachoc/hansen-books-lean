[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.19 balanced and unbalanced designs)

**Depends on:** Definition (3.19 leverage value), Definition (3.19 maximum leverage)

**Statement.**
It is common to say that a regression design is **balanced** when the leverage values are all roughly equal to one another. From Theorem 3.6.3 we deduce that complete balance occurs when $h _ {i i}=\bar{h}=k / n$. An example of complete balance is when the regressors are all orthogonal dummy variables, each of which have equal occurrance of 0's and 1's.

A regression design is **unbalanced** if some leverage values are highly unequal from the others. The most extreme case is $\bar{h}=1$. An example where this occurs is when there is a dummy regressor which takes the value 1 for only one observation in the sample.

**Note (addendum).** Mathematical completion: Clarifying the complete-balance dummy-variable example: because ${\lbrace0, 1\rbrace}$-dummy columns $D _ {1}, \dots, D _ {k} \in \lbrace0, 1\rbrace^{n}$ have nonnegative entries, mutual orthogonality $D _ {j}^{\prime}D _ {\ell} = \sum _ {i=1}^{n} D _ {ji}D _ {\ell i} = 0$ ($j \ne \ell$) requires their active sets $S _ {j} := \lbrace i : D _ {ji} = 1\rbrace$ to be pairwise disjoint, so $𝑿^{\prime}𝑿 = \mathop{\mathrm{diag}}\nolimits(\vert S _ {1}\vert, \dots, \vert S _ {k}\vert)$ and $h _ {ii} = \sum _ {j=1}^{k} D _ {ji}/\vert S _ {j}\vert$. Consequently, orthogonal ${\lbrace0, 1\rbrace}$-dummies achieve complete balance $h _ {11} = \dots = h _ {nn} = k/n$ **if and only if** $S _ {1}, \dots, S _ {k}$ partition $\lbrace1, \dots, n\rbrace$ into $k$ equal-sized groups of size $\vert S _ {j}\vert = n/k$ (which corresponds to "equal occurrence of 0's and 1's", $\vert S _ {j}\vert = n/2$, specifically when $k = 2$ with $D _ {2} = 𝟏 _ {n} - D _ {1}$; for $k = 1$ with $\vert S _ {1}\vert = n/2$ and no intercept, $h _ {ii} \in \lbrace0, 2/n\rbrace$ is not ${1}/n$, whereas for $k \ge 3$ mutually orthogonal two-level factors with equal counts of both levels, complete balance $h _ {i i} = k/n$ is achieved via $\lbrace-1, +1\rbrace$ Hadamard coding satisfying $𝑿^{\prime}𝑿 = n𝑰 _ {k}$). In the extreme unbalanced example where column $j$ of full-rank $𝑿$ is the singleton indicator $s _ {i _ {0}}$, $s _ {i _ {0}} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ implies $𝑷s _ {i _ {0}} = s _ {i _ {0}}$ and $h _ {i _ {0},i _ {0}} = \bar{h} = 1$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1055-1057; manuscript p. 82.
