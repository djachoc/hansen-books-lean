[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.3 stacked individual and full-sample panel notation)

**Depends on:** Definition (17.2 balanced and unbalanced panel data)

**Statement.**
This chapter focuses on panel data regression models whose observations are pairs ( $Y _ {i t}, X _ {i t}$ ) where $Y _ {i t}$ is the dependent variable and $X _ {i t}$ is a $k$-vector of regressors. These are the observations on individual $i$ for time period $t$.

It will be useful to cluster the observations at the level of the individual. We borrow the notation from Section 4.21 to write $𝒀 _ {i}$ as the $T _ {i} \times 1$ stacked observations on $Y _ {i t}$ for $t \in S _ {i}$, stacked in chronological order. Similarly, we write $𝑿 _ {i}$ as the $T _ {i} \times k$ matrix of stacked $X _ {i t}^{\prime}$ for $t \in S _ {i}$, stacked in chronological order.

We will also sometimes use matrix notation for the full sample. To do so, let $𝒀=\left(𝒀 _ {1}^{\prime}, \ldots, 𝒀 _ {N}^{\prime}\right)^{\prime}$ denote the $n \times 1$ vector of stacked $𝒀 _ {i}$, and set $𝑿=\left(𝑿 _ {1}^{\prime}, \ldots, 𝑿 _ {N}^{\prime}\right)^{\prime}$ similarly.

**Note (addendum).** Mathematical completion: Writing each observed index set in strictly increasing chronological order $S _ {i} = \lbrace t _ {i,1} \lt t _ {i,2} \lt \dots \lt t _ {i,T _ {i}}\rbrace \subseteq \lbrace1, \dots, T\rbrace$, the stacked cluster pair is $𝒀 _ {i} = (Y _ {i,t _ {i,1}}, \dots, Y _ {i,t _ {i,T _ {i}}})^{\prime} \in ℝ^{T _ {i}}$ and $𝑿 _ {i} = (X _ {i,t _ {i,1}}, \dots, X _ {i,t _ {i,T _ {i}}})^{\prime} \in ℝ^{T _ {i} \times k}$, with full-sample stacks $𝒀 \in ℝ^{n}$ and $𝑿 \in ℝ^{n \times k}$ ($n = \sum _ {i=1}^{N} T _ {i}$) satisfying the exact block additivity identities $𝑿^{\prime}𝑿 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝑿 _ {i} = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}} X _ {it}X _ {it}^{\prime}$ and $𝑿^{\prime}𝒀 = \sum _ {i=1}^{N}𝑿 _ {i}^{\prime}𝒀 _ {i} = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}} X _ {it}Y _ {it}$. When $S _ {i}$ is random (Section 17.21), $T _ {i}$ has variable dimension across $\omega \in \Omega$, so in Lean 4 / `Mathlib` formalization one embeds $(𝒀 _ {i}, 𝑿 _ {i})$ into fixed-dimension $ℝ^{T} \times ℝ^{T \times k}$ via multiplication by the diagonal selection matrix $𝑺 _ {i} = \mathop{\mathrm{diag}}\nolimits(s _ {i1}, \dots, s _ {iT})$ with $s _ {it} = \mathbb{1}\lbrace t \in S _ {i}\rbrace$, leaving all quadratic forms and cross-products unchanged.

**Note.** Section 17.3 Notation. Source passage: Ch_17/Ch_17.md, lines 59-63; manuscript p. 603.
