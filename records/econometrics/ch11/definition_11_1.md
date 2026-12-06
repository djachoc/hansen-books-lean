[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition 11.1

**Depends on:** none

**Statement.**
**Definition 11.1** Let $X$ be a $k \times 1$ random vector.
The **first principal component** is $U _ {1}=h _ {1}^{\prime} X$ where $h _ {1}$ satisfies

$$
    h _ {1}=\underset{h^{\prime} h=1}{\mathop{\mathrm{argmax}}\nolimits} \quad \mathop{\mathrm{var}}\nolimits\left[h^{\prime} X\right] .
$$

The **second principal component** is $U _ {2}=h _ {2}^{\prime} X$ where

$$
    h _ {2}=\underset{h^{\prime} h=1, h^{\prime} h _ {1}=0}{\mathop{\mathrm{argmax}}\nolimits} \mathop{\mathrm{var}}\nolimits\left[h^{\prime} X\right] .
$$

In general, the $j^{t h}$ **principal component** is $U _ {j}=h _ {j}^{\prime} X$ where

$$
    h _ {j}=\underset{h^{\prime} h=1, h^{\prime} h _ {1}=0, \ldots, h^{\prime} h _ {j-1}=0}{\mathop{\mathrm{argmax}}\nolimits} \mathop{\mathrm{var}}\nolimits\left[h^{\prime} X\right] .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\mathop{\mathrm{var}}\nolimits[h^{\prime}X] = h^{\prime}\Sigma h$ requires $𝔼\Vert X\Vert^{2} \lt \infty$ ($\Sigma := \mathop{\mathrm{var}}\nolimits[X] \ge 0$). Because $h \mapsto h^{\prime}\Sigma h$ is continuous and the constrained unit sphere $S _ {j} := \lbrace h \in ℝ^{k} : h^{\prime}h = 1,\thinspace h^{\prime}h _ {1} = \dots = h^{\prime}h _ {j-1} = 0\rbrace$ is nonempty and compact for every $1 \le j \le k$, a maximizer $h _ {j} \in S _ {j}$ always exists by the Weierstrass Extreme Value Theorem, but $\mathop{\mathrm{argmax}}\nolimits$ is set-valued rather than a unique vector: even when all eigenvalues of $\Sigma$ are distinct, $\pm h _ {j}$ achieve the exact same variance, and if an eigenvalue has multiplicity $m \gt 1$, any orthonormal basis of its eigenspace yields valid principal-component weight vectors.

**Note.** Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 782-799; manuscript p. 321.
