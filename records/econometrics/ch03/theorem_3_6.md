[Econometrics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.6

**Depends on:** Definition (3.19 leverage value), Theorem 3.3, Result (Quadratic Inequality B.18)

**Regime.** Deterministic regressor projection with the indicated inverse. The lower bound of one over n additionally assumes an intercept.

**Delivers.** Bounds on individual leverage values and their sum equal to the number of regressors.

**Statement.**
**Theorem 3.6**

1. $0 \leq h _ {i i} \leq 1$.
2. $h _ {i i} \geq 1 / n$ if $X$ includes an intercept.
3. $\sum _ {i=1}^{n} h _ {i i}=k$.

**Referenced equations:**

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Proof.**
We now prove Theorem 3.6. For part 1 let $s _ {i}$ be an $n \times 1$ unit vector with a 1 in the $i^{t h}$ place and zeros elsewhere so that $h _ {i i}=s _ {i}^{\prime} 𝑷 s _ {i}$. Then applying the Quadratic Inequality (B.18) and Theorem 3.3.4,

$$
    h _ {i i}=s _ {i}^{\prime} 𝑷 s _ {i} \leq s _ {i}^{\prime} s _ {i} \lambda _ {\max }(𝑷)=1
$$

as claimed.

For part 2 partition $X _ {i}=\left(1, Z _ {i}^{\prime}\right)^{\prime}$. Without loss of generality we can replace $Z _ {i}$ with the demeaned values $Z _ {i}^{\ast}=Z _ {i}-\bar{Z}$. Then since $Z _ {i}^{\ast}$ and the intercept are orthgonal

$$
    \begin{aligned}
    h _ {i i} & =\left(1, Z _ {i}^{\ast \prime}\right)\left[\begin{array}{cc}
    n & 0 \cr
    0 & 𝒁^{\ast \prime} 𝒁^{\ast}
    \end{array}\right]^{-1}\binom{1}{Z _ {i}^{\ast}} \cr
    & =\frac{1}{n}+Z _ {i}^{\ast \prime}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} Z _ {i}^{\ast} \geq \frac{1}{n} .
    \end{aligned}
$$

For part 3, $\sum _ {i=1}^{n} h _ {i i}=\mathop{\mathrm{tr}}\nolimits 𝑷=k$ where the second equality is Theorem 3.3.3.

**Note (addendum).** Mathematical completion (complete proof of $0 \le h _ {ii} \le 1$, boundary characterizations $h _ {ii} \in \lbrace0, 1\rbrace$, and rigorous intercept lower bound): Assume $n \ge k \ge 1$ and $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. (1) *Complete proof of Part 1 and boundary cases*: While the printed proof establishes only $h _ {ii} \le 1$ (using $\Vert 𝑷\Vert _ {2} = \lambda _ {\max}(𝑷) = 1$ since $k \ge 1$ in `Result (Quadratic Inequality B.18)`), both bounds follow directly from symmetry $𝑷^{\prime} = 𝑷$ and idempotence $𝑷^{2} = 𝑷$ (`Theorem 3.3`): letting $s _ {i} \in ℝ^{n}$ be the $i$-th standard basis vector and $P _ {ij} = s _ {i}^{\prime}𝑷s _ {j}$, we have $h _ {ii} = s _ {i}^{\prime}𝑷s _ {i} = s _ {i}^{\prime}𝑷^{\prime}𝑷s _ {i} = \Vert 𝑷s _ {i}\Vert _ {2}^{2} = \sum _ {j=1}^{n} P _ {ji}^{2} = h _ {ii}^{2} + \sum _ {j \ne i} P _ {ij}^{2}$. Immediately $h _ {ii} = \Vert 𝑷s _ {i}\Vert _ {2}^{2} \ge 0$ (with $h _ {ii} = 0 \iff X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = 0 \iff X _ {i} = 𝟎 _ {k}$ since $(𝑿^{\prime}𝑿)^{-1} \gt 0$), and $h _ {ii}(1 - h _ {ii}) = h _ {ii} - h _ {ii}^{2} = \sum _ {j \ne i} P _ {ij}^{2} \ge 0$ implies $h _ {ii} \le 1$; furthermore, $h _ {ii} = 1 \iff (P _ {ii} = 1 \text{ and } P _ {ij} = P _ {ji} = 0\nobreakspace\forall j \ne i) \iff 𝑷s _ {i} = s _ {i} \iff s _ {i} \in \mathop{\mathrm{col}}\nolimits(𝑿)$, which forces $\widehat{Y} _ {i} = \sum _ {j=1}^{n} P _ {ij}Y _ {j} = Y _ {i}$ and $\widehat{e} _ {i} = Y _ {i} - \widehat{Y} _ {i} = 0$ identically for **every** $𝒀 \in ℝ^{n}$! (2) *Rigorous justification of Part 2*: If $𝑿$ includes an intercept, permute columns if needed so $X _ {i} = (1, X _ {2i}^{\prime})^{\prime}$ (at $k = 1$, $X _ {i} = 1$ gives $h _ {i i} = 1/n$ directly). For $k \ge 2$, define the nonsingular matrix $𝑪 := \bigl[\substack{1\cr 𝟎 _ {k-1}}\mkern4mu \substack{-\bar{X} _ {2}^{\prime}\cr 𝑰 _ {k-1}}\bigr] \in ℝ^{k \times k}$ ($\det 𝑪 = 1$), so $𝑿^{\ast} := 𝑿𝑪 = [𝟏 _ {n}\mkern5mu \widetilde{𝑿} _ {2}]$ has rows $(1, (X _ {2i} - \bar{X} _ {2})^{\prime})$ with $\mathop{\mathrm{rank}}\nolimits(\widetilde{𝑿} _ {2}) = k - 1$ (`Result (3.9 least squares with demeaned regressors)`) and preserves $𝑿^{\ast}(𝑿^{\ast\prime}𝑿^{\ast})^{-1}𝑿^{\ast\prime} = 𝑷$ identically (`Definition (3.11 projection and hat matrix)`). Because $𝟏 _ {n}^{\prime}\widetilde{𝑿} _ {2} = 𝟎 _ {k-1}^{\prime}$, $𝑿^{\ast\prime}𝑿^{\ast} = \mathop{\mathrm{diag}}\nolimits(n, \widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})$, yielding the exact Mahalanobis decomposition $h _ {ii} = \frac{1}{n} + (X _ {2i} - \bar{X} _ {2})^{\prime}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})^{-1}(X _ {2i} - \bar{X} _ {2}) \ge \frac{1}{n}$, with equality $h _ {i i} = 1/n$ if and only if $X _ {2i} = \bar{X} _ {2}$ (more generally, whenever $𝟏 _ {n} = 𝑿c \in \mathop{\mathrm{col}}\nolimits(𝑿)$, `Result (Schwarz Inequality B.12)` gives $1 = (X _ {i}^{\prime}c)^{2} \le (X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i})(c^{\prime}𝑿^{\prime}𝑿c) = n h _ {ii}$, so $h _ {ii} \ge 1/n$).

**Note.** After the wage illustration, Section 3.19 proves each item, ending with the trace calculation. Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1041-1045; proof lines 1063-1083; manuscript p. 82.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1329-L1358). Also: [`theorem_3_6_boundary`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1360-L1406)
