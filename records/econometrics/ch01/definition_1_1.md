[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition 1.1

**Depends on:** Definition (1.3 observation indices), Definition (1.5 identically distributed observations)

**Statement.**
**Definition 1.1** The variables $\left(Y _ {i}, X _ {i}\right)$ are a **sample** from the distribution $F$ if they are identically distributed with distribution $F$.

**Note (addendum).** Mathematical completion: Formally, for $n \ge 1$ and $k \ge 1$, measurable random vectors $W _ {i} = (Y _ {i}, X _ {i}) : (\Omega, ℱ, ℙ) \to (ℝ^{1+k}, ℬ(ℝ^{1+k}))$ ($i = 1, \dots, n$) satisfy `Definition 1.1` (`ProbabilityTheory.IdentDistrib` in `Mathlib`) if and only if every $W _ {i}$ has the same pushforward Borel probability measure $ℙ \circ W _ {i}^{-1} = \mu _ {F}$ on $ℝ^{1+k}$, equivalently $ℙ[Y _ {i} \le y, X _ {i} \le x] = F(y, x)$ for all $(y, x) \in ℝ \times ℝ^{k}$ and all $i \in \lbrace1, \dots, n\rbrace$ (equality on lower orthants $(-\infty, y] \times \prod _ {j=1}^{k}(-\infty, x _ {j}]$ uniquely determines $\mu _ {F}$ on $ℬ(ℝ^{1+k})$ because lower orthants form a $\pi$-system generating $ℬ(ℝ^{1+k}){}$). Note that `Definition 1.1` constrains only the single-observation marginal laws and leaves cross-observation dependence completely arbitrary: an i.i.d. sample (`Definition 1.2`), a strictly stationary time series, exchangeable draws without replacement from a finite population, and the completely degenerate sample $W _ {1} = \dots = W _ {n}$ $ℙ$-a.s. all satisfy `Definition 1.1`.

**Note.** Section 1.5 Standard Data Structures. Source passage: Ch_01/Ch_01.md, lines 105-105; manuscript p. 5.
