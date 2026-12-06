[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.7

**Depends on:** Definition (20.17 cross-validation criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.7** Does rescaling $Y$ or $X$ (multiplying by a constant) affect the $\mathop{\mathrm{CV}}\nolimits(K)$ function? The $K$ which minimizes it?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the rescaling constants are **nonzero** ($Y _ {i}^{\ast} = c _ {Y}Y _ {i}$ with $c _ {Y} \ne 0$ and $X _ {i}^{\ast} = c _ {X}X _ {i}$ with $c _ {X} \ne 0$), every leave-one-out design matrix has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ ($h _ {Kii} \lt 1$ for all $i$ and candidate $K \in 𝒦 _ {n}$), and specify the basis family when rescaling $X$: for power polynomials $X _ {K}(x) = (1, x, \dots, x^{K-1})^{\prime}$ the span is automatically scale-equivariant, whereas for splines one must distinguish scaling the knots proportionally ($\tau _ {m}^{\ast} = c _ {X}\tau _ {m}$, preserving the subspace) from holding knots fixed in raw units.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1438-1438; manuscript p. 743.
