[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.9 reciprocal normal limit)

**Depends on:** Theorem 8.6

**Statement.**
For example, consider the function $h(u)=u^{-1}$. It is discontinuous at $u=0$. But if the limit distribution equals zero with probability zero (as is the case with the CLT), then $h(u)$ satisfies the conditions of Theorem 8.6. Thus if $Z _ {n} \xrightarrow[d]{ } Z \sim \mathrm{\nobreakspace N}(0,1)$ then $Z _ {n}^{-1} \xrightarrow[d]{ } Z^{-1}$.

**Note (addendum).** Mathematical completion: Because `Theorem 8.6` requires a total Borel-measurable map $h : ℝ \to ℝ$, formally set $h(u) = u^{-1}$ for $u \ne 0$ and $h(0) = 0$ (matching `Mathlib`'s division-by-zero convention on the finite-sample event $\lbrace Z _ n = 0\rbrace$, which satisfies $\limsup _ {n \to \infty}ℙ(Z _ n = 0) \le ℙ(Z = 0) = 0$ by the Portmanteau closed-set bound in van der Vaart (1998, Lemma 2.2)). Then $D _ h = \lbrace0\rbrace$ has $ℙ(Z \in D _ h) = 0$ for $Z \sim \mathrm{N}(0, 1)$, so $h(Z _ n) \xrightarrow{d} Z^{-1}$ by `Theorem 8.6` (note that in the CLT, $ℙ(\mathrm{N}(0, \sigma^2) = 0) = 0$ requires non-degenerate variance $\sigma^2 \gt 0$; also $Z^{-1}$ has infinite first moment $𝔼\vert Z^{-1}\vert = \infty$, illustrating that `Theorem 8.6` requires no finite moments of $h(Z){}$).

**Note.** Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 214-214; manuscript p. 171.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
