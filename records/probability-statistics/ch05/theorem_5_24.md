[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.24

**Depends on:** Definition 5.2, Theorem 5.20, Theorem 5.18

**Regime.** Independent normal numerator and denominator, as stated. The proof uses standard normals. No additional moment condition is stated.

**Delivers.** Cauchy distribution for the ratio under the standard-normal specification used in the proof.

**Statement.**
**Theorem 5.24** If $T=Z _ {1} / Z _ {2}$ where $Z _ {1}$ and $Z _ {2}$ are independent normal random variables, then $T \sim$ Cauchy.

**Proof.**
The result for the Cauchy distribution follows from Theorem 5.20 because the Cauchy is the special case of the $t$ with $r=1$, and the distributions of $Z _ {1} / Z _ {2}$ and $Z _ {1} /\left\vert Z _ {2}\right\vert$ are the same by symmetry.

**Note (addendum).** The statement says “independent normal random variables”. The argument given for it applies Theorem 5.20 with $r=1$, which needs $Z _ {1} \sim \mathrm{N}(0,1)$ and $Z _ {2}^{2} \sim \chi _ {1}^{2}$, that is $Z _ {2} \sim \mathrm{N}(0,1)$. Read “independent standard normal random variables”. If a mean is not zero the ratio is not Cauchy, and with zero means but different variances it is a Cauchy variable multiplied by the ratio of the standard deviations.

**Note (addendum).** Mathematical completion: Requires $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$ to be independent *standard* normal random variables (more generally, independent $\mathrm{N}(0, \sigma^{2})$ variables with equal scale ${\sigma \gt 0}$, since $(\sigma Z _ {1})/(\sigma Z _ {2}) = Z _ {1}/Z _ {2}$, whereas unequal scales $\sigma _ {1} \ne \sigma _ {2}$ yield $(\sigma _ {1}/\sigma _ {2})\thinspace\mathrm{Cauchy}$ and nonzero means yield a noncentral ratio distribution). For independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$, continuity gives $ℙ(Z _ {2} = 0) = 0$, so $Z _ {1}/Z _ {2}$ and $Z _ {1}/\vert Z _ {2}\vert$ are almost surely well-defined. To supply the exact symmetry proof that $Z _ {1}/Z _ {2} \stackrel{d}{=} Z _ {1}/\vert Z _ {2}\vert$: for every $x \in ℝ$, decomposing over $\lbrace Z _ {2} \gt 0\rbrace$ and $\lbrace Z _ {2} \lt 0\rbrace$ and using $Z _ {1} \perp Z _ {2}$ together with $-Z _ {1} \stackrel{d}{=} Z _ {1}$ (`Result (5.2 standard normal symmetry)`) yields $ℙ(Z _ {1}/Z _ {2} \le x)$ ${} = ℙ(Z _ {1}/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \gt 0) + ℙ((-Z _ {1})/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \lt 0)$ ${} = ℙ(Z _ {1}/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \gt 0) + ℙ(Z _ {1}/\vert Z _ {2}\vert \le x,\thinspace Z _ {2} \lt 0)$ ${} = ℙ(Z _ {1}/\vert Z _ {2}\vert \le x)$. Since $Q := Z _ {2}^{2} \sim \chi _ {1}^{2}$ (`Theorem 5.18` at $r = 1$) is independent of $Z _ {1}$ and $\sqrt{Q/1} = \vert Z _ {2}\vert$, `Theorem 5.20` at $r = 1$ gives $Z _ {1}/\vert Z _ {2}\vert \sim t _ {1}$, whose density (3.1) simplifies via items 4 and 5 of `Theorem A.28` ($\Gamma(1) = 1$, $\Gamma(1/2) = \sqrt{\pi}$) to $\frac{1}{\pi(1 + x^{2})}$, the standard Cauchy density (`Definition (3.13 Cauchy distribution)`).

**Note.** The paragraph immediately after the theorem uses the one-degree-of-freedom t distribution and symmetry. The standard Cauchy density appears in Section 3.13. Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 317-317; proof lines 320-320; manuscript p. 119.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L269-L340)
