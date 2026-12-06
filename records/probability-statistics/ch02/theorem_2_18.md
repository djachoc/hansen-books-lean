[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.18

**Depends on:** Definition 2.22, Theorem 2.16, Definition (2.20 symmetric distribution)

**Regime.** Distribution symmetric about zero. No moment condition.

**Delivers.** A real characteristic function expressed as an expected cosine.

**Statement.**
**Theorem 2.18** If $X$ is symmetrically distributed about 0 its characteristic function equals $C(t)=𝔼[\cos (t X)]$.

**Proof.**
Since $\exp (i u)=\cos (u)+i \sin (u)$ is bounded, the characteristic function exists for all random variables.

If $X$ is symmetrically distributed about zero then since the sine function is odd and bounded, $𝔼[\sin (X)]=0$. It follows that for symmetrically distributed random variables the characteristic function can be written in terms of the cosine function only.

**Note (addendum).** Mathematical completion: Two points complete the printed proof: (1) The proof writes $𝔼[\sin(X)] = 0$ (which is only $t = 1$); for arbitrary $t \in ℝ$, apply oddness to $g _ {t}(x) := \sin(tx)$, which satisfies $g _ {t}(-x) = -\sin(tx) = -g _ {t}(x)$ and $\vert g _ {t}(x)\vert \le 1$. (2) Although Theorem 2.18 depends on Theorem 2.16 (which was stated for distributions with a density $f$), symmetry about ${0}$ in general means $-X \stackrel{d}{=} X$ (`Definition (2.20 symmetric distribution)`), including discrete, singular, and mixed distributions without densities; directly from $-X \stackrel{d}{=} X$ and boundedness $\vert\sin(tX)\vert \le 1$, $𝔼[\sin(tX)] = 𝔼[\sin(-tX)] = -𝔼[\sin(tX)] \implies 𝔼[\sin(tX)] = 0$ for all $t \in ℝ$, giving $C(t) = 𝔼[\cos(tX)] + i\cdot 0 = 𝔼[\cos(tX)] \in [-1, 1]$. Conversely, if $C _ {X}(t) \in ℝ$ for all $t \in ℝ$, then $C _ {-X}(t) = C _ {X}(-t) = \overline{C _ {X}(t)} = C _ {X}(t)$, so $-X \stackrel{d}{=} X$ by characteristic-function uniqueness (Bass (2024, Corollary 21.40) and Davidson (1994, Theorem 11.12)).

**Note.** The two preceding paragraphs use the complex exponential identity and the oddness and boundedness of the sine function. Section 2.25 Characteristic Function. Source passage: Ch_02/Ch_02.md, lines 1342-1342; proof lines 1338-1340; manuscript p. 51.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L124-L163)
