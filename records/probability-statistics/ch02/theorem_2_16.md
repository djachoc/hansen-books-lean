[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.16

**Depends on:** Definition (2.20 symmetric distribution), Definition (2.20 odd function), Definition 2.12

**Regime.** Density symmetric about zero, odd function g with finite absolute integral on the positive half-line.

**Delivers.** Zero expectation for the odd function.

**Statement.**
**Theorem 2.16** If $f(x)$ is symmetric about zero, $g(x)$ is odd, and $\int _ {0}^{\infty}\vert g(x)\vert f(x) d x\lt\infty$, then $𝔼[g(X)]=0$.

**Proof.**
To see this let $g(x)$ be an odd function and without loss of generality assume $𝔼[X]=0$. Then making a change-of-variables $x=-t$

$$
    \int _ {-\infty}^{0} g(x) f(x) d x=\int _ {0}^{\infty} g(-t) f(-t) d t=-\int _ {0}^{\infty} g(t) f(t) d t
$$

where the second equality uses the assumptions that $g(x)$ is odd and $f(x)$ is symmetric about zero. Then

$$
    𝔼[g(X)]=\int _ {0}^{\infty} g(x) f(x) d x+\int _ {-\infty}^{0} g(x) f(x) d x=\int _ {0}^{\infty} g(x) f(x) d x-\int _ {0}^{\infty} g(t) f(t) d t=0 .
$$

**Note (addendum).** Mathematical completion: (1) Assume $g : ℝ \to ℝ$ is Borel measurable (and $f(x) = f(-x)$ $\lambda$-a.e.). (2) The opening sentence of the printed proof writes 'without loss of generality assume $𝔼[X] = 0$', which is invalid because Theorem 2.16 imposes *no* moment condition on $X$ (for instance, Theorem 2.18 applies Theorem 2.16 with $g(x) = \sin(tx)$ to arbitrary symmetric distributions such as Cauchy, for which $𝔼[X]$ does not exist!); fortunately, $𝔼[X] = 0$ is never used in the proof and should simply be omitted. (3) Note why the half-line integrability hypothesis $\int _ {0}^{\infty}\vert g(x)\vert f(x)\thinspace dx \lt \infty$ suffices for full integrability $𝔼\vert g(X)\vert \lt \infty$: $g(0) = -g(0) \implies g(0) = 0$, and substituting $x = -t$ gives $\int _ {-\infty}^{0}\vert g(x)\vert f(x)\thinspace dx = \int _ {0}^{\infty}\vert g(-t)\vert f(-t)\thinspace dt = \int _ {0}^{\infty}\vert g(t)\vert f(t)\thinspace dt \lt \infty$, so $𝔼\vert g(X)\vert = 2\int _ {0}^{\infty}\vert g(x)\vert f(x)\thinspace dx \lt \infty$, justifying splitting $𝔼[g(X)]$ into $\int _ {0}^{\infty} + \int _ {-\infty}^{0}$ (Bass (2024, Theorem 7.4)). (4) More generally, for *any* distribution symmetric about ${0}$ ($-X \stackrel{d}{=} X$, without requiring a density), if Borel $g$ is odd and $𝔼[\vert g(X)\vert\mathbb{1} _ {\lbrace X \gt 0\rbrace}] \lt \infty$, then $𝔼\vert g(X)\vert = 2𝔼[\vert g(X)\vert\mathbb{1} _ {\lbrace X \gt 0\rbrace}] \lt \infty$ and $𝔼[g(X)] = 𝔼[g(-X)] = -𝔼[g(X)] \implies 𝔼[g(X)] = 0$.

**Note.** The change of variables and cancellation appear immediately before the theorem. Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 1037-1037; proof lines 1025-1035; manuscript p. 46.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L278-L290)
