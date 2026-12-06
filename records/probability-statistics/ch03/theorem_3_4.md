[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.4

**Depends on:** Definition (3.18 F distribution), Definition (3.16 chi-square distribution), Theorem A.28

**Regime.** One $F _ {m,r}$ variable with $m$ fixed as $r\to\infty$.

**Delivers.** Pointwise convergence of the scaled F density to a chi-square density.

**Statement.**
**Theorem 3.4** Let $X \sim F _ {m, r}$. As $r \rightarrow \infty$, the density of $m X$ approaches that of $\chi _ {m}^{2}$.

**Referenced equations:**

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{r / 2}=\exp \left(\frac{x^{2}}{2}\right) . \qquad (3.5)
$$

**Proof.**
Applying change-of-variables to the density in Theorem 3.3, the density of $m F$ is

$$
    \frac{x^{m / 2-1} \Gamma\left(\frac{m+r}{2}\right)}{r^{m / 2} \Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)\left(1+\frac{x}{r}\right)^{(m+r) / 2}} . \qquad (3.7)
$$

Using Theorem A.28.6 with $n=r / 2$ and $x=m / 2$ we have

$$
    \lim _ {r \rightarrow \infty} \frac{\Gamma\left(\frac{m+r}{2}\right)}{r^{m / 2} \Gamma\left(\frac{r}{2}\right)}=2^{-m / 2}
$$

and similarly to (3.5) we have

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x}{r}\right)^{\left(\frac{m+r}{2}\right)}=\exp \left(\frac{x}{2}\right) .
$$

Together, (3.7) tends to

$$
    \frac{x^{m / 2-1} \exp \left(-\frac{x}{2}\right)}{2^{m / 2} \Gamma\left(\frac{m}{2}\right)}
$$

which is the $\chi _ {m}^{2}$ density.

**Note (printed slip).** The proof starts from “the density in Theorem 3.3”. Theorem 3.3 is the chi-square inverse moment; the density meant is the F density of equation (3.3).

**Note (addendum).** Mathematical completion: Fix $m \gt 0$ and evaluate the densities on $x \gt 0$ (since for $0 \lt m \lt 2$, $x^{m/2-1}$ diverges at $x = 0$). Writing $Y = m X$ for $X \sim F _ {m,r}$ (printed as $m F$), the linear transformation $x _ {F} = x/m$ with Jacobian ${1}/m$ (Theorem 2.4) applied to (3.3) yields $f _ {Y}(x \mid r) = \frac{1}{m}f(x/m \mid m, r)$, giving (3.7). Avoiding the proof's reuse of the symbol $x$ in part 6 of Theorem A.28, Stirling's Approximation (part 8 of Theorem A.28, as in Theorem 3.1) gives $\lim _ {y \to +\infty} \frac{\Gamma(y+a)}{\Gamma(y)y^{a}} = 1$ for real $y = r/2 \to +\infty$ and fixed $a = m/2$, so $\frac{\Gamma((m+r)/2)}{r^{m/2}\Gamma(r/2)} = 2^{-m/2}\frac{\Gamma(r/2 + m/2)}{\Gamma(r/2)(r/2)^{m/2}} \to 2^{-m/2}$, while for fixed $x \gt 0$, $(1 + x/r)^{(m+r)/2} = (1 + x/r)^{m/2}\exp(\frac{r}{2}\log(1 + x/r)) \to \exp(x/2) \gt 0$. By Dominated Convergence applied to $(f _ {\chi _ {m}^{2}} - f _ {mX}(\cdot \mid r)) _ {+} \le f _ {\chi _ {m}^{2}}$ (Theorem A.26; Bass (2024, Theorem 7.9); Scheffé (1947)), pointwise convergence $f _ {mX}(x \mid r) \to f _ {\chi _ {m}^{2}}(x)$ on $(0, \infty)$ implies $\int _ {0}^{\infty} \vert f _ {mX}(x \mid r) - f _ {\chi _ {m}^{2}}(x)\vert\thinspace dx \to 0$ and $mX \xrightarrow{d} \chi _ {m}^{2}$ as $r \to \infty$ (matching $mX = Q _ {1}/(Q _ {2}/r) \xrightarrow{d} Q _ {1} \sim \chi _ {m}^{2}$ since $Q _ {2}/r \xrightarrow{p} 1$, underpinning asymptotic Wald $\chi _ {m}^{2}$ tests).

**Note.** The power limit refers to (3.5) in the proof of Theorem 3.1. The F density is given in (3.3). Section 3.18 F Distribution. Source passage: Ch_03/Ch_03.md, lines 453-453; proof lines 711-735; manuscript p. 64.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Scheffé, Henry (1947): “A useful convergence theorem for probability distributions,” *The Annals of Mathematical Statistics*, 18, 434-438. · [DOI 10.1214/aoms/1177730390](https://doi.org/10.1214/aoms/1177730390)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L304-L389)
