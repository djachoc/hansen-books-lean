[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.10

**Depends on:** Definition (19.14 undersmoothing bandwidth), Theorem 19.9

**Regime.** undersmoothing bandwidth n h^5 = o(1); inherited: Theorem 19.9, Definition (19.14 undersmoothing bandwidth)

**Delivers.** bias-free asymptotic normal limit sqrt(nh)(m-hat(x) - m(x)) ->\_d N(0, R_K sigma^2(x) / f(x)) for Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.10** Under the conditions of Theorem 19.9, and $n h^{5}=o(1)$,

$$
    \begin{aligned}
    & \sqrt{n h}\left(\widehat{m} _ {\mathrm{nw}}(x)-m(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) \cr
    & \sqrt{n h}\left(\widehat{m} _ {\mathrm{LL}}(x)-m(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof): Because $n h^{5} = o(1)$ implies $n h^{5} = O(1)$ (and $h = (n h^{5}/n)^{1/5} \to 0$), every hypothesis of `Theorem 19.9` holds, yielding $Z _ {n} := \sqrt{nh}(\widehat{m}(x) - m(x) - h^{2}B(x)) \xrightarrow{d} Z \sim \mathrm{N}(0, R _ {K}\sigma^{2}(x)/f(x))$ for $(\widehat{m}, B) \in \lbrace(\widehat{m} _ {\mathrm{nw}}, B _ {\mathrm{nw}}), (\widehat{m} _ {\mathrm{LL}}, B _ {\mathrm{LL}})\rbrace$ (note that variance normalization `Definition 19.2` is not even needed here, since any finite $\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du$ merely multiplies $B(x)$ by $\kappa _ {2}(K){}$). Under the hypotheses of `Theorem 19.9`, $f(x) \gt 0$ and $m', m'', f'$ exist at $x$, so $\vert B(x)\vert \lt \infty$; therefore $n h^{5} \to 0$ implies $\vert\sqrt{nh}\thinspace h^{2}B(x)\vert = \vert B(x)\vert(n h^{5})^{1/2} \to 0$. Applying Slutsky's theorem (`Theorem 6.7` on $(Z _ {n}, \sqrt{nh}\thinspace h^{2}B(x)) \xrightarrow{d} (Z, 0)$ under addition) gives $\sqrt{nh}(\widehat{m}(x) - m(x)) = Z _ {n} + \sqrt{nh}\thinspace h^{2}B(x) \xrightarrow{d} \mathrm{N}(0, R _ {K}\sigma^{2}(x)/f(x))$.

**Note.** Section 19.14 Undersmoothing. Source passage: Ch_19/Ch_19.md, lines 599-606; manuscript p. 689.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/NormalLimits.lean#L276-L324)
