[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)

**Depends on:** Definition (A.3 matrix addition), Definition (A.4 matrix multiplication), Definition (A.22 vector norm and seminorm), Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)

**Regime.** Deterministic; conformable matrices A and B under an induced matrix norm &#124;&#124;.&#124;&#124;.

**Delivers.** Triangle inequality &#124;&#124;A + B&#124;&#124; <= &#124;&#124;A&#124;&#124; + &#124;&#124;B&#124;&#124; and sub-multiplicativity &#124;&#124;AB&#124;&#124; <= &#124;&#124;A&#124;&#124; &#124;&#124;B&#124;&#124; for induced matrix norms.

**Statement.**
To see that this is a norm we need to check that it satisfies the triangle inequality. Indeed

$$
    \Vert 𝑨+𝑩\Vert=\sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙+𝑩 𝒙\Vert \leq \sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙\Vert+\sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑩 𝒙\Vert=\Vert 𝑨\Vert+\Vert 𝑩\Vert .
$$

Let $𝑨$ and $𝑩$ be conformable and $\Vert 𝑨\Vert$ an induced matrix norm. Then using the property of consistent norms

$$
    \Vert{𝑨𝑩}\Vert=\sup _ {𝒙^{\prime} 𝒙=1}\Vert{𝑨𝑩𝒙}\Vert \leq \sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨\Vert\Vert 𝑩 𝒙\Vert=\Vert 𝑨\Vert\Vert 𝑩\Vert .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (verification of all three norm axioms and sub-multiplicativity under $\Vert 𝒙\Vert = 1$): Replacing the printed constraint $𝒙^{\prime}𝒙 = 1$ by the inducing unit sphere $\Vert 𝒙\Vert = 1$ (see addendum on `Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)`; Horn and Johnson (2012, Theorem 5.6.2)), let $𝑨, 𝑩 \in ℝ^{m \times k}$ and $𝑪 \in ℝ^{k \times n}$ (with compatible vector norms on $ℝ^{n}, ℝ^{k}, ℝ^{m}$): (1) *Homogeneity*: $\Vert c𝑨\Vert = \sup _ {\Vert 𝒙\Vert=1}\Vert c𝑨𝒙\Vert = \sup _ {\Vert 𝒙\Vert=1}\vert c\vert\thinspace\Vert{𝑨𝒙}\Vert = \vert c\vert\sup _ {\Vert 𝒙\Vert=1}\Vert{𝑨𝒙}\Vert = \vert c\vert\thinspace\Vert 𝑨\Vert$. (2) *Definiteness*: If $\Vert 𝑨\Vert = 0$, then for each standard basis vector $𝒆 _ {j} \in ℝ^{k}$ ($\Vert 𝒆 _ {j}\Vert \gt 0$), consistent norms give $0 \le \Vert 𝒂 _ {j}\Vert = \Vert{𝑨𝒆} _ {j}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒆 _ {j}\Vert = 0$, forcing $𝒂 _ {j} = 𝟎$ for every column $j = 1, \dots, k$ and hence $𝑨 = 𝟎$. (3) *Triangle inequality*: For every $\Vert 𝒙\Vert = 1$, $\Vert(𝑨 + 𝑩)𝒙\Vert \le \Vert{𝑨𝒙}\Vert + \Vert{𝑩𝒙}\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$; taking $\sup _ {\Vert 𝒙\Vert=1}$ yields $\Vert 𝑨 + 𝑩\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$. (4) *Sub-multiplicativity*: For every $𝒙 \in ℝ^{n}$ with $\Vert 𝒙\Vert = 1$, applying the consistent-norm bound twice gives $\Vert{𝑨𝑪𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert{𝑪𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑪\Vert\thinspace\Vert 𝒙\Vert = \Vert 𝑨\Vert\thinspace\Vert 𝑪\Vert$, and taking $\sup _ {\Vert 𝒙\Vert=1}$ gives $\Vert{𝑨𝑪}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑪\Vert$ (note also $\Vert 𝑰 _ {k}\Vert = 1$, whereas non-induced vector norms on matrices need not be sub-multiplicative: $\Vert 𝑴\Vert _ {\max} := \max _ {i,j}\vert m _ {ij}\vert$ fails sub-multiplicativity on $𝑬 = \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 1}\bigr]$, since $\Vert 𝑬^{2}\Vert _ {\max} = 2 \gt 1 = \Vert 𝑬\Vert _ {\max}^{2}$; Horn and Johnson (2012, Eq. (5.6.0.3))).

**Note.** Both displays write out the supremum bounds directly from the vector triangle inequality and consistent-norm property; as noted in Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms), both print $𝒙^{\prime}𝒙=1$ under $\sup$ in place of $\Vert 𝒙\Vert=1$. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1171-1175, 1179-1183; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3378-L3393)
