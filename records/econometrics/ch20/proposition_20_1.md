[Econometrics: records](../README.md) / [`ch20`](README.md)

### Proposition 20.1

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Definition (20.27 NPIV integral equation and ill-posed inverse problem)

**Regime.** NPIV model Y = m(X) + e with E[e &#124; Z] = 0 and conditional density f(x &#124; z) of X given Z satisfying (20.37)

**Delivers.** necessary and sufficient condition (completeness of f(x &#124; z)) for nonparametric identification of m(x)

**Statement.**
**Proposition 20.1 Completeness**. $m(x)$ is identified if (and only if) the completeness condition holds: (20.38) for all $z$ implies $\delta(x)=0$.

**Referenced equations:**

$$
    \mu(z)=\int m(x) f(x \mid z) d x \qquad (20.37)
$$

**Proof.**
The function $m(x)$ is identified if it is the unique solution to (20.37). Equivalently, $m(x)$ is not identified if we can replace $m(x)$ in (20.37) with $m(x)+\delta(x)$ for some non-trivial function $\delta(x)$ yet the solution does not change. The latter occurs when

$$
    \int \delta(x) f(x \mid z) d x=0 \qquad (20.38)
$$

for all $z$. Equivalently, $m(x)$ is identified if (and only if) (20.38) holds only for the trivial function $\delta(x)=0$.

Newey and Powell (2003) defined this fundamental condition as **completeness**.

**Note (addendum).** Mathematical completion: No conditional Lebesgue density $f(x \mid z)$ is needed: fix a linear function class $ℳ \subseteq L^{1}(P _ {X})$ containing the true structural function $m$ (with $𝔼\vert Y\vert \lt \infty$), so $(Tg)(Z) := 𝔼[g(X) \mid Z] \in L^{1}(P _ {Z})$ is well-defined for every $g \in ℳ$. By $𝔼[e \mid Z] = 0$, another candidate $\widetilde{m} \in ℳ$ is observationally equivalent to $m$ under the conditional moment restriction $𝔼[Y - \widetilde{m}(X) \mid Z] = 0$ $P _ {Z}$-a.s. if and only if $\delta := \widetilde{m} - m \in ℳ$ (using that $ℳ$ is a vector space—if $ℳ$ is merely a nonlinear or shape-restricted subset, identification requires $𝔼[\delta(X) \mid Z] = 0\nobreakspace P _ {Z}\text{-a.s.} \implies \delta = 0\nobreakspace P _ {X}\text{-a.s.}$ for differences $\delta \in ℳ - ℳ$) satisfies $𝔼[\delta(X) \mid Z] = 0$ $P _ {Z}$-a.s.; thus $m$ is identified in $ℳ$ up to $P _ {X}$-null sets if and only if $\ker(T\vert _ {ℳ}) = \lbrace0\rbrace$ in $L^{1}(P _ {X})$ (Newey and Powell (2003, Theorem 2.1)), and if $ℳ \subseteq C(\mathop{\mathrm{supp}}\nolimits(P _ {X}))$, $P _ {X}$-a.s. equality upgrades automatically to pointwise equality everywhere on $\mathop{\mathrm{supp}}\nolimits(P _ {X})$! Note carefully that completeness depends on the function space $ℳ$: bounded completeness ($ℳ = L^{\infty}(P _ {X}){}$) is strictly weaker than $L^{2}$-completeness ($ℳ = L^{2}(P _ {X}){}$), which is weaker than $L^{1}$-completeness ($ℳ = L^{1}(P _ {X}){}$). Standard sufficient conditions for $L^{1}\text{/}L^{2}$-completeness include full-rank conditional exponential families $f(x \mid z) = h(x)c(z)\exp(\tau(z)^{\prime}t(x))$ where $t : \mathop{\mathrm{supp}}\nolimits(P _ {X}) \to ℝ^{d}$ is injective and $\tau(\mathop{\mathrm{supp}}\nolimits(P _ {Z}))$ contains an open ball in $ℝ^{d}$ (Newey and Powell (2003, Theorem 2.2)), or additive location-instrument models $X = g(Z) + u$ ($u \perp Z$ and $g(Z)$ has support $ℝ$) where the characteristic function $\varphi _ {u}(t) = 𝔼[e^{itu}]$ vanishes nowhere on $ℝ$ (such as Gaussian or Laplace $u$, in contrast to Uniform $u$ in `Example (20.27 uniform reduced form failing completeness)` where $\varphi _ {u}(t) = \frac{\sin t}{t}$ vanishes at $t \in \pi ℤ \setminus \lbrace0\rbrace$; Andrews (2017)).

**Note.** The equivalence proof and the definition of completeness (attributed to Newey and Powell, 2003) appear in the running text immediately preceding the proposition box, showing that $m(x) + \delta(x)$ solves (20.37) if and only if $\delta(x)$ satisfies the orthogonality condition (20.38) for all $z$. Section 20.27 NPIV Identification. Source passage: Ch_20/Ch_20.md, lines 968-968; proof lines 958-966; manuscript p. 733.

**Note (references).** (1) Andrews, Donald W. K. (2017), “Examples of $L^2$-complete and boundedly-complete distributions,” *Journal of Econometrics*, 199, 213-220. · [DOI 10.1016/j.jeconom.2017.05.011](https://doi.org/10.1016/j.jeconom.2017.05.011) (2) Newey, Whitney K. and James L. Powell (2003): “Instrumental variable estimation of nonparametric models,” *Econometrica*, 71, 1565-1578. · [DOI 10.1111/1468-0262.00459](https://doi.org/10.1111/1468-0262.00459)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L40-L58)
