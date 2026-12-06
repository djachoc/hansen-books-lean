[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.24

**Depends on:** Definition 4.19

**Regime.** Continuous random vector with density, one-to-one transformation and differentiable inverse, no moment condition.

**Delivers.** Density of the transformed vector from the absolute Jacobian determinant.

**Statement.**
**Theorem 4.24** Suppose $X$ has PDF $f _ {X}(x), g(x)$ is one-to-one, and $h(y)=g^{-1}(y)$ is differentiable. Then $Y=g(X)$ has density

$$
    f _ {Y}(y)=f _ {X}(h(y)) J(y)
$$

where

$$
    J(y)=\left\vert\mathop{\mathrm{det}}\nolimits\left(\frac{\partial}{\partial y^{\prime}} h(y)\right)\right\vert
$$

is the Jacobian of the transformation.

**Proof.** Not proved in source.

**Note (addendum).** The section introduces a map from m dimensions to q dimensions, while the displayed determinant requires m = q. A one-to-one embedding into a higher-dimensional space can give a transformed law supported on a lower-dimensional set, with no density in the larger space.

**Note (addendum).** Mathematical completion (exact $C^{1}$-diffeomorphism hypotheses and omitted proof): Complementing the dimension requirement $q = m$ (multivariate generalization of `Theorem 2.4`), let $X \in ℝ^{m}$ have Lebesgue density $f _ {X} \in L^{1}(ℝ^{m})$, let $U, V \subseteq ℝ^{m}$ be open subsets such that $ℙ[X \in U] = \int _ {U} f _ {X}(x)\thinspace dx = 1$, and assume $g : U \to V$ is a $C^{1}$-diffeomorphism—equivalently, by the Inverse Function Theorem (Rudin (1976, Theorem 9.24); Magnus and Neudecker (2019, Theorem 7.15) applied to $f(x; y) := g(x) - y$), $g : U \to V$ is bijective, $g \in C^{1}(U)$, and $\det\left(\frac{\partial}{\partial x^{\prime}}g(x)\right) \ne 0$ for all $x \in U$, which guarantees $h := g^{-1} \in C^{1}(V)$ with $\frac{\partial}{\partial y^{\prime}}h(y) = \left(\frac{\partial}{\partial x^{\prime}}g(h(y))\right)^{-1}$ and $J(y) = \left\vert\det\left(\frac{\partial}{\partial y^{\prime}}h(y)\right)\right\vert = \left\vert\det\left(\frac{\partial}{\partial x^{\prime}}g(h(y))\right)\right\vert^{-1} \gt 0$ on $V$. Then $Y = g(X)$ has density $f _ {Y}(y) = f _ {X}(h(y))J(y)\mathbb{1} _ {V}(y)$ on $ℝ^{m}$ (vanishing outside $V$; if $g$ is a $C^{1}$-diffeomorphism only after excising a closed $\lambda _ {m}$-null set $N$, replace $U$ by $U \setminus N$ since $ℙ[X \in N] = 0$). *Self-contained proof*: For every Borel set $B \in ℬ(ℝ^{m})$, $ℙ[X \notin U] = 0$ and bijectivity of $g : U \to V$ give $ℙ[Y \in B] = ℙ[X \in U,\thinspace g(X) \in B] = ℙ[X \in h(B \cap V)] = \int _ {h(B \cap V)} f _ {X}(x)\thinspace dx$; applying the multivariate Lebesgue change-of-variables theorem (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` in `Mathlib`; Rudin (1987, Theorem 7.26), Davidson (1994, Theorem 8.18)) to the $C^{1}$-diffeomorphism $h : V \to U$ on the Borel set $B \cap V$ yields $\int _ {h(B \cap V)} f _ {X}(x)\thinspace dx = \int _ {B \cap V} f _ {X}(h(y))\left\vert\det\left(\frac{\partial}{\partial y^{\prime}}h(y)\right)\right\vert dy = \int _ {B} f _ {X}(h(y))J(y)\mathbb{1} _ {V}(y)\thinspace dy$, establishing $f _ {Y}$ (more generally, if $U = \bigsqcup _ {k} U _ {k} \cup N$ with $\lambda _ {m}(N) = 0$ and $g\vert _ {U _ {k}} : U _ {k} \to V _ {k}$ a $C^{1}$-diffeomorphism with inverse $h _ {k}$, countable additivity yields $f _ {Y}(y) = \sum _ {k} f _ {X}(h _ {k}(y))\left\vert\det\left(\frac{\partial}{\partial y^{\prime}}h _ {k}(y)\right)\right\vert\mathbb{1} _ {V _ {k}}(y){}$).

**Note.** The derivative matrix is written out immediately after the statement in Section 4.22. Section 4.22 Multivariate Transformations. Source passage: Ch_04/Ch_04.md, lines 1299-1311; manuscript p. 104.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X) (4) Rudin, Walter (1987): *Real and Complex Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054234-1](https://openlibrary.org/isbn/0070542341)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L202-L246). Also: [`theorem_4_24`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L157-L200)
