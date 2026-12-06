[Econometrics: records](../README.md) / [`ch20`](../ch20.md) / part 2 of 6

### Theorem 20.1

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.5 spline regression model and sieve basis), Definition (20.8 best uniform approximation error)

**Regime.** deterministic; compact set S, m^{(alpha)}(x) uniformly continuous on S (alpha >= 0), polynomial basis or uniform-knot spline basis of order s >= alpha (or alpha = 2 with linear spline basis); K -> infinity

**Delivers.** sup-norm approximation rate delta_K^* <= o(K^{-alpha}), and delta_K^* <= O(K^{-2}) for linear splines when m^{(2)} is uniformly continuous

**Statement.**
**Theorem 20.1** If for some $\alpha \geq 0, m^{(\alpha)}(x)$ is uniformly continuous on a compact set $S$ and $X _ {K}(x)$ is either a polynomial basis or a spline basis (with uniform knot spacing) of order $s \geq \alpha$, then as $K \rightarrow \infty$

$$
    \delta _ {K}^{\ast} \leq o\left(K^{-\alpha}\right) . \qquad (20.11)
$$

Furthermore, if $m^{(2)}(x)$ is uniformly continuous on $S$ and $X _ {K}(x)$ is a linear spline basis, then $\delta _ {K}^{\ast} \leq O\left(K^{-2}\right)$.

**Proof.** Not proved in source. The book says: "For a proof for the polynomial case see Theorem 4.3 of Lorentz (1986) or Theorem 3.12 of Schumaker (2007) plus his equations (2.119) and (2.121). For the spline case see Theorem 6.27 of Schumaker (2007) plus his equations (2.119) and (2.121). For the linear spline case see Theorem 6.15 of Schumaker, equation (6.28)."

**Note (addendum).** Mathematical completion (omitted proof of Jackson-spline approximation rates): Implicitly assumes $S = [a, b]$ ($-\infty \lt a \lt b \lt \infty$) is a compact connected interval, $\alpha \in ℤ _ {\ge 0}$ is the integer order of continuous derivatives $m \in C^{\alpha}([a, b])$, and "spline of order $s$" means piecewise polynomial degree $s$ (matching $s = 1$ for linear splines; Schumaker (2007) calls degree $s$ order $s + 1$). Note that $O(K^{-2})$ in the $s = 1, \alpha = 2$ case is sharp: on $[0, 1]$ with $m(x) = x^{2}$ and $K - 1$ uniform knot intervals of width $h = (K - 1)^{-1}$, Chebyshev equioscillation on each knot interval gives $\delta _ {K}^{\ast} = \frac{1}{8}(K - 1)^{-2}$ (attained by the knot interpolant shifted down by $h^{2}/8$), which is $O(K^{-2})$ and not $o(K^{-2})$. Proof of the three claims: (1) *Linear splines (*$s = 1, \alpha = 2$): With uniform knots $t _ {k} = a + k h$ ($k = 0, \dots, K - 1$, $h = (b - a)/(K - 1)$ for $K \ge 2$), let $L _ {K}$ interpolate $m$ at $t _ {0}, \dots, t _ {K-1}$; for $x = (1 - \lambda)t _ {k-1} + \lambda t _ {k}$ ($\lambda \in [0, 1]$), Taylor's theorem gives $m(t _ {k-1}) = m(x) - \lambda hm^{\prime}(x) + \frac{1}{2}\lambda^{2}h^{2}m^{\prime\prime}(\xi _ {1})$ and $m(t _ {k}) = m(x) + (1 - \lambda)hm^{\prime}(x) + \frac{1}{2}(1 - \lambda)^{2}h^{2}m^{\prime\prime}(\xi _ {2})$, hence $\vert L _ {K}(x) - m(x)\vert = \frac{1}{2}\lambda(1 - \lambda)h^{2}\vert\lambda m^{\prime\prime}(\xi _ {1}) + (1 - \lambda)m^{\prime\prime}(\xi _ {2})\vert \le \frac{1}{8}\Vert m^{\prime\prime}\Vert _ {\infty}h^{2} = O(K^{-2})$ (Schumaker (2007, Theorem 6.15)). (2) *Polynomials (*${\alpha \ge 0}$): Affine-map $[a, b]$ to $[-1, 1]$ via $\tilde{m}(u) = m(\frac{a+b}{2} + \frac{b-a}{2}u)$ and set $g(\theta) := \tilde{m}(\cos\theta)$, an even ${2\pi}$-periodic function. For $\alpha = 0$, convolving $g$ with Jackson's nonnegative $\text{degree-}(K-1)$ trigonometric kernel $J _ {q}(\theta) = c _ {q}(\frac{\sin(q\theta/2)}{\sin(\theta/2)})^{4}$ ($q = \lfloor(K-1)/2\rfloor + 1$, $\int _ {-\pi}^{\pi}J _ {q}(\theta)\thinspace d\theta = 1$, $\int _ {-\pi}^{\pi}\vert\theta\vert J _ {q}(\theta)\thinspace d\theta \lesssim K^{-1}$) produces an even trigonometric polynomial $\sum _ {j=0}^{K-1}c _ {j}\cos(j\theta) = P _ {K}(\cos\theta)$ satisfying $\Vert\tilde{m} - P _ {K}\Vert _ {\infty} \le C _ {0}\omega(\tilde{m}; K^{-1}) \to 0$ by uniform continuity of $\tilde{m}$ (Lorentz (1986, Theorem 4.3); Schumaker (2007, Theorem 3.12)). By induction on ${\alpha \ge 1}$, pick $\text{degree-}(K-2)$ polynomial $Q _ {K-1}$ with $\Vert\tilde{m}^{\prime} - Q _ {K-1}\Vert _ {\infty} \le C _ {\alpha-1}K^{-(\alpha-1)}\omega(\tilde{m}^{(\alpha)}; K^{-1})$ and set $R _ {K}(u) := \tilde{m}(-1) + \int _ {-1}^{u}Q _ {K-1}(t)\thinspace dt$; then $\tilde{m} - R _ {K} \in C^{1}([-1, 1])$ has $\Vert(\tilde{m} - R _ {K})^{\prime}\Vert _ {\infty} = \Vert\tilde{m}^{\prime} - Q _ {K-1}\Vert _ {\infty}$, so the $\alpha = 0$ Jackson bound applied to $\tilde{m} - R _ {K}$ using $\omega(f; t) \le t\Vert f^{\prime}\Vert _ {\infty}$ yields $\delta _ {K}^{\ast}(m) = \delta _ {K}^{\ast}(\tilde{m}) \le \delta _ {K}^{\ast}(\tilde{m} - R _ {K}) \le C _ {0}K^{-1}\Vert\tilde{m}^{\prime} - Q _ {K-1}\Vert _ {\infty} \le C _ {\alpha}K^{-\alpha}\omega(m^{(\alpha)}; (b - a)/K) = o(K^{-\alpha})$ because $\omega(m^{(\alpha)}; h) \to 0$ as $h \to 0$. (3) *Degree-*$s$ *uniform-knot splines (*$s \ge \alpha$): On uniform mesh $h \asymp K^{-1}$, the local de Boor-Fix quasi-interpolant $Q _ {K}m(x) = \sum _ {j=1}^{K}\lambda _ {j}(m)B _ {j,s+1}(x)$ reproduces all polynomials of degree $\le s$ (hence degree $\le \alpha$) and satisfies $\vert\lambda _ {j}(m)\vert \le C _ {s}\Vert m\Vert _ {L^{\infty}(I _ {j})}$ on each $(s+1)$-interval B-spline support $I _ {j}$ of length $\vert I _ {j}\vert \le (s + 1)h$; subtracting the local Taylor polynomial $T _ {x _ {j},\alpha}m$ of degree $\alpha$ on $I _ {j}$ gives $\vert m(x) - Q _ {K}m(x)\vert$ ${} = \vert(m - T _ {x _ {j},\alpha}m)(x) - Q _ {K}(m - T _ {x _ {j},\alpha}m)(x)\vert$ ${} \le (1 + C _ {s})\Vert m - T _ {x _ {j},\alpha}m\Vert _ {L^{\infty}(I _ {j})}$ ${} \le \frac{(1+C _ {s})(s+1)^{\alpha}}{\alpha!}h^{\alpha}\omega(m^{(\alpha)}; (s+1)h)$ ${} = o(K^{-\alpha})$ (Schumaker (2007, Theorem 6.27)). For fractional Hölder classes $\Lambda^{p}([a, b]^{d})$ ($p \gt 0$), $\omega$ decays as $h^{p - \lfloor p\rfloor}$, replacing $o(K^{-\alpha})$ by $O(K^{-p/d})$ (Lorentz (1966); Newey (1997, Section 2)).

**Note.** Jackson-type uniform approximation rate for polynomials and uniform-knot splines. Subsequent discussion notes that splines of order $s$ simultaneously approximate derivatives $m^{(q)}(x)$ for $q \lt \alpha$ (Schumaker, 2007). Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 311-317; manuscript p. 716.

**Note (references).** (1) Lorentz, George G. (1966): *Approximation of Functions*, Holt, Rinehart and Winston. · No DOI, ISBN or JSTOR identifier found. (2) Lorentz, George G. (1986): *Approximation of Functions*, Second Edition, Chelsea. · [ISBN 0-8284-0322-8](https://openlibrary.org/books/OL2558418M/Approximation_of_functions) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (4) Schumaker, Larry L. (2007): *Spline Functions: Basic Theory*, Third Edition, Cambridge University Press. · [DOI 10.1017/cbo9780511618994](https://doi.org/10.1017/cbo9780511618994)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesApproximationRates.lean#L11-L27)

---

### Definition 20.1

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
**Definition 20.1** The **projection approximation error** is

$$
    r _ {K}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K} \qquad (20.12)
$$

where the coefficient $\beta _ {K}$ is the projection coefficient (20.3). The realized projection approximation error is $r _ {K}=r _ {K}(X)$. The expected squared projection error is

$$
    \delta _ {K}^{2}=𝔼\left[r _ {K}^{2}\right] . \qquad (20.13)
$$

**Referenced equations:**

$$
    \beta _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} Y\right]=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} m(X)\right] . \qquad (20.3)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\delta _ {K} = (𝔼[r _ {K}(X)^{2}])^{1/2}$ requires $m \in L^{2}(P _ {X})$ ($𝔼[m(X)^{2}] \lt \infty$), $𝔼\Vert X _ {K}\Vert _ {2}^{2} \lt \infty$, and $𝑸 _ {K} \gt 0$ (though as the $L^{2}(P _ {X})$ Hilbert-space distance $\delta _ {K} = \inf _ {\beta \in ℝ^{K}}(𝔼[(m(X) - X _ {K}^{\prime}\beta)^{2}])^{1/2}$, $\delta _ {K}$ remains uniquely defined even if $𝑸 _ {K}$ is singular, and equals $(𝔼[m(X)^{2}] - \beta _ {K}^{\prime}𝑸 _ {K}\beta _ {K})^{1/2}$ by Pythagoras's theorem in `Result (2.18 projection error orthogonality)`). Notice that in (20.12) the integral runs over the support $S := \mathop{\mathrm{supp}}\nolimits(P _ {X})$ so $\int _ {S} dF(x) = ℙ[X \in S] = 1$, and unlike $\delta _ {K}^{\ast}$, $\delta _ {K}$ can remain finite and decay as $K \to \infty$ on unbounded support $S = ℝ$ via weighted $L^{2}(P _ {X})$ bases (such as Hermite polynomials under Gaussian tails).

**Note.** Defines the projection approximation error function $r _ K(x) = m(x) - X _ K(x)^{\prime} \beta _ K$ in (20.12), the realized error $r _ K = r _ K(X)$, and the expected squared projection error $\delta _ K^2 = 𝔼[r _ K^2]$ in (20.13). Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 329-339; manuscript p. 716.

---

### Theorem 20.2

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.5 spline regression model and sieve basis), Definition (20.8 best uniform approximation error), Theorem 20.1, Definition 20.1

**Regime.** X has compact support S; m^{(alpha)}(x) uniformly continuous on S (alpha >= 0); polynomial basis or spline basis of order s >= alpha (implicitly uniform knot spacing as in Theorem 20.1), or alpha = 2 with linear spline basis; K -> infinity

**Delivers.** L2 projection error bound delta_K <= delta_K^* <= o(K^{-alpha}), and delta_K <= O(K^{-2}) for linear splines when m^{(2)} is uniformly continuous

**Statement.**
**Theorem 20.2** If $X$ has compact support $S$, for some ${\alpha \geq 0}$ $m^{(\alpha)}(x)$ is uniformly continuous on $S$, and $X _ {K}(x)$ is either a polynomial basis or a spline basis of order $s \geq \alpha$, then as $K \rightarrow \infty$

$$
    \delta _ {K} \leq \delta _ {K}^{\ast} \leq o\left(K^{-\alpha}\right) .
$$

Furthermore, if $m^{(2)}(x)$ is uniformly continuous on $S$ and $X _ {K}(x)$ is a linear spline basis, then $\delta _ {K} \leq O\left(K^{-2}\right)$.

**Proof.**
Assuming that $X$ has compact support $S$ the expected squared projection error satisfies

$$
    \begin{aligned}
    \delta _ {K} & =\left(\int _ {S}\left(m(x)-X _ {K}(x)^{\prime} \beta _ {K}\right)^{2} d F(x)\right)^{1 / 2} \cr
    & \leq\left(\int _ {S}\left(m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}\right)^{2} d F(x)\right)^{1 / 2} \cr
    & \leq\left(\int _ {S} \delta _ {K}^{\ast 2} d F(x)\right)^{1 / 2} \cr
    & =\delta _ {K}^{\ast} .
    \end{aligned}
    \qquad (20.14)
$$

The first inequality holds because the projection coefficient $\beta _ {K}$ minimizes the expected squared projection error (see Section 2.25). The second inequality is the definition of $\delta _ {K}^{\ast}$. Combined with Theorem 20.1 we have established the following result.

**Note (addendum).** Mathematical completion: Implicitly inherits from `Theorem 20.1` that $S = [a, b]$ ($-\infty \lt a \lt b \lt \infty$) is a compact connected interval with $ℙ[X \in S] = 1$, $𝑸 _ {K} = 𝔼[X _ {K}X _ {K}^{\prime}] \gt 0$ so $\beta _ {K}$ in (20.3) is unique, and—for splines of degree $s$—that the $K - s - 1$ interior knots are uniformly spaced (or quasi-uniform, $\max _ {k}(\tau _ {k+1} - \tau _ {k}) = O(K^{-1}){}$), an assumption stated in `Theorem 20.1` and omitted in `Theorem 20.2` (without $\max _ {k}(\tau _ {k+1} - \tau _ {k}) \to 0$, e.g., if all knots lie in $[a, (a+b)/2]$ while $m(x) = (x - \frac{a+b}{2}) _ {+}^{s+1}$ and $X \sim U[a, b]$, $\delta _ {K}$ stays bounded away from ${0}$ for all $K$). In the proof's first inequality $\delta _ {K}^{2} \le \int _ {S}(m(x) - X _ {K}(x)^{\prime}\beta _ {K}^{\ast})^{2}\thinspace dF(x)$, $L^{2}(P _ {X})$ optimality follows algebraically from $m(X) - X _ {K}^{\prime}\beta _ {K}^{\ast} = r _ {K}(X) + X _ {K}^{\prime}(\beta _ {K} - \beta _ {K}^{\ast})$ and $𝔼[X _ {K}r _ {K}(X)] = 0$: taking expectations gives $𝔼[(m(X) - X _ {K}^{\prime}\beta _ {K}^{\ast})^{2}] = \delta _ {K}^{2} + (\beta _ {K} - \beta _ {K}^{\ast})^{\prime}𝑸 _ {K}(\beta _ {K} - \beta _ {K}^{\ast}) \ge \delta _ {K}^{2}$ (`Result (2.18 projection error orthogonality)`), while the second inequality uses $\int _ {S} dF(x) = 1$ to bound $\int _ {S}(m(x) - X _ {K}(x)^{\prime}\beta _ {K}^{\ast})^{2}\thinspace dF(x) \le (\delta _ {K}^{\ast})^{2}$ (taking $\beta _ {K}^{\ast} = \beta _ {K}^{\infty}$, the minimax-attaining vector from `Definition (20.8 best uniform approximation error)`, avoids an extra $\varepsilon$-infimum step).

**Note.** The proof appears in the running text immediately preceding the theorem box, deriving $\delta _ K \leq \delta _ K^\ast$ in (20.14) from $L^2$ optimality of the projection coefficient $\beta _ K$ and combining with Theorem 20.1. Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 356-362; proof lines 342-354; manuscript p. 717.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L245-L275). Also: [`theorem_20_2_linear_spline_uniform`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L16-L31), [`theorem_20_2_linear_spline`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L33-L49), [`theorem_20_2_polynomial_continuous`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L51-L70)

---

### Definition (20.9 normalized regressor length)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.7 series weight functions and kernel representation)

**Statement.**
Define

$$
    \zeta _ {K}(x)=\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(x)\right)^{1 / 2} \qquad (20.15)
$$

$$
    \zeta _ {K}=\sup _ {x} \zeta _ {K}(x) \qquad (20.16)
$$

where $𝑸 _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]$ is the population design matrix given the regressors $X _ {K}$. This implies that for all realizations of $X _ {K}$

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

The constant $\zeta _ {K}(x)$ is the normalized length of the regressor vector $X _ {K}(x)$. The constant $\zeta _ {K}$ is the maximum normalized length. Their values are determined by the basis function transformations and the distribution of $X$. They are invariant to rescaling $X _ {K}$ or linear rotations.

**Note (addendum).** Mathematical completion: Well-posedness of $\zeta _ {K}(x) = (X _ {K}(x)^{\prime}𝑸 _ {K}^{-1}X _ {K}(x))^{1/2}$ requires $𝟎 \lt 𝑸 _ {K} \lt \infty$, and for the supremum $\zeta _ {K} = \sup _ {x}\zeta _ {K}(x)$ to be finite on unbounded ambient space $ℝ^{d}$, the supremum must be restricted to the compact support $S = \mathop{\mathrm{supp}}\nolimits(P _ {X})$ ($\zeta _ {K} := \sup _ {x \in S}\zeta _ {K}(x){}$): for any polynomial basis of degree $p \ge 1$, $\lim _ {\vert x\vert\to\infty}\zeta _ {K}(x) = +\infty$. By `Definition (20.2 basis transformations and linear series expansion)`, $\zeta _ {K}(x) = \Vert 𝑸 _ {K}^{-1/2}X _ {K}(x)\Vert _ {2}$ is invariant to nonsingular linear reparameterizations $Z _ {K} = 𝑨X _ {K}$, equals the dual representation $\zeta _ {K}(x) = \sup\lbrace\vert g(x)\vert/\Vert g\Vert _ {L^{2}(P _ {X})} : g \in \mathop{\mathrm{span}}\nolimits(X _ {K}) \setminus \lbrace0\rbrace\rbrace$ (by Cauchy-Schwarz in `Result (Schwarz Inequality B.12)`), and satisfies the universal lower bound $\zeta _ {K}^{2} \ge 𝔼[\zeta _ {K}(X)^{2}] = \mathop{\mathrm{tr}}\nolimits(𝑸 _ {K}^{-1}𝔼[X _ {K}X _ {K}^{\prime}]) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$, so $\zeta _ {K} \ge K^{1/2}$ for every basis and every distribution $P _ {X}$ (Newey (1997, Section 2)); moreover, whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ ($c^{\prime}X _ {K}(\cdot) \equiv 1$), $1 = \vert c^{\prime}X _ {K}(x)\vert \le (c^{\prime}𝑸 _ {K}c)^{1/2}\zeta _ {K}(x) = \zeta _ {K}(x)$, giving $\zeta _ {K}(x) \ge 1$ for all $x$.

**Note.** Defines the pointwise normalized regressor length $\zeta _ K(x) = (X _ K(x)^{\prime} 𝑸 _ K^{-1} X _ K(x))^{1/2}$ in (20.15), its supremum $\zeta _ K = \sup _ x \zeta _ K(x)$ in (20.16), and the realization bound (20.17), noting invariance to nonsingular linear transformations of $X _ K$. Section 20.9 Regressor Bounds. Source passage: Ch_20/Ch_20.md, lines 369-385; manuscript p. 717.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

---

### Theorem 20.3

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.5 spline regression model and sieve basis), Definition (20.9 normalized regressor length)

**Regime.** X has compact support S with strictly positive density f(x) on S; polynomial or spline basis; K -> infinity

**Delivers.** growth bounds on maximum normalized regressor length: zeta_K <= O(K) for polynomials and zeta_K <= O(K^{1/2}) for splines

**Statement.**
**Theorem 20.3** If $X$ has compact support $S$ with a strictly positive density $f(x)$ on $S$ then

1. $\zeta _ {K} \leq O(K)$ for polynomials
2. $\zeta _ {K} \leq O\left(K^{1 / 2}\right)$ for splines.

**Proof.** Not proved in source. The book says: "For a proof of Theorem 20.3 see Newey (1997, Theorem 4)."

**Note (addendum).** Mathematical completion (omitted proof and missing uniform density and knot hypotheses): As stated ("compact support $S$ with a strictly positive density $f(x)$ on $S$"), `Theorem 20.3` omits three essential hypotheses from Newey (1997, Theorem 4): (i) $S = [a, b]$ ($a \lt b$) must be a compact interval (or finite union of nondegenerate compact intervals) with $\zeta _ {K} = \sup _ {x \in S}\zeta _ {K}(x)$; (ii) $f$ must be bounded away from zero on $S$, $\inf _ {x \in S} f(x) \ge \underline{f} \gt 0$ (which follows automatically if $f$ is *continuous* and strictly positive on compact $S$ by Weierstrass's extreme value theorem, but fails for discontinuous strictly positive densities: on $S = [-1, 1]$, $f(x) = \frac{7}{2}x^{6}$ for $x \ne 0$ and $f(0) = 1$ satisfies $f(x) \gt 0$ for every $x \in [-1, 1]$ and $\int _ {-1}^{1}f(x)\thinspace dx = 1$, yet for $m = \lfloor(K-1)/2\rfloor$ the $\text{degree-}{2}m$ polynomial $P _ {m}(x) = (1 - x^{2})^{m} \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ has $P _ {m}(0) = 1$ and $𝔼[P _ {m}(X)^{2}] = 7\int _ {0}^{1}x^{6}(1 - x^{2})^{2m}\thinspace dx \le 7(\frac{3}{2m+3})^{3} \asymp K^{-3}$, forcing $\zeta _ {K} \ge \zeta _ {K}(0) \ge \vert P _ {m}(0)\vert/(𝔼[P _ {m}(X)^{2}])^{1/2} \gtrsim K^{3/2} \ne O(K){}$); and (iii) for splines of fixed degree $p$, the knots $a = \tau _ {0} \lt \tau _ {1} \lt \cdots \lt \tau _ {N} \lt \tau _ {N+1} = b$ ($K = p + 1 + N$) must have quasi-uniform mesh ratio $\max _ {k}(\tau _ {k+1} - \tau _ {k})/\min _ {k}(\tau _ {k+1} - \tau _ {k}) \le C \lt \infty$ (if $p + 1$ consecutive knot intervals have width $K^{-3}$ under $U[0, 1]$, a B-spline supported on $p + 1$ intervals of width $K^{-3}$ has $\Vert B\Vert _ {L^{2}}^{2} \asymp K^{-3}$ and $\sup B \asymp 1$, forcing $\zeta _ {K} \gtrsim K^{3/2} \ne O(K^{1/2}){}$). Under (i)-(iii), choose any basis $Z _ {K} = 𝑨X _ {K}$; since $𝑸 _ {K} = \int _ {a}^{b}Z _ {K}(x)Z _ {K}(x)^{\prime}f(x)\thinspace dx \succeq \underline{f}𝑮 _ {K}$ in Loewner order where $𝑮 _ {K} := \int _ {a}^{b}Z _ {K}(x)Z _ {K}(x)^{\prime}\thinspace dx \gt 0$, inversion gives $𝑸 _ {K}^{-1} \preceq \underline{f}^{-1}𝑮 _ {K}^{-1}$ and $\zeta _ {K}(x)^{2} \le \underline{f}^{-1}Z _ {K}(x)^{\prime}𝑮 _ {K}^{-1}Z _ {K}(x)$. (1) *Polynomials*: Choose the $L^{2}([a, b], d x)$-orthonormal shifted Legendre basis $Z _ {j+1,K}(x) := \sqrt{\frac{2j+1}{b-a}}\thinspace p _ {j}(\frac{2x - (a+b)}{b-a})$ ($j = 0, \dots, K - 1$) so $𝑮 _ {K} = 𝑰 _ {K}$ (Tsybakov (2009, eq. (1.11))). By Laplace's integral $p _ {j}(u) = \pi^{-1}\int _ {0}^{\pi}(u + i\sqrt{1 - u^{2}}\cos\theta)^{j}\thinspace d\theta$ for $u \in [-1, 1]$, $\vert u + i\sqrt{1 - u^{2}}\cos\theta\vert = (u^{2} + (1 - u^{2})\cos^{2}\theta)^{1/2} \le 1$, so $\sup _ {u \in [-1,1]}\vert p _ {j}(u)\vert = p _ {j}(1) = 1$ and $\zeta _ {K}(x)^{2} \le \frac{1}{\underline{f}(b-a)}\sum _ {j=0}^{K-1}(2j + 1) = \frac{K^{2}}{\underline{f}(b-a)}$ for all $x \in [a, b]$, giving $\zeta _ {K} \le (\underline{f}(b - a))^{-1/2}K = O(K)$ (attained up to constants at $x \in \lbrace a, b\rbrace$ where $p _ {j}(\pm 1)^{2} = 1$). (2) *Splines*: Choose the normalized B-spline basis $Z _ {K}(x) = (B _ {1,p+1}(x), \dots, B _ {K,p+1}(x))^{\prime}$ (Li and Racine (2007, Section 15.1)). Nonnegativity $B _ {j,p+1}(x) \ge 0$ and partition of unity $\sum _ {j=1}^{K}B _ {j,p+1}(x) = 1$ on $[a, b]$ imply $\Vert Z _ {K}(x)\Vert _ {2}^{2} = \sum _ {j=1}^{K}B _ {j,p+1}(x)^{2} \le (\sum _ {j=1}^{K}B _ {j,p+1}(x))^{2} = 1$, while de Boor's $L^{2}$ B-spline stability inequality (Schumaker (2007, Theorem 4.41)) gives $c^{\prime}𝑮 _ {K}c = \Vert\sum _ {j=1}^{K}c _ {j}B _ {j,p+1}\Vert _ {L^{2}([a,b])}^{2} \ge c _ {p}\min _ {0 \le k \le N}(\tau _ {k+1} - \tau _ {k})\Vert c\Vert _ {2}^{2}$ for a constant $c _ {p} \gt 0$ depending only on $p$. Quasi-uniformity implies $\min _ {k}(\tau _ {k+1} - \tau _ {k}) \ge \frac{b-a}{C(N+1)} \asymp K^{-1}$, so $\lambda _ {\min}(𝑮 _ {K}) \ge \tilde{c} _ {p}K^{-1}$, $\lambda _ {\max}(𝑮 _ {K}^{-1}) \le \tilde{c} _ {p}^{-1}K$, and $\zeta _ {K}(x)^{2} \le \underline{f}^{-1}\lambda _ {\max}(𝑮 _ {K}^{-1})\Vert Z _ {K}(x)\Vert _ {2}^{2} \le (\underline{f}\tilde{c} _ {p})^{-1}K$ uniformly in $x \in [a, b]$, proving $\zeta _ {K} = O(K^{1/2})$ (matching the universal lower bound $\zeta _ {K} \ge K^{1/2}$ up to constants; trigonometric polynomials on $[0, 1]$ and compactly supported wavelets also achieve $\zeta _ {K} = O(K^{1/2})$, Newey (1997, Section 2)).

**Note.** Commentary immediately following notes that when $X$ is uniformly distributed, $\zeta _ K = K$ exactly for polynomials so the $O(K)$ rate is sharp. Section 20.9 Regressor Bounds. Source passage: Ch_20/Ch_20.md, lines 389-392; manuscript p. 718.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (3) Schumaker, Larry L. (2007): *Spline Functions: Basic Theory*, Third Edition, Cambridge University Press. · [DOI 10.1017/cbo9780511618994](https://doi.org/10.1017/cbo9780511618994) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesEnvelope.lean#L19-L149)

---

### Definition (20.10 sample and standardized design matrices)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.7 series weight functions and kernel representation)

**Statement.**
One of the challenges which arise when developing a theory for the least squares estimator is how to describe the large-sample behavior of the sample design matrix

$$
    \widehat{𝑸} _ {K}=\frac{1}{n} \sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime}
$$

as $K \rightarrow \infty$. The difficulty is that its dimension changes with $K$ so we cannot apply a standard WLLN.

It turns out to be convenient if we first rotate the regressor vector so that the elements are orthogonal in expectation. Thus we define the standardized regressors and design matrix as

$$
    \begin{aligned}
    \widetilde{X} _ {K i} & =𝑸 _ {K}^{-1 / 2} X _ {K i} \cr
    \widetilde{𝑸} _ {K} & =\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {K i} \widetilde{X} _ {K i}^{\prime} .
    \end{aligned}
    \qquad (20.18)
$$

Note that $𝔼\left[\widetilde{X} _ {K} \widetilde{X} _ {K}^{\prime}\right]=𝑰 _ {K}$. The standardized regressors are not used in practice; they are introduced only to simplify the theoretical derivations.

**Note (addendum).** Mathematical completion: Assuming $𝟎 \lt 𝑸 _ {K} \lt \infty$, the symmetric positive definite matrix square root $𝑸 _ {K}^{1/2}$ (`Definition (A.13 matrix square root)`) yields standardized regressors $\widetilde{X} _ {Ki} = 𝑸 _ {K}^{-1/2}X _ {Ki}$ satisfying $𝔼[\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}] = 𝑰 _ {K}$, $\Vert\widetilde{X} _ {Ki}\Vert _ {2} = \zeta _ {K}(X _ {i}) \le \zeta _ {K}$ almost surely when $ℙ[X _ {i} \in S] = 1$, and $\widehat{𝑸} _ {K} = 𝑸 _ {K}^{1/2}\widetilde{𝑸} _ {K}𝑸 _ {K}^{1/2}$. By Sylvester's law of inertia (Horn and Johnson (2012, Theorem 4.5.8)), $\widehat{𝑸} _ {K}$ is invertible if and only if $\widetilde{𝑸} _ {K}$ is invertible, in which case $\widehat{𝑸} _ {K}^{-1} = 𝑸 _ {K}^{-1/2}\widetilde{𝑸} _ {K}^{-1}𝑸 _ {K}^{-1/2}$; moreover, $\widetilde{𝑸} _ {K}$ is invariant up to orthogonal conjugation $\widetilde{𝑸} _ {K} \mapsto 𝑼\widetilde{𝑸} _ {K}𝑼^{\prime}$ ($𝑼^{\prime}𝑼 = 𝑰 _ {K}$) under invertible basis changes $Z _ {K} = 𝑨X _ {K}$, so its eigenvalues—and hence $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert$—depend only on $\mathop{\mathrm{span}}\nolimits(X _ {K})$ and not on the chosen basis.

**Note.** Defines the sample design matrix $\widehat{𝑸} _ K = n^{-1} \sum _ {i=1}^n X _ {K i} X _ {K i}^{\prime}$ and the theoretically standardized regressors $\widetilde{X} _ {K i} = 𝑸 _ K^{-1/2} X _ {K i}$ and standardized sample design matrix $\widetilde{𝑸} _ K = n^{-1} \sum _ {i=1}^n \widetilde{X} _ {K i} \widetilde{X} _ {K i}^{\prime}$ in (20.18) satisfying $𝔼[\widetilde{X} _ K \widetilde{X} _ K^{\prime}] = 𝑰 _ K$. Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 405-423; manuscript p. 719.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Assumption 20.1

**Depends on:** Definition (20.7 series weight functions and kernel representation), Definition (20.9 normalized regressor length)

**Regime.** eigenvalue lower bound lambda_min(Q_K) >= lambda_underline > 0 and dimension growth condition zeta_K^2 log(K) / n -> 0 as n, K -> infinity

**Statement.**
**Assumption 20.1**

1. $\lambda _ {\text {min }}\left(𝑸 _ {K}\right) \geq \underline{\lambda}\gt0$
2. $\zeta _ {K}^{2} \log (K) / n \rightarrow 0$ as $n, K \rightarrow \infty$.

**Note (addendum).** Mathematical completion: In Part 1, writing $\lambda _ {\min}(𝑸 _ {K}) \ge \underline{\lambda} \gt 0$ along the coordinate choice $X _ {K}$ suffices for `Theorem 20.4`–`Theorem 20.10` even when $\underline{\lambda}$ decays with $K$ in raw monomials, because every series functional is invariant to orthonormalizing $X _ {K} \mapsto \widetilde{X} _ {K} = 𝑸 _ {K}^{-1/2}X _ {K}$ (`Definition (20.2 basis transformations and linear series expansion)`), which requires only $\det(𝑸 _ {K}) \gt 0$ for each finite $K \ge 1$ (whereas requiring uniform $\inf _ {K}\lambda _ {\min}(𝑸 _ {K}) \ge \underline{\lambda} \gt 0$ in the untransformed basis holds for orthonormalized Legendre or rescaled $K^{1/2}B _ {j,p+1}$ B-splines under $\inf _ {x \in S}f(x) \gt 0$, not raw powers $x^{j}$ on $[0, 1]$ where $\lambda _ {\min}(H _ {K}) \asymp (1 + \sqrt{2})^{-4K}\sqrt{K} \to 0$). In Part 2, $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$ implicitly assumes $K = K _ {n} \to \infty$ as $n \to \infty$ (or replaces $\log K$ by $\log(\max(K, 2))$, since at $K = 1$ we have $\log 1 = 0$, though at fixed $K = 1$ the ordinary WLLN `Theorem 6.1` already gives $\widetilde{𝑸} _ {1} \xrightarrow{p} 1$ under $𝔼[X _ {1}^{2}] \lt \infty$). Since $\zeta _ {K}^{2} \ge K$ (`Definition (20.9 normalized regressor length)`), Part 2 always implies $\frac{K\log K}{n} \to 0$ and $\frac{K}{n} \to 0$; under `Theorem 20.3` it translates to $\frac{K^{2}\log K}{n} \to 0$ for polynomials versus $\frac{K\log K}{n} \to 0$ for quasi-uniform splines.

**Note.** By Theorem 20.3 (misreferenced as Theorem 20.2 in the prose commentary below the box), part 2 holds on compact support with positive density if $K^2 \log(K) / n \rightarrow 0$ for polynomials and $K \log(K) / n \rightarrow 0$ for splines. A footnote notes that part 1 only needs to hold after a nonsingular basis rotation $𝑩 _ K X _ K$. Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 427-430; manuscript p. 719.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L77-L85)

---

### Theorem 20.4

**Depends on:** Definition (20.9 normalized regressor length), Definition (20.10 sample and standardized design matrices), Assumption 20.1, Definition (20.10 spectral norm)

**Regime.** i.i.d. sample (used in proof); n, K -> infinity; inherited: Assumption 20.1 (proved in text under stronger zeta_K^2 K / n -> 0)

**Delivers.** spectral-norm convergence in probability &#124;&#124;Q_tilde_K - I_K&#124;&#124; ->\_p 0

**Statement.**
**Theorem 20.4** If Assumption 20.1 holds then

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert \xrightarrow{p} 0 . \qquad (20.19)
$$

**Referenced equations:**

$$
    \left(X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right)^{1 / 2} \leq \zeta _ {K} . \qquad (20.17)
$$

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\Vert 𝑨\Vert _ {F} . \qquad (\text{A.18})
$$

**Proof.**
We provide a proof under the stronger assumption $\zeta _ {K}^{2} K / n \rightarrow 0$. (The proof presented by Belloni, Chernozhukov, Chetverikov, and Kato (2015) requires a more advanced treatment.) Let $\Vert 𝑨\Vert _ {F}$ denote the Frobenius norm (see Section A.23), and write the $j^{\text {th }}$ element of $\widetilde{X} _ {K i}$ as $\widetilde{X} _ {j K i}$. Using (A.18),

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert^{2} \leq\left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert _ {F}^{2}=\sum _ {j=1}^{K} \sum _ {\ell=1}^{K}\left(\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}-𝔼\left[\widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}\right]\right)\right)^{2} .
$$

Then

$$
    \begin{aligned}
    𝔼\left[\left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert^{2}\right] & \leq \sum _ {j=1}^{K} \sum _ {\ell=1}^{K} \mathop{\mathrm{var}}\nolimits\left[\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}\right] \cr
    & =\frac{1}{n} \sum _ {j=1}^{K} \sum _ {\ell=1}^{K} \mathop{\mathrm{var}}\nolimits\left[\widetilde{X} _ {j K i} \widetilde{X} _ {\ell K i}\right] \cr
    & \leq \frac{1}{n} 𝔼\left[\sum _ {j=1}^{K} \mkern0mu \widetilde{X} _ {j K i}^{2} \mkern0mu \sum _ {\ell=1}^{K} \mkern0mu \widetilde{X} _ {\ell K i}^{2}\right] \cr
    & =\frac{1}{n} 𝔼\left[\left(\widetilde{X} _ {K i}^{\prime} \widetilde{X} _ {K i}\right)^{2}\right] \cr
    & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[\widetilde{X} _ {K i}^{\prime} \widetilde{X} _ {K i}\right]=\frac{\zeta _ {K}^{2} K}{n} \rightarrow 0
    \end{aligned}
$$

where final lines use (20.17), $𝔼\left[\tilde{X} _ {K i}^{\prime} \tilde{X} _ {K i}\right]=K$, and $\zeta _ {K}^{2} K / n \rightarrow 0$. Markov's inequality implies (20.19).

**Note (addendum).** Mathematical completion (valid proof of Gram-matrix convergence under `Assumption 20.1`): Assume $(X _ {i}) _ {i=1}^{n}$ are i.i.d. with $ℙ[X _ {i} \in S] = 1$ and $K = K _ {n} \to \infty$ (for bounded $K$, entrywise WLLN `Theorem 6.1` already yields $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \xrightarrow{p} 0$ since $𝔼\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{4} \le \zeta _ {K}^{2}K \lt \infty$). Hansen's printed proof uses the Frobenius-to-spectral inequality $\Vert 𝑨\Vert \le \Vert 𝑨\Vert _ {F}$ (Newey (1997, Theorem 1); Li and Racine (2007, Lemma 15.2)), which gives $𝔼\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert _ {F}^{2} \le \frac{\zeta _ {K}^{2}K}{n}$ and therefore proves $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \xrightarrow{p} 0$ only under the stronger rate $\frac{\zeta _ {K}^{2}K}{n} \to 0$ ($K^{3}/n \to 0$ for polynomials, $K^{2}/n \to 0$ for splines). To prove `Theorem 20.4` under `Assumption 20.1`'s sharper condition $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$, apply the Matrix Bernstein inequality (Tropp (2012, Theorem 1.4); Wainwright (2019, Lemma 6.13, Theorem 6.17, and Corollary 6.20); Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 6.2)): write $\widetilde{𝑸} _ {K} - 𝑰 _ {K} = \frac{1}{n}\sum _ {i=1}^{n}𝑾 _ {i}$ where $𝑾 _ {i} := \widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime} - 𝑰 _ {K}$ are independent zero-mean symmetric $K \times K$ matrices. Because $\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}$ has rank at most ${1}$ with nonzero eigenvalue $\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{2} = \zeta _ {K}(X _ {i})^{2} \le \zeta _ {K}^{2}$ a.s., $𝟎 \preceq \widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime} \preceq \zeta _ {K}^{2}𝑰 _ {K}$ and hence $-𝑰 _ {K} \preceq 𝑾 _ {i} \preceq (\zeta _ {K}^{2} - 1)𝑰 _ {K}$ a.s.; since $\zeta _ {K}^{2} \ge K \ge 2$ eventually, $\Vert 𝑾 _ {i}\Vert \le \max(1, \zeta _ {K}^{2} - 1) \le \zeta _ {K}^{2} =: b$ a.s., while the matrix variance satisfies $𝟎 \preceq 𝔼[𝑾 _ {i}^{2}] = 𝔼[\Vert\widetilde{X} _ {Ki}\Vert _ {2}^{2}\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}] - 𝑰 _ {K} \preceq \zeta _ {K}^{2}𝔼[\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}] - 𝑰 _ {K} = (\zeta _ {K}^{2} - 1)𝑰 _ {K} \preceq \zeta _ {K}^{2}𝑰 _ {K}$, giving $v^{2} := \Vert\frac{1}{n}\sum _ {i=1}^{n}𝔼[𝑾 _ {i}^{2}]\Vert \le \zeta _ {K}^{2}$. Using $𝑾 _ {i}^{j} \preceq b^{j-2}𝑾 _ {i}^{2}$ ($j \ge 2$) to bound the matrix mgf $𝔼\exp(\lambda 𝑾 _ {i}) \preceq \exp(\frac{\lambda^{2}𝔼[𝑾 _ {i}^{2}]}{2(1 - b\vert\lambda\vert/3)})$ for $\vert\lambda\vert \lt 3/b$ and iterating Lieb's trace-exponential concavity (Wainwright (2019, Lemma 6.13)), Matrix Bernstein yields for every $t \gt 0$ that $ℙ[\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \ge t] \le 2K\exp(-\frac{nt^{2}}{2(v^{2} + bt/3)}) \le 2\exp\bigl((\log K)\bigl[1 - \frac{t^{2}}{2(1 + t/3)}\frac{n}{\zeta _ {K}^{2}\log K}\bigr]\bigr) \to 0$ as $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$, so in fact $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert = O _ {p}(\zeta _ {K}\sqrt{\log(K)/n}) = o _ {p}(1)$. (The $\log K$ factor is unavoidable under bounded-support norm conditions alone—see spiked bounded designs in Wainwright (2019, Example 6.22)—and drops out only when $\widetilde{X} _ {Ki}$ is sub-Gaussian with dimension-free parameter, where $\epsilon$-net bounds give $O _ {p}(\sqrt{K/n})$ via Wainwright (2019, Theorem 6.5).)

**Note.** The proof in Section 20.31 establishes (20.19) under the stronger rate condition $\zeta _ K^2 K / n \rightarrow 0$ (assuming i.i.d. observations) via the Frobenius norm bound (A.18) and Markov's inequality, and refers to Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 6.2) for the stated $\zeta _ K^2 \log(K) / n \rightarrow 0$ condition. Attributed in text to Belloni, Chernozhukov, Chetverikov, and Kato (2015, Lemma 6.2). Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 436-440; proof lines 1106-1124; manuscript p. 719.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Kengo Kato (2015): “Some new asymptotic theory for least squares series: Pointwise and uniform results,” *Journal of Econometrics*, 186, 345-366. · [DOI 10.1016/j.jeconom.2015.02.014](https://doi.org/10.1016/j.jeconom.2015.02.014) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (4) Tropp, Joel A. (2012): “User-friendly tail bounds for sums of random matrices,” *Foundations of Computational Mathematics*, 12, 389-434. · [DOI 10.1007/s10208-011-9099-z](https://doi.org/10.1007/s10208-011-9099-z) (5) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesGramConcentration.lean#L224-L250)

---

[Previous part](part_01.md) · [Next part](part_03.md)
