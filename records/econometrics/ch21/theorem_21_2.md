[Econometrics: records](../README.md) / [`ch21`](README.md)

### Theorem 21.2

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.10 fuzzy regression discontinuity)

**Regime.** fuzzy RDD with p(x) discontinuous at x = c; m_0(x) and m_1(x) continuous at x = c; D independent of theta for X near c; no sampling scheme stated (population identification)

**Delivers.** identification of the cut-off conditional ATE as the ratio (m(c+) - m(c-)) / (p(c+) - p(c-))

**Statement.**
Theorem 21.2 Suppose that $m _ {0}(x)$ and $m _ {1}(x)$ are continuous at $x=c, p(x)$ is discontinuous at $x=c$, and $D$ is independent of $\theta$ for $X$ near $c$. Then

$$
    \bar{\theta}=\frac{m(c+)-m(c-)}{p(c+)-p(c-)} . \qquad (21.6)
$$

**Proof.**
To prove the Theorem, first observe that the observed outcome is

$$
    \begin{aligned}
    Y & =Y _ {0} \mathbb{1}\lbrace D=0\rbrace+Y _ {1} \mathbb{1}\lbrace D=1\rbrace \cr
    & =Y _ {0}+\theta \mathbb{1}\lbrace D=1\rbrace .
    \end{aligned}
$$

Taking expectations conditional on $X=x$ for $x$ near $c$ we obtain

$$
    \begin{aligned}
    m(x) & =m _ {0}(x)+𝔼[\theta \mathbb{1}\lbrace D=1\rbrace \mid X=x] \cr
    & =m _ {0}(x)+\theta(x) p(x)
    \end{aligned}
$$

where the second equality uses the assumption that $\theta$ and $D$ are independent for $X$ near $c$. The left and right limits at $c$ are

$$
    \begin{aligned}
    & m(c+)=m _ {0}(c)+\bar{\theta} p(c+) \cr
    & m(c-)=m _ {0}(c)+\bar{\theta} p(c-) .
    \end{aligned}
$$

Taking the difference and re-arranging we establish the theorem.

**Note (addendum).** Mathematical completion (exact hypotheses for ATE and complete derivation of Fuzzy RD Complier LATE): (1) *Rigorizing the printed ATE proof*: Assume $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, two-sided positive support/density of $X$ on $(c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$, and versions $m _ {0}, m _ {1}$ continuous at $c$. First, mere discontinuity of $p(x)$ at $c$ does not ensure $p(c\pm)$ exist or $p(c+) \ne p(c-)$ (counterexample: the removable spike $p(x) = \frac{1}{2} + \frac{1}{2}\mathbb{1}\lbrace x = c\rbrace$ is discontinuous at $c$ yet $p(c+) - p(c-) = 0$, making (21.6) undefined; oscillatory $p(x) = \frac{1}{2}(1 + \sin((x - c)^{-1}))$ lacks $p(c\pm){}$); one must assume $p(c+) = \lim _ {x \downarrow c} p(x)$ and $p(c-) = \lim _ {x \uparrow c} p(x)$ both exist with $p(c+) \ne p(c-)$. Second, marginal independence of $D$ and $\theta$ on $\lbrace\vert X - c\vert \lt \delta _ {0}\rbrace$ does not imply $𝔼[\theta\mathbb{1}\lbrace D = 1\rbrace \mid X = x] = \theta(x)p(x)$; the exact hypothesis used in the proof is local *conditional* uncorrelatedness $\mathop{\mathrm{cov}}\nolimits(\theta, D \mid X = x) = 0$ (sufficiently, $D \perp \theta \mid X = x$) for $P _ {X}$-a.e. $x \in (c - \delta _ {0}, c) \cup (c, c + \delta _ {0})$, under which $m(x) = m _ {0}(x) + \theta(x)p(x)$ holds $P _ {X}$-a.e. near $c$, continuity gives $m(c\pm) = m _ {0}(c) + \bar{\theta}p(c\pm)$, and dividing by $p(c+) - p(c-) \ne 0$ yields (21.6). (2) *Complete derivation of Complier LATE* $\theta _ {\mathrm{F}}$ *without conditional independence of* $D$ *and* $\theta$: Let $\lbrace D(x) \in \lbrace0, 1\rbrace : \vert x - c\vert \lt \delta _ {0}\rbrace$ be potential treatments with $D = D(X)$ and $Y = Y _ {0} + (Y _ {1} - Y _ {0})D(X)$. Assume: (i) *one-sided limits and local monotonicity (no defiers at* $c$): $D^{+} := \lim _ {\varepsilon \downarrow 0} D(c + \varepsilon) \in \lbrace0, 1\rbrace$ and $D^{-} := \lim _ {\varepsilon \downarrow 0} D(c - \varepsilon) \in \lbrace0, 1\rbrace$ exist a.s. with $D(c + \varepsilon) \ge D(c - \varepsilon)$ for all small ${\varepsilon \gt 0}$ a.s. (symmetrically $\le$), partitioning units at $c$ up to null sets into never-takers $𝒩 = \lbrace D^{-} = D^{+} = 0\rbrace$, always-takers $𝒜 = \lbrace D^{-} = D^{+} = 1\rbrace$, and cut-off compliers $𝒞 = \lbrace D^{-} = 0, D^{+} = 1\rbrace$ ($D^{+} - D^{-} = \mathbb{1} _ {𝒞}$ a.s., with defiers $\lbrace D^{-} = 1, D^{+} = 0\rbrace$ having conditional probability ${0}$ at $X = c$); (ii) *continuity of conditional expectations*: $\sup _ {\vert x-c\vert\lt\delta _ {0}}𝔼[\vert Y _ {0}\vert^{1+\eta} + \vert Y _ {1}\vert^{1+\eta} \mid X = x] \lt \infty$ for some ${\eta \gt 0}$ (first-moment bounds alone do not suffice), $\lim _ {\varepsilon \downarrow 0}\sup _ {\vert x-c\vert\le\varepsilon}ℙ[\vert D(c+\varepsilon)-D^{+}\vert + \vert D(c-\varepsilon)-D^{-}\vert \gt 0 \mid X = x] = 0$, and $x \mapsto ℙ[(D^{-}, D^{+}) = t \mid X = x]$ and $x \mapsto 𝔼[Y _ {d}\mathbb{1}\lbrace(D^{-}, D^{+}) = t\rbrace \mid X = x]$ are continuous at $x = c$ for $d \in \lbrace0, 1\rbrace$ and $t \in \lbrace(0, 0), (1, 1), (0, 1)\rbrace$; and (iii) *nonzero first-stage jump* $p(c+) \ne p(c-)$. For the *denominator*, conditional Dominated Convergence gives $\lim _ {\varepsilon \downarrow 0} p(c + \varepsilon) = \lim _ {\varepsilon \downarrow 0}𝔼[D(c + \varepsilon) \mid X = c + \varepsilon] = 𝔼[D^{+} \mid X = c] = ℙ[𝒜 \mid X = c] + ℙ[𝒞 \mid X = c]$ and $\lim _ {\varepsilon \downarrow 0} p(c - \varepsilon) = 𝔼[D^{-} \mid X = c] = ℙ[𝒜 \mid X = c]$, so $p(c+) - p(c-) = 𝔼[D^{+} - D^{-} \mid X = c] = ℙ[𝒞 \mid X = c] \gt 0$. For the *numerator*, conditional Hölder gives $\vert 𝔼[Y _ {d}(D(c+\varepsilon) - D^{+}) \mid X = x]\vert \le 𝔼[\vert Y _ {d}\vert^{1+\eta} \mid X = x]^{1/(1+\eta)}\thinspace ℙ[D(c+\varepsilon) \ne D^{+} \mid X = x]^{\eta/(1+\eta)} \to 0$ at $x = c + \varepsilon$ for $d \in \lbrace0, 1\rbrace$ (likewise with $c - \varepsilon$ and $D^{-}$), so with the continuity in (ii), $m(c + \varepsilon) = 𝔼[Y _ {0}(1 - D(c + \varepsilon)) + Y _ {1}D(c + \varepsilon) \mid X = c + \varepsilon] \to 𝔼[Y _ {0}(1 - D^{+}) + Y _ {1}D^{+} \mid X = c] = 𝔼[Y _ {0}\mathbb{1} _ {𝒩} + Y _ {1}\mathbb{1} _ {𝒜} + Y _ {1}\mathbb{1} _ {𝒞} \mid X = c]$ and $m(c - \varepsilon) \to 𝔼[Y _ {0}(1 - D^{-}) + Y _ {1}D^{-} \mid X = c] = 𝔼[Y _ {0}\mathbb{1} _ {𝒩} + Y _ {1}\mathbb{1} _ {𝒜} + Y _ {0}\mathbb{1} _ {𝒞} \mid X = c]$; subtracting cancels both never-taker and always-taker terms, yielding $m(c+) - m(c-) = 𝔼[(Y _ {1} - Y _ {0})(D^{+} - D^{-}) \mid X = c] = 𝔼[(Y _ {1} - Y _ {0})\mathbb{1} _ {𝒞} \mid X = c] = 𝔼[Y _ {1} - Y _ {0} \mid 𝒞, X = c]ℙ[𝒞 \mid X = c]$. Dividing numerator by denominator establishes $\theta _ {\mathrm{F}} = \frac{m(c+) - m(c-)}{p(c+) - p(c-)} = 𝔼[Y _ {1} - Y _ {0} \mid D^{+} \gt D^{-}, X = c]$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 2); compare Frölich (2007, Theorem 1)).

**Note.** The proof is given in running text at the end of Section 21.10 following commentary on the theorem. Attributed to Hahn, Todd, and Van der Klaauw (2001). Section 21.10 Fuzzy Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 288-292; proof lines 300-327; manuscript p. 756.

**Note (references).** (1) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004) (2) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L233-L296). Also: [`theorem_21_2`](../../../lean/Hansen_METRICS/Ch21/Identification.lean#L186-L231)
