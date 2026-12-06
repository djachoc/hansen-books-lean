[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.10 fuzzy regression discontinuity)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Statement.**
The sharp regression discontinuity requires that the cut-off perfectly separates treatment from non-treatment. An alternative context is where this separation is imperfect but the conditional probability of treatment is discontinuous at the cut-off. This is called fuzzy regression discontinuity (FRD).

Again consider the potential outcomes framework, where $Y _ {0}$ and $Y _ {1}$ are the outcomes without treatment and with treatment, $\theta=Y _ {1}-Y _ {0}$ is the treatment effect, $X$ is the running variable, the conditional average treatment effect at the cutoff is $\bar{\theta}=𝔼[\theta \mid X=c]$, and $D=1$ indicates treatment. Define the conditional probability of treatment

$$
    p(x)=ℙ[D=1 \mid X=x] .
$$

and the left and right limits at the cut-off $p(c+)$ and $p(c-)$. The FRD applies when $p(c+) \neq p(c-)$.

**Note (addendum).** Mathematical completion: Because $D \in \lbrace0, 1\rbrace$ satisfies $0 \le D \le 1$, $D \in L^{\infty}(ℙ) \subset L^{1}(ℙ)$ holds automatically, so $p(X) = ℙ[D = 1 \mid X] = 𝔼[D \mid X] \in [0, 1]$ exists $ℙ$-a.s.; well-posedness of $p(c+) = \lim _ {x \downarrow c} p(x)$ and $p(c-) = \lim _ {x \uparrow c} p(x)$ requires positive $P _ {X}$-mass on every one-sided neighborhood $(c - \delta, c)$ and $(c, c + \delta)$ together with existence of both one-sided limits and the non-vanishing first-stage jump $p(c+) \ne p(c-)$. Conceptually, while this section denotes the target parameter as the full cut-off conditional ATE $\bar{\theta} = 𝔼[Y _ {1} - Y _ {0} \mid X = c]$, under heterogeneous treatment effects with endogenous compliance selection near $c$, $\bar{\theta}$ is not point-identified; instead, under local monotonicity of potential treatment $D(x)$ across $c$, the fuzzy RD Wald ratio $(m(c+) - m(c-))/(p(c+) - p(c-))$ identifies the cut-off complier Local Average Treatment Effect (LATE) $\theta _ {\mathrm{F}} = 𝔼[Y _ {1} - Y _ {0} \mid \text{complier at } X = c]$ (Hahn, Todd, and Van der Klaauw (2001, Theorem 2)), coinciding with $\bar{\theta}$ when $D$ and $\theta$ are conditionally uncorrelated near $c$ (`Theorem 21.2`).

**Note.** Section 21.10 Fuzzy Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 271-279; manuscript p. 756.

**Note (references).** (1) Hahn, Jinyong, Petra Todd, and Wilbert van der Klaauw (2001): “Identification and estimation of treatment effects with a regression-discontinuity design,” *Econometrica*, 69, 201-209. · [DOI 10.1111/1468-0262.00183](https://doi.org/10.1111/1468-0262.00183)
