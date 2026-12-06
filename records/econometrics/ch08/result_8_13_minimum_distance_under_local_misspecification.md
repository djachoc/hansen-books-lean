[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.13 minimum distance under local misspecification)

**Depends on:** Definition (8.13 local misspecification), Definition (8.5 minimum distance estimator), Assumption 8.2, Result (8.5 minimum distance solution)

**Regime.** Sequence of true coefficients with a fixed local displacement at the inverse square-root sample-size rate and the unrestricted normal limit (8.42). No additional moment condition is stated.

**Delivers.** A noncentral asymptotic normal law for the scaled minimum distance estimator centered at the true coefficient sequence.

**Statement.**
Consequently we find that the asymptotic distribution equals

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta _ {n}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)+𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} \delta=\mathrm{N}\left(\delta^{\ast}, 𝑽 _ {\beta}(𝑾)\right) \qquad (8.43)
$$

where $\delta^{\ast}=𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} \delta$.

**Referenced equations:**

$$
    𝑹^{\prime} \beta _ {n}=𝒄+\delta n^{-1 / 2} . \qquad (8.41)
$$

**Proof.**
Since $\beta _ {n}$ is the true coefficient value, then $Y=X^{\prime} \beta _ {n}+e$ and we have the standard representation for the unconstrained estimator, namely

$$
    \sqrt{n}\left(\widehat{\beta}-\beta _ {n}\right)=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i} e _ {i}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right) . \qquad (8.42)
$$

There is no difference under fixed (classical) or local asymptotics since the right-hand-side is independent of the coefficient $\beta _ {n}$.

A difference arises for the constrained estimator. Using (8.41), $𝒄=𝑹^{\prime} \beta _ {n}-\delta n^{-1 / 2}$ so

$$
    𝑹^{\prime} \widehat{\beta}-𝒄=𝑹^{\prime}\left(\widehat{\beta}-\beta _ {n}\right)+\delta n^{-1 / 2}
$$

and

$$
    \begin{aligned}
    \widetilde{\beta} _ {\mathrm{md}} & =\widehat{\beta}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) \cr
    & =\widehat{\beta}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(\widehat{\beta}-\beta _ {n}\right)+\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} \delta n^{-1 / 2} .
    \end{aligned}
$$

It follows that

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta _ {n}\right)=\left(𝑰 _ {k}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta}-\beta _ {n}\right)+\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} \delta .
$$

The first term is asymptotically normal (from 8.42)). The second term converges in probability to a constant. This is because the $n^{-1 / 2}$ local scaling in (8.41) is exactly balanced by the $\sqrt{n}$ scaling of the estimator. No alternative rate would have produced this result.

**Note (printed slip).** From (8.41), $𝑹^{\prime}\widehat{\beta}-𝒄=𝑹^{\prime}(\widehat{\beta}-\beta _ {n})+\delta n^{-1/2}$; substituting this into the minimum distance formula gives $-\widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}\delta n^{-1/2}$ for the final term. The text prints a plus sign on that displacement and carries the plus sign into the next display, into (8.43), and into the definition of $\delta^{\ast}$; read the displacement and $\delta^{\ast}$ with a minus sign.

**Note (printed slip).** In (8.43) the first limit is printed as $\mathrm{N}(0,𝑽 _ {\beta})$; the term $(𝑰 _ {k}-𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}𝑹^{\prime})\sqrt{n}(\widehat{\beta}-\beta _ {n})$ has asymptotic covariance $𝑽 _ {\beta}(𝑾)$, matching the right-hand side of (8.43).

**Note (addendum).** Mathematical completion: Rigorous derivation of (8.42)–(8.43) along the triangular array $\lbrace ℙ _ {n}\rbrace _ {n \ge 1}$ requires either: (a) a fixed i.i.d. law for $(X _ {i}, e _ {i})$ satisfying $𝔼\Vert X _ {1}\Vert^{4} \lt \infty$, $𝔼[e _ {1}^{4}] \lt \infty$, $𝔼[X _ {1}e _ {1}] = 0$, and $𝑸 _ {XX} = 𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$ with $Y _ {ni} := X _ {i}^{\prime}\beta _ {n} + e _ {i}$ (where $(n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime})^{-1}(n^{-1/2}\sum _ {i=1}^{n}X _ {i}e _ {i})$ is literally invariant to $\beta _ {n}$, so `Theorem 7.3` gives (8.42) directly), or (b) for general drifting laws $ℙ _ {n}$, rowwise i.i.d. sampling with $𝔼 _ {n}[X _ {n1}X _ {n1}^{\prime}] \to 𝑸 _ {XX} \gt 0$, $𝔼 _ {n}[X _ {n1}X _ {n1}^{\prime}e _ {n1}^{2}] \to \Omega$, and uniform Lindeberg/Lyapunov bounds (e.g. $\sup _ {n}(𝔼 _ {n}\Vert X _ {n1}\Vert^{4+\eta} + 𝔼 _ {n}\vert e _ {n1}\vert^{4+\eta}) \lt \infty$ for some ${\eta \gt 0}$) so `Theorem 6.4` / `Theorem 6.5` yields (8.42), together with $\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$ under $ℙ _ {n}$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$. Correcting the printed sign slip, $𝑹^{\prime}\widehat{\beta} - 𝒄 = 𝑹^{\prime}(\widehat{\beta} - \beta _ {n}) + \delta n^{-1/2}$ substituted into (8.23) gives $\sqrt{n}(\widetilde{\beta} _ {\mathrm{md}} - \beta _ {n}) = (𝑰 _ {k} - \widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}𝑹^{\prime})\sqrt{n}(\widehat{\beta} - \beta _ {n}) - \widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}\delta \xrightarrow{d} \mathrm{N}(\delta _ {\mathrm{corr}}^{\ast}, 𝑽 _ {\beta}(𝑾))$ with $\delta _ {\mathrm{corr}}^{\ast} = -𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}\delta$ by `Theorem 6.6`, `Theorem 6.7`, and `Theorem 5.2` (cf. Newey and McFadden (1994, Section 9.2)). In particular, for $\widetilde{\beta} _ {\mathrm{emd}}$ ($𝑾 = 𝑽 _ {\beta}^{-1}$, ${\Omega \gt 0}$), the asymptotic second-moment (AMSE) matrix $𝑽 _ {\beta,\mathrm{emd}} + \delta _ {\mathrm{corr}}^{\ast}\delta _ {\mathrm{corr}}^{\ast\prime}$ satisfies $\mathop{\mathrm{AMSE}}\nolimits[\widetilde{\beta} _ {\mathrm{emd}}] \le \mathop{\mathrm{AMSE}}\nolimits[\widehat{\beta}] = 𝑽 _ {\beta}$ in the Loewner order if and only if $\delta^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}\delta \le 1$ (the asymptotic counterpart of Toro-Vizcarrondo and Wallace (1968, Theorem 1)).

**Note.** The preceding paragraphs compare the unrestricted representation with the restricted estimator under the local alternative. Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 914-920; proof lines 883-912; manuscript p. 214.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Toro-Vizcarrondo, Carlos and T. D. Wallace (1968): “A test of the mean square error criterion for restrictions in linear regression,” *Journal of the American Statistical Association*, 63, 558-572. · [DOI 10.1080/01621459.1968.11009275](https://doi.org/10.1080/01621459.1968.11009275)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L2093-L2232)
