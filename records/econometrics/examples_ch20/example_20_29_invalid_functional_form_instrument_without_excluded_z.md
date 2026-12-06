[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.29 invalid functional-form instrument without excluded Z)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Proposition 20.1

**Statement.**
Take the simple IV model with one exogenous regressor $X _ {1}$ and one endogenous regressor $X _ {2}$

$$
    \begin{aligned}
    Y & =\beta _ {0}+\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+e \cr
    𝔼\left[e \mid X _ {1}\right] & =0
    \end{aligned}
    \qquad (20.40)
$$

with no additional instruments. Suppose that an enterprising researcher suggests using the instrument $X _ {1}^{2}$ for $X _ {2}$, using the reasoning that the assumptions imply that $𝔼\left[X _ {1}^{2} e\right]=0$ so $X _ {1}^{2}$ is a valid instrument.

The trouble is that the basic model is not nonparametrically identified. If we write (20.40) as a partially linear nonparametric IV problem

$$
    \begin{aligned}
    Y & =m\left(X _ {1}\right)+\beta _ {2} X _ {2}+e \cr
    𝔼\left[e \mid X _ {1}\right] & =0
    \end{aligned}
    \qquad (20.41)
$$

then we can see that this model is not identified. We need a valid excluded instrument $Z$. Since (20.41) is not identified, then (20.40) cannot be viewed as a valid approximation. The apparent identification of (20.40) critically rests on the unknown truth of the linearity in (20.40).

The point of this example is that (20.40) should never be estimated by 2SLS using the instrument $X _ {1}^{2}$ for $X _ {2}$, fundamentally because the nonparametric model (20.41) is not identified.

Another way to describe the mistake is to observe that $X _ {1}^{2}$ is a valid instrument in (20.40) only if it is a valid exclusion restriction from the structural equation (20.40). Viewed in the context of (20.41) we can see that this is a functional form restriction. As stated above, identification based on functional form restrictions alone is highly undesirable because functional form assumptions are dubious.

**Note (addendum).** Mathematical completion: We can exhibit explicit global non-identification of $\beta _ {2}$ in the partially linear conditional-mean model (20.41): assume $𝔼\vert Y\vert + 𝔼\vert X _ {2}\vert \lt \infty$, let $(m _ {0}, \beta _ {2,0})$ satisfy $Y = m _ {0}(X _ {1}) + \beta _ {2,0}X _ {2} + e$ with $𝔼[e \mid X _ {1}] = 0$, and denote $\pi(X _ {1}) := 𝔼[X _ {2} \mid X _ {1}]$. Then for **every** arbitrary scalar $\widetilde{\beta} _ {2} \in ℝ$, defining $\widetilde{m}(X _ {1}) := m _ {0}(X _ {1}) + (\beta _ {2,0} - \widetilde{\beta} _ {2})\pi(X _ {1})$ and $\widetilde{e} := Y - \widetilde{m}(X _ {1}) - \widetilde{\beta} _ {2}X _ {2} = e + (\beta _ {2,0} - \widetilde{\beta} _ {2})(X _ {2} - \pi(X _ {1}))$ yields $𝔼[\widetilde{e} \mid X _ {1}] = 𝔼[e \mid X _ {1}] + (\beta _ {2,0} - \widetilde{\beta} _ {2})(𝔼[X _ {2} \mid X _ {1}] - \pi(X _ {1})) = 0$ almost surely! Thus the identified set for $\beta _ {2}$ under (20.41) is the entire real line $ℝ$: the linear 2SLS estimator using $(1, X _ {1}, X _ {1}^{2})^{\prime}$ converges to $\beta _ {2,0} + \frac{\mathop{\mathrm{cov}}\nolimits(X _ {1}^{2} - \mathop{\mathrm{proj}}\nolimits(X _ {1}^{2} \mid 1, X _ {1}),\thinspace m _ {0}(X _ {1}))}{\mathop{\mathrm{cov}}\nolimits(X _ {1}^{2} - \mathop{\mathrm{proj}}\nolimits(X _ {1}^{2} \mid 1, X _ {1}),\thinspace \pi(X _ {1}))}$ whenever $\pi(X _ {1})$ has a nonzero quadratic projection, equaling $\beta _ {2,0}$ *only* under the untestable dogmatic restriction that $m _ {0}(X _ {1})$ is orthogonal to $X _ {1}^{2} - \mathop{\mathrm{proj}}\nolimits(X _ {1}^{2} \mid 1, X _ {1})$.

**Note.** Demonstrates why instrumenting an endogenous regressor $X _ 2$ with $X _ 1^2$ in $Y = \beta _ 0 + \beta _ 1 X _ 1 + \beta _ 2 X _ 2 + e$ under $𝔼[e \mid X _ 1] = 0$ is invalid: the underlying partially linear nonparametric IV model $Y = m(X _ 1) + \beta _ 2 X _ 2 + e$ lacks an excluded instrument and is unidentified. Section 20.29 Nonparametric vs Parametric Identification. Source passage: Ch_20/Ch_20.md, lines 1013-1039; manuscript p. 734-735.
