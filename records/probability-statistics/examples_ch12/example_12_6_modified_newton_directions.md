[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.6 modified Newton directions)

**Depends on:** Procedure (12.6 Newton eigenvalue modification), Example (12.6 scaled t likelihood grid)

**Statement.**
To illustrate, Figure 12.5(a) displays the Newton direction vectors $d _ {i}$ for the negative scaled student t log likelihood from the same nine starting values as in Figure 12.4(b), with each gradient normalized to have the same length and displayed as an arrow. For four of the nine points the Hessian is not positive definite so the arrows (the light ones) point away from the global minimum. Making the eigenvalue correction described above the modified Newton directions for these four starting values are displayed using the heavy arrow. All four point towards the global maximum. What happens is that if the unmodified Hessian is used Newton iteration will not converge for many starting values (in this example) but modified Newton iteration converges for the starting values shown.

**Note (printed slip).** The text says “global maximum” for the corrected arrows pointing toward the minimum of the negative log likelihood in panel (a).

**Note (addendum).** Mathematical completion: In Figure 12.5(a) the plotted arrows normalize the Newton step vectors $-d _ {i}/\Vert d _ {i}\Vert _ {2}$ (rather than the raw gradients $g _ {i}$). Writing $𝑯 _ {i} = \sum _ {k=1}^{m}\lambda _ {k}q _ {k}q _ {k}^{\prime}$ in an orthonormal eigenbasis (Horn and Johnson (2012, Theorem 4.1.5)), the unmodified step $-d _ {i} = -\sum _ {k=1}^{m}\lambda _ {k}^{-1}(q _ {k}^{\prime}g _ {i})q _ {k}$ reverses sign along every eigendirection with $\lambda _ {k} \lt 0$ (pointing uphill toward saddle points or local maxima so $g _ {i}^{\prime}(-d _ {i})$ can be positive), whereas whenever $\lambda _ {k} \ne 0$ and $g _ {i} \ne 0$, the modified step $-𝑯 _ {i}^{\ast-1}g _ {i} = -\sum _ {k=1}^{m}\vert\lambda _ {k}\vert^{-1}(q _ {k}^{\prime}g _ {i})q _ {k}$ satisfies $g _ {i}^{\prime}(-𝑯 _ {i}^{\ast-1}g _ {i}) = -\sum _ {k=1}^{m}\vert\lambda _ {k}\vert^{-1}(q _ {k}^{\prime}g _ {i})^{2} \lt 0$, guaranteeing a local descent direction at every non-stationary point.

**Note.** The example uses the wage sample and the starting points of Figure 12.4(b). Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 496-496; manuscript p. 262.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
