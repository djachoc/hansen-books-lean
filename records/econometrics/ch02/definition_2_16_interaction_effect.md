[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.16 interaction effect)

**Depends on:** Definition (2.14 regression derivative)

**Statement.**
We typically call $\beta _ {5}$ the **interaction effect**. Notice that it appears in both regression derivative equations and has a symmetric interpretation in each. If $\beta _ {5}\gt0$ then the regression derivative with respect to $x _ {1}$ is increasing in the level of $x _ {2}$ (and the regression derivative with respect to $x _ {2}$ is increasing in the level of $x _ {1}$ ), while if $\beta _ {5}\lt0$ the reverse is true.

**Referenced equations:**

$$
    m\left(x _ {1}, x _ {2}\right)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+x _ {1}^{2} \beta _ {3}+x _ {2}^{2} \beta _ {4}+x _ {1} x _ {2} \beta _ {5}+\beta _ {6} . \qquad (2.14)
$$

**Note (addendum).** Mathematical completion: For any $C^{2}$ conditional expectation function $m(x _ {1}, x _ {2})$ on an open subset of $ℝ^{2}$, the local interaction effect is the cross-partial derivative $\frac{\partial^{2} m}{\partial x _ {1}\partial x _ {2}}(x _ {1}, x _ {2}) = \frac{\partial^{2} m}{\partial x _ {2}\partial x _ {1}}(x _ {1}, x _ {2})$ (symmetric by Clairaut's theorem; Rudin (1976, Theorem 9.41)), which equals the constant $\beta _ {5}$ everywhere under (2.14) (whereas in nonlinear index models $m(x _ {1}, x _ {2}) = G(\gamma _ {0} + \gamma _ {1}x _ {1} + \gamma _ {2}x _ {2} + \gamma _ {3}x _ {1}x _ {2})$ with $G^{\prime\prime} \ne 0$, $\frac{\partial^{2} m}{\partial x _ {1}\partial x _ {2}} = \gamma _ {3}G^{\prime} + (\gamma _ {1} + \gamma _ {3}x _ {2})(\gamma _ {2} + \gamma _ {3}x _ {1})G^{\prime\prime}$ can be nonzero even when $\gamma _ {3} = 0$; Ai and Norton (2003)).

**Note.** The fifth coefficient multiplies the product of the two regressors in Eq. 2.14. Section 2.16 Linear CEF with Nonlinear Effects. Source passage: Ch_02/Ch_02.md, lines 793-793; manuscript p. 31.

**Note (references).** (1) Ai, Chunrong and Edward C. Norton (2003): “Interaction terms in logit and probit models,” *Economics Letters*, 80, 123-129. · [DOI 10.1016/s0165-1765(03)00032-6](https://doi.org/10.1016/s0165-1765%2803%2900032-6) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
