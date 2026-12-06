[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.24 cumulants and central moments)

**Depends on:** Definition (2.24 cumulants), Definition 2.18, Definition 2.19, Theorem 2.17, Definition (2.17 first central moment convention)

**Regime.** Moments and derivatives of the cumulant generating function through the orders displayed.

**Delivers.** Identities through order six and inverse formulas for orders four through six.

**Statement.**
The first six cumulants are as follows.

$$
    \begin{aligned}
    & \kappa _ {1}=\mu _ {1} \cr
    & \kappa _ {2}=\mu _ {2} \cr
    & \kappa _ {3}=\mu _ {3} \cr
    & \kappa _ {4}=\mu _ {4}-3 \mu _ {2}^{2} \cr
    & \kappa _ {5}=\mu _ {5}-10 \mu _ {3} \mu _ {2} \cr
    & \kappa _ {6}=\mu _ {6}-15 \mu _ {4} \mu _ {2}-10 \mu _ {3}^{2}+30 \mu _ {2}^{3} .
    \end{aligned}
$$

We see that the first three cumulants correspond to the central moments, but higher cumulants are polynomial functions of the central moments.

Inverting, we can also express the central moments in terms of the cumulants, for example, the $4^{t h}$ through $6^{t h}$ are as follows.

$$
    \begin{aligned}
    & \mu _ {4}=\kappa _ {4}+3 \kappa _ {2}^{2} \cr
    & \mu _ {5}=\kappa _ {5}+10 \kappa _ {3} \kappa _ {2} \cr
    & \mu _ {6}=\kappa _ {6}+15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}+15 \kappa _ {2}^{3} .
    \end{aligned}
$$

**Proof.**
The cumulants are related to the central moments. We can calculate that

$$
    \begin{aligned}
    & K^{(1)}(t)=\frac{M^{(1)}(t)}{M(t)} \cr
    & K^{(2)}(t)=\frac{M^{(2)}(t)}{M(t)}-\left(\frac{M^{(1)}(t)}{M(t)}\right)^{2}
    \end{aligned}
$$

so $\kappa _ {1}=\mu _ {1}$ and $\kappa _ {2}=\mu _ {2}^{\prime}-\mu _ {1}^{2}=\mu _ {2}$.

**Note (addendum).** Mathematical completion (complete proof of $\kappa _ {1}, \ldots, \kappa _ {6}$, inverse formulas $\mu _ {4}, \mu _ {5}, \mu _ {6}$, and contrast with non-additivity of $\mu _ {4}$): Assume $M _ {X}(t) \lt \infty$ on $(-t _ {0}, t _ {0})$ ($t _ {0} \gt 0$; or $𝔼\vert X\vert^{6} \lt \infty$, defining cumulants up to order ${6}$ from the ${6}\text{th}$-order Taylor expansion of $\log C _ {X}$ in Bobkov, Chistyakov, and Götze (2023, Proposition 4.1.1) and Bobkov, Chistyakov, and Götze (2023, Lemma 4.1.2)). The printed proof derives only $\kappa _ {1}$ and $\kappa _ {2}$. To derive all orders cleanly in terms of central moments, center $X$ by setting $\widetilde{X} := X - \mu _ {1}$ ($\mu _ {1} = 𝔼[X]$). Then $M _ {\widetilde{X}}(t) = 𝔼[e^{t(X - \mu _ {1})}] = e^{-\mu _ {1}t}M _ {X}(t)$, so $K _ {X}(t) = \mu _ {1}t + K _ {\widetilde{X}}(t)$ for $\vert t\vert$ small; differentiating at $t = 0$ immediately yields $\kappa _ {1} = \mu _ {1} + 𝔼[\widetilde{X}] = \mu _ {1}$ and shift invariance $\kappa _ {r}(X) = \kappa _ {r}(\widetilde{X})$ for every $r \ge 2$. Since $𝔼[\widetilde{X}] = 0$ and $𝔼[\widetilde{X}^{r}] = \mu _ {r}$ ($r \ge 2$), Taylor's theorem (Theorem A.15) gives $M _ {\widetilde{X}}(t) = 1 + u(t)$ where $u(t) := \frac{\mu _ {2}}{2}t^{2} + \frac{\mu _ {3}}{6}t^{3} + \frac{\mu _ {4}}{24}t^{4} + \frac{\mu _ {5}}{120}t^{5} + \frac{\mu _ {6}}{720}t^{6} + o(t^{6})$. Because $u(t) = O(t^{2})$, $u(t)^{4} = O(t^{8})$, so $\log(1 + u) = u - \frac{u^{2}}{2} + \frac{u^{3}}{3} + o(t^{6})$. Computing $u^{2} = \frac{\mu _ {2}^{2}}{4}t^{4} + \frac{\mu _ {2}\mu _ {3}}{6}t^{5} + (\frac{\mu _ {2}\mu _ {4}}{24} + \frac{\mu _ {3}^{2}}{36})t^{6} + o(t^{6})$ and $u^{3} = \frac{\mu _ {2}^{3}}{8}t^{6} + o(t^{6})$, substituting into $K _ {\widetilde{X}}(t) = u - \frac{u^{2}}{2} + \frac{u^{3}}{3} + o(t^{6})$, and multiplying the coefficient of $t^{r}$ by $r!$ yields $\kappa _ {2} = 2!(\frac{\mu _ {2}}{2}) = \mu _ {2}$, $\kappa _ {3} = 3!(\frac{\mu _ {3}}{6}) = \mu _ {3}$, $\kappa _ {4} = 24(\frac{\mu _ {4}}{24} - \frac{\mu _ {2}^{2}}{8}) = \mu _ {4} - 3\mu _ {2}^{2}$, $\kappa _ {5} = 120(\frac{\mu _ {5}}{120} - \frac{\mu _ {2}\mu _ {3}}{12}) = \mu _ {5} - 10\mu _ {3}\mu _ {2}$, and $\kappa _ {6} = 720(\frac{\mu _ {6}}{720} - \frac{\mu _ {2}\mu _ {4}}{48} - \frac{\mu _ {3}^{2}}{72} + \frac{\mu _ {2}^{3}}{24}) = \mu _ {6} - 15\mu _ {4}\mu _ {2} - 10\mu _ {3}^{2} + 30\mu _ {2}^{3}$. Conversely, writing $K _ {\widetilde{X}}(t) = w(t) + o(t^{6})$ with $w(t) := \sum _ {r=2}^{6}\kappa _ {r}\frac{t^{r}}{r!} = O(t^{2})$ in $M _ {\widetilde{X}}(t) = \exp(K _ {\widetilde{X}}(t)) = 1 + w + \frac{w^{2}}{2} + \frac{w^{3}}{6} + o(t^{6})$ gives $\mu _ {4} = 24(\frac{\kappa _ {4}}{24} + \frac{\kappa _ {2}^{2}}{8}) = \kappa _ {4} + 3\kappa _ {2}^{2}$, $\mu _ {5} = 120(\frac{\kappa _ {5}}{120} + \frac{\kappa _ {2}\kappa _ {3}}{12}) = \kappa _ {5} + 10\kappa _ {3}\kappa _ {2}$, and $\mu _ {6} = 720(\frac{\kappa _ {6}}{720} + \frac{\kappa _ {2}\kappa _ {4}}{48} + \frac{\kappa _ {3}^{2}}{72} + \frac{\kappa _ {2}^{3}}{48}) = \kappa _ {6} + 15\kappa _ {4}\kappa _ {2} + 10\kappa _ {3}^{2} + 15\kappa _ {2}^{3}$. Note how cumulant additivity (`Definition (2.24 cumulants)`) contrasts with central moments at order $r \ge 4$: for independent $X, Y$ with $𝔼\vert X\vert^{4}, 𝔼\vert Y\vert^{4} \lt \infty$, $\kappa _ {4}(X + Y) = \kappa _ {4}(X) + \kappa _ {4}(Y)$, whereas $\mu _ {4}(X + Y) = \kappa _ {4}(X + Y) + 3(\mu _ {2}(X) + \mu _ {2}(Y))^{2} = \mu _ {4}(X) + \mu _ {4}(Y) + 6\mu _ {2}(X)\mu _ {2}(Y)$.

**Note.** Before listing the identities, the text differentiates log M twice and identifies the first two cumulants. It gives the higher orders and the inverse formulas without further derivation. Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1294-1317; proof lines 1284-1293; manuscript p. 50-51.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L88-L103). Also: [`result_2_24_cumulants_central_moments_inv`](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L105-L120)
