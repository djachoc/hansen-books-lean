[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.8 rank condition and identification of structural parameters from reduced form)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators), Definition (12.8 parameter identification)

**Regime.** population moments satisfying Definition 12.1(1)-(2), i.e. E[Ze] = 0 and E[ZZ'] > 0

**Delivers.** equivalence of rank(Gamma_bar) = k, rank(E[ZX']) = k, and rank(Gamma_22) = k_2, and closed-form recovery of beta

**Statement.**
$\beta$ is identified if $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma})=k$, which is true if and only if $\mathop{\mathrm{rank}}\nolimits\left(\Gamma _ {22}\right)=k _ {2}$ (by the upper-diagonal structure of $\bar{\Gamma}$ ). Thus the key to identification of the model rests on the $\ell _ {2} \times k _ {2}$ matrix $\Gamma _ {22}$ in (12.10). To see this, recall the reduced form relationships (12.14)-(12.15). We can see that $\beta _ {2}$ is identified from (12.15) alone, and the necessary and sufficient condition is $\mathop{\mathrm{rank}}\nolimits\left(\Gamma _ {22}\right)=k _ {2}$. If this is satisfied then the solution equals $\beta _ {2}=\left(\Gamma _ {22}^{\prime} \Gamma _ {22}\right)^{-1} \Gamma _ {22}^{\prime} \lambda _ {2} . \beta _ {1}$ is identified from this and (12.14), with the explicit solution $\beta _ {1}=\lambda _ {1}-\Gamma _ {12}\left(\Gamma _ {22}^{\prime} \Gamma _ {22}\right)^{-1} \Gamma _ {22}^{\prime} \lambda _ {2}$. In the just-identified case $\left(\ell _ {2}=k _ {2}\right)$ these equations simplify as $\beta _ {2}=\Gamma _ {22}^{-1} \lambda _ {2}$ and $\beta _ {1}=\lambda _ {1}-\Gamma _ {12} \Gamma _ {22}^{-1} \lambda _ {2}$.

**Referenced equations:**

$$
    Y _ {2}=\Gamma^{\prime} Z+u _ {2}=\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2} \qquad (12.10)
$$

$$
    \begin{aligned}
    & \lambda _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}  \qquad (12.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \lambda _ {2}=\Gamma _ {22} \beta _ {2}  \qquad (12.15)\cr
    & u _ {1}=u _ {2}^{\prime} \beta _ {2}+e .
    \end{aligned}
$$

$$
    \lambda=\bar{\Gamma} \beta \qquad (12.16)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right) & =k . \qquad (12.7)
    \end{aligned}
$$

**Proof.**
We are interested in the structural parameter $\beta$. It relates to $(\lambda, \Gamma)$ through (12.16). $\beta$ is identified if it uniquely determined by this relation. This is a set of $\ell$ equations with $k$ unknowns with $\ell \geq k$. From linear algebra we know that there is a unique solution if and only if $\bar{\Gamma}$ has full rank $k$.

$$
    \mathop{\mathrm{rank}}\nolimits(\bar{\Gamma})=k . \qquad (12.22)
$$

Under (12.22) $\beta$ can be uniquely solved from (12.16). If (12.22) fails then (12.16) has fewer equations than coefficients so there is not a unique solution.

We can write $\bar{\Gamma}=𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z X^{\prime}\right]$. Combining this with (12.16) we obtain

$$
    𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {1}\right]=𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z X^{\prime}\right] \beta
$$

or

$$
    𝔼\left[Z Y _ {1}\right]=𝔼\left[Z X^{\prime}\right] \beta
$$

which is a set of $\ell$ equations with $k$ unknowns. This has a unique solution if (and only if)

$$
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right)=k \qquad (12.23)
$$

which was listed in (12.7) as a condition of Definition 12.1. (Indeed, this is why it was listed as part of the definition.) We can also see that (12.22) and (12.23) are equivalent ways of expressing the same requirement. If this condition fails then $\beta$ will not be identified. The condition (12.22)-(12.23) is called the **relevance condition**.

It is useful to have explicit expressions for the solution $\beta$. The easiest case is when $\ell=k$. Then (12.22) implies $\bar{\Gamma}$ is invertible so the structural parameter equals $\beta=\bar{\Gamma}^{-1} \lambda$. It is a unique solution because $\bar{\Gamma}$ and $\lambda$ are unique and $\bar{\Gamma}$ is invertible.

When $\ell\gt k$ we can solve for $\beta$ by applying least squares to the system of equations $\lambda=\bar{\Gamma} \beta$. This is $\ell$ equations with $k$ unknowns and no error. The least squares solution is $\beta=\left(\bar{\Gamma}^{\prime} \bar{\Gamma}\right)^{-1} \bar{\Gamma}^{\prime} \lambda$. Under (12.22) the matrix $\bar{\Gamma}^{\prime} \bar{\Gamma}$ is invertible so the solution is unique.

**Note (addendum).** Mathematical completion: Assume $(Y _ {1}, Y _ {2}, Z)$ has finite second moments ($𝔼[Y _ {1}^{2}], 𝔼\Vert Y _ {2}\Vert^{2}, 𝔼\Vert Z\Vert^{2} \lt \infty$) and satisfies parts (12.5)–(12.6) of `Definition 12.1` ($𝔼[Z e] = 0$ and $𝑸 _ {ZZ} := 𝔼[ZZ^{\prime}] \gt 0$). Complete proof of the four equivalent rank characterizations and uniqueness: (1) *Moment-system identification*: Under $𝔼[Z(Y _ {1} - X^{\prime}\beta)] = 0$, any observationally equivalent structural parameter $\widetilde{\beta} \in ℝ^{k}$ satisfying $𝔼[Z(Y _ {1} - X^{\prime}\widetilde{\beta})] = 0$ obeys $𝑸 _ {ZX}(\widetilde{\beta} - \beta) = 0$ where $𝑸 _ {ZX} := 𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$. By the rank-nullity theorem, $\ker(𝑸 _ {ZX}) = \lbrace0\rbrace \iff \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ (conversely, if $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) \lt k$ and no further restrictions are placed on $(e, u _ {2})$ beyond $𝔼[Z e] = 0$, choosing any $d \in \ker(𝑸 _ {ZX}) \setminus \lbrace0\rbrace$ sets $\widetilde{\beta} := \beta + d \neq \beta$ and $\widetilde{e} := e - X^{\prime}d$ with $𝔼[Z\widetilde{e}] = 𝔼[Ze] - 𝑸 _ {ZX}d = 0$, proving non-identification!). In particular, the order condition $\ell \ge k$ is necessary ONLY: for $k _ {1} = 1, k _ {2} = 1, \ell _ {2} = 2$ ($\ell = 3 \gt k = 2$) with $Z = (1, Z _ {21}, Z _ {22})^{\prime}$, $\mathop{\mathrm{Cov}}\nolimits(Z _ {2}) = 𝑰 _ {2}$, and $Y _ {2} = 1 + u _ {2}$ independent of $Z _ {2}$ ($\Gamma _ {22} = 0$), $\ell \gt k$ holds yet $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = 1 \lt 2$ and every $\widetilde{\beta} _ {2} \in ℝ$ is observationally equivalent. (2) *Equivalence with* $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = k$: Since $\bar{\Gamma} = 𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ and $𝑸 _ {ZZ}^{-1} \in \mathrm{GL} _ {\ell}(ℝ)$, left multiplication by an invertible matrix preserves column-space dimension, so $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX})$. (3) *Equivalence with* $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$ *and partialled-out rank*: Since $\bar{\Gamma} = \bigl[\substack{𝑰 _ {k _ {1}}\cr 0}\mkern4mu \substack{\Gamma _ {12}\cr \Gamma _ {22}}\bigr]$ is block upper-triangular with invertible $(1, 1)$ block $𝑰 _ {k _ {1}}$, row reduction $\bigl[\substack{𝑰 _ {k _ {1}}\cr 0}\mkern4mu \substack{-\Gamma _ {12}\Gamma _ {22}^{+}\cr 𝑰 _ {\ell _ {2}}}\bigr]$ or direct kernel computation ($\bar{\Gamma}(d _ {1}^{\prime}, d _ {2}^{\prime})^{\prime} = 0 \iff d _ {1} = -\Gamma _ {12}d _ {2}$ and $\Gamma _ {22}d _ {2} = 0$) yields $\dim\ker(\bar{\Gamma}) = \dim\ker(\Gamma _ {22})$, hence $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = k _ {1} + \mathop{\mathrm{rank}}\nolimits(\Gamma _ {22})$ (Horn and Johnson (2012, Section 0.8.5)); moreover, by partitioned inversion of $𝑸 _ {ZZ} \gt 0$ (`Result (A.6 partitioned matrix inverse)`), $\Gamma _ {22} = 𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}}^{-1}𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}$ where $\widetilde{Z} _ {2} := Z _ {2} - 𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}Z _ {1}$ has $𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}} \gt 0$, so $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {\widetilde{Z} _ {2}Y _ {2}}) = k _ {2}$. (4) *Invariance of closed-form recovery under consistent overidentification*: Under $\lambda = \bar{\Gamma}\beta$ and $\mathop{\mathrm{rank}}\nolimits(\bar{\Gamma}) = k$, $\bar{\Gamma}^{\prime}𝑾\bar{\Gamma} \gt 0$ (`Theorem A.4`) for *every* symmetric positive-definite weight matrix $𝑾 \in ℝ^{\ell \times \ell}$, and $(\bar{\Gamma}^{\prime}𝑾\bar{\Gamma})^{-1}\bar{\Gamma}^{\prime}𝑾\lambda = (\bar{\Gamma}^{\prime}𝑾\bar{\Gamma})^{-1}\bar{\Gamma}^{\prime}𝑾\bar{\Gamma}\beta = \beta$ recovers the exact same $\beta$ whether $𝑾 = 𝑰 _ {\ell}$ (giving $(\bar{\Gamma}^{\prime}\bar{\Gamma})^{-1}\bar{\Gamma}^{\prime}\lambda$ in the proof) or $𝑾 = 𝑸 _ {Z Z}$ (giving the 2SLS population estimand $(𝑸 _ {X Z}𝑸 _ {Z Z}^{-1}𝑸 _ {Z X})^{-1}𝑸 _ {X Z}𝑸 _ {Z Z}^{-1}𝔼[Z Y _ {1}]$), whereas under misspecification $\lambda \notin \mathop{\mathrm{col}}\nolimits(\bar{\Gamma})$ different $𝑾 \gt 0$ define distinct pseudo-true projections.

**Note.** The derivation from $\lambda = \bar{\Gamma}\beta$ and $𝔼[ZY _ 1] = 𝔼[ZX']\beta$, including explicit solutions for $\ell = k$ and $\ell \gt k$, immediately precedes the summary statement. Section 12.8 Identification. Source passage: Ch_12/Ch_12.md, lines 446-446; proof lines 414-444; manuscript p. 340.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L498-L707)
