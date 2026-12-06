[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.34 pandemic face-mask mandate compliers and defiers)

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
As another example, suppose we are interested in the effect of wearing a face mask $X$ on health $Y$ during a virus pandemic. Wearing a face mask is a choice made by the individual so should be viewed as endogenous. For an instrument $Z$ consider a government policy that requires face masks to be worn in public. The "Compliers" are those who wear a face mask if there is a policy but otherwise do not. The "Deniers" are those who do the converse. That is, these individuals would have worn a face mask based on the evidence of a pandemic but rebel against a government policy. Once again, identification requires that there are no Deniers.

**Note (addendum).** Mathematical completion: Note the terminology variant in this passage ('Deniers' twice for the `[X(1) = 0, X(0) = 1]` stratum called 'Defiers' in `Definition (12.34 potential outcomes and complier types for binary IV)`). Beyond monotonicity $ℙ(X(1) \lt X(0)) = 0$, infectious-disease policy applications face two additional `Causalean` requirements implicit in `Definition (12.34 potential outcomes and complier types for binary IV)` and `Assumption 12.3`: (1) *SUTVA / no-interference failure under contagion*—other individuals' mask wearing induced by the mandate $Z = 1$ directly reduces a Never-Taker's or Always-Taker's viral exposure, violating $Y _ {i}(x, 1) = Y _ {i}(x, 0)$ (exclusion fails via general-equilibrium/spillover transmission!); and (2) *Endogenous policy timing*—mandates $Z$ enacted in response to local infection surges violate $U \perp Z$ unless conditioned on baseline epidemic state (`Frölich (2007, Theorem 1)`).

**Note.** Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2454-2454; manuscript p. 383.

**Note (references).** (1) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004)
