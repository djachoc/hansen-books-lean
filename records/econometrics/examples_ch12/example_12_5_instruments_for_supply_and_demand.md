[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.5 instruments for supply and demand)

**Depends on:** Definition 12.1, Example (12.3 supply and demand)

**Statement.**
**Supply and Demand.** An appropriate instrument for price $P$ in a demand equation is a variable $Z _ {2}$ which influences supply but not demand. Such a variable affects the equilibrium values of $P$ and $Q$ but does not directly affect price except through quantity. Variables which affect supply but not demand are typically related to production costs.

An appropriate instrument for price in a supply equation is a variable which influences demand but not supply. Such a variable affects the equilibrium values of price and quantity but only affects price through quantity.

**Note (addendum).** Mathematical completion: Augmented with an observable supply cost shifter $Z _ {2} \in ℝ$ (with $𝔼[Z _ {2}] = 0$, $\mathop{\mathrm{Var}}\nolimits(Z _ {2}) \gt 0$, and $𝔼[Z _ {2}e _ {1}] = 𝔼[Z _ {2}e _ {2}] = 0$), the demand-supply system of `Example (12.3 supply and demand)` becomes $Q = -\beta _ {1}P + e _ {1}$ (demand, excluding $Z _ {2}$) and $Q = \beta _ {2}P + \gamma _ {2}Z _ {2} + e _ {2}$ (supply, with $\gamma _ {2} \neq 0$ and $\beta _ {1} + \beta _ {2} \neq 0$). Solving for equilibrium yields the reduced form $P = \frac{-\gamma _ {2}}{\beta _ {1} + \beta _ {2}}Z _ {2} + \frac{e _ {1} - e _ {2}}{\beta _ {1} + \beta _ {2}}$ and $Q = \frac{\beta _ {1}\gamma _ {2}}{\beta _ {1} + \beta _ {2}}Z _ {2} + \frac{\beta _ {2}e _ {1} + \beta _ {1}e _ {2}}{\beta _ {1} + \beta _ {2}}$. Consequently, $Z _ {2}$ satisfies `Definition 12.1` for the demand equation: $𝔼[Z _ {2}e _ {1}] = 0$, $𝔼[Z _ {2}^{2}] \gt 0$, and $𝔼[Z _ {2}P] = \frac{-\gamma _ {2}}{\beta _ {1} + \beta _ {2}}\mathop{\mathrm{Var}}\nolimits(Z _ {2}) \neq 0$, so the IV ratio $\frac{𝔼[Z _ {2}Q]}{𝔼[Z _ {2}P]} = -\beta _ {1}$ uniquely identifies the demand slope while leaving the supply slope $\beta _ {2}$ unidentified unless a separate demand shifter $Z _ {1} \notin \text{supply}$ is available (Wright (1928, Appendix B)).

**Note.** Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 252-254; manuscript p. 337.

**Note (references).** (1) Wright, Philip G. (1928): *The Tariff on Animal and Vegetable Oils*, MacMillan.
