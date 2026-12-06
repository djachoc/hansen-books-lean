[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.12 parsimonious models)

**Depends on:** Definition (28.12 true models and model selection rule)

**Statement.**
Following this line of reasoning, it is useful to draw a distinction between true and parsimonious models. We define the set of **parsimonious models** $\overline{ℳ}^{0} \subset \overline{ℳ}^{\ast}$ as the set of true models with the fewest number of parameters. When the models in $\overline{ℳ}^{\ast}$ are nested then $\overline{ℳ}^{0}$ will be a singleton. In the regression example with $\beta _ {2}=0$ then $ℳ _ {1}$ is the unique parsimonious model among $\left\lbrace ℳ _ {1}, ℳ _ {2}\right\rbrace$. We introduce a stronger consistency definition for procedures which asymptotically select parsimonious models.

**Note (addendum).** Mathematical completion: Formally, $\overline{ℳ}^{0} := \lbrace ℳ _ {m} \in \overline{ℳ}^{\ast} : K _ {m} = \min _ {ℳ _ {j} \in \overline{ℳ}^{\ast}}K _ {j}\rbrace$, which is nonempty if and only if $\overline{ℳ}^{\ast} \ne \varnothing$. When $\overline{ℳ}^{\ast}$ contains non-nested intersecting models, $\overline{ℳ}^{0}$ can contain multiple models sharing the minimal dimension (for example, $Y = \alpha + X _ {1}\beta _ {1} + e$ and $Y = \alpha + X _ {2}\beta _ {2} + e$ both have $K = 2$ Slope+Intercept parameters and both lie in $\overline{ℳ}^{0}$ when $\beta _ {1} = \beta _ {2} = 0$).

**Note.** Defines the subset $\overline{ℳ}^0 \subset \overline{ℳ}^\ast$ of true models having minimal parameter dimension. Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 588-588; manuscript p. 884.
