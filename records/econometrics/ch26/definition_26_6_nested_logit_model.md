[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.6 nested logit model)

**Depends on:** Definition 26.2, Definition (26.3 dissimilarity parameter), Definition (26.4 conditional logit model)

**Statement.**
The nested logit model circumvents the IIA problem described in the previous section by separating the alternatives into groups. Alternatives within groups are allowed to be correlated but are assumed uncorrelated across groups.

The model posits that there are $J$ groups each with $K _ {j}$ alternatives. We use $j$ to denote the group, $k$ to denote the alternative within a group, and " $j k$ " to denote a specific alternative. Let $W$ denote individual-specific regressors and $X _ {j k}$ denote regressors which vary by alternative. The utility of the $j k^{t h}$ alternative is a function of the regressors plus an error:

$$
    U _ {j k}^{\ast}=W^{\prime} \beta _ {j k}+X _ {j k}^{\prime} \gamma+\varepsilon _ {j k} . \qquad (26.12)
$$

The model assumes that the individual selects the alternative $j k$ with the highest utility $U _ {j k}^{\ast}$.

McFadden's **Nested Logit** model assumes that the errors have the following GEV joint distribution

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {j=1}^{J}\left[\sum _ {k=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right)\right]^{\tau _ {j}}\right) . \qquad (26.13)
$$

This is a generalization of the GEV distribution (26.3). The distribution (26.13) is the product of $J$ GEV distributions (26.3) each with dissimilarity parameter $\tau _ {j}$, which means that the errors within each group are GEV distributed with dissimilarity parameter $\tau _ {j}$. Across groups the errors are independent. When $\tau _ {j}=1$ for all $j$ the errors are mutually independent and the joint model equals conditional logit. When $\tau _ {j}\lt1$ for some $j$ the errors within group $j$ are correlated but not with the other errors. If a group has a single alternative its dissimilarity parameter is not identified so should be set to one.

The nested logit model (26.12)-(26.13) is structurally identical to the conditional logit model except that the error distribution is (26.13) instead of (26.3). The coefficients $\beta _ {j k}$ and $\gamma$ have the same interpretation as in the conditional logit model.

Only the differences between the coefficients $\beta _ {j k}$ are identified. Identification is achieved by setting one alternative $j k$ as the base alternative. If the coefficients $\beta _ {j}$ are constrained to vary by by group then identification is achieved by setting a base group. The scale of the coefficients is not identified separately from the scaling of the errors implicit in the GEV distribution (26.13).

**Referenced equations:**

$$
    F\left(\varepsilon _ {1}, \varepsilon _ {2}, \ldots, \varepsilon _ {J}\right)=\exp \left(-\left[\sum _ {j=1}^{J} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right)\right]^{\tau}\right) \qquad (26.3)
$$

**Note (addendum).** Mathematical completion: Because the nested GEV distribution (26.13) factors as $F(\varepsilon _ {11}, \dots, \varepsilon _ {JK _ {J}}) = \prod _ {j=1}^{J} F _ {j}(\varepsilon _ {j1}, \dots, \varepsilon _ {jK _ {j}})$ where $F _ {j}(\varepsilon _ {j1}, \dots, \varepsilon _ {jK _ {j}}) = \exp\bigl(-\bigl[\sum _ {k=1}^{K _ {j}}\exp(-\varepsilon _ {jk}/\tau _ {j})\bigr]^{\tau _ {j}}\bigr)$, the error subvectors across distinct nests $j \ne \ell$ are mutually independent ($\mathop{\mathrm{corr}}\nolimits(\varepsilon _ {jk}, \varepsilon _ {\ell m}) = 0$), while within nest $j$ (`Definition 26.2` and `Definition (26.3 dissimilarity parameter)`): (1) for $K _ {j} \ge 2$, $0 \lt \tau _ {j} \le 1$ is *necessary and sufficient* for $F _ {j}$—and hence $F$—to be a valid multivariate CDF consistent with global random utility maximization (McFadden (1978, Theorem 1); Daly and Zachary (1978); Börsch-Supan (1990)), with within-nest correlation $\mathop{\mathrm{corr}}\nolimits(\varepsilon _ {jk}, \varepsilon _ {jm}) = 1 - \tau _ {j}^{2} \in [0, 1)$ ($k \ne m$); if $\tau _ {j} \gt 1$, the bivariate marginal density inside nest $j$ takes negative values in the upper tail and choice probabilities can violate global RUM monotonicity. (2) For a degenerate singleton nest $K _ {j} = 1$, $\bigl[\exp(-\varepsilon _ {j1}/\tau _ {j})\bigr]^{\tau _ {j}} = \exp(-\varepsilon _ {j1})$ for every $\tau _ {j} \gt 0$, so $\tau _ {j}$ drops out of (26.13) identically and is normalized to $\tau _ {j} = 1$. (3) Identification of $\tau _ {j} \in (0, 1]$ on a nest with $K _ {j} \ge 2$ additionally requires within-nest covariate variation in $\mu _ {jk} - \mu _ {j1}$ (either via alternative-varying $X _ {jk}'\gamma$ with ${\gamma \ne 0}$ or via alternative-specific slopes $\beta _ {jk} \ne \beta _ {j1}$ on non-constant $W$): if $\mu _ {jk} = \alpha _ {jk} + W'\beta _ {j}$ has only alternative-specific intercepts and group-common slopes on $W$, then $\bigl(\sum _ {k=1}^{K _ {j}}\exp(\mu _ {jk}/\tau _ {j})\bigr)^{\tau _ {j}} = \exp(W'\beta _ {j})\bigl(\sum _ {k=1}^{K _ {j}}\exp(\alpha _ {jk}/\tau _ {j})\bigr)^{\tau _ {j}}$ absorbs $\tau _ {j}$ into the intercepts and leaves $\tau _ {j}$ unidentified.

**Note.** Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 258-276, 287-287; manuscript p. 837-838.

**Note (references).** (1) Börsch-Supan, Axel (1990): “On the compatibility of nested logit models with utility maximization,” *Journal of Econometrics*, 43, 373-388. · [DOI 10.1016/0304-4076(90)90126-e](https://doi.org/10.1016/0304-4076%2890%2990126-e) (2) Daly, Andrew and Stanley Zachary (1978): “Improved multiple choice models,” in David A. Hensher and M. Quasim Dalvi (editors) *Determinants of Travel Choice*, Saxon House. · [Containing volume ISBN 0-566-00184-5](https://openlibrary.org/isbn/0566001845) (3) McFadden, Daniel (1978): “Modeling the choice of residential location,” in A. Karlgvist (editor) *Spatial Interaction Theory and Residential Location*, 75-96, North-Holland. · [Containing volume ISBN 0-444-85182-8](https://openlibrary.org/isbn/0444851828) (*Spatial Interaction Theory and Planning Models*)
