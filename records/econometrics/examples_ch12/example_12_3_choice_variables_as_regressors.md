[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.3 choice variables as regressors)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Choice Variables as Regressors.** Take the classic wage equation

$$
    \log (\mathit{wage})=\beta \mathit{education}+e
$$

with $\beta$ the average causal effect of education on wages. If wages are affected by unobserved ability, and individuals with high ability self-select into higher education, then $e$ contains unobserved ability, so *education* and $e$ will be positively correlated. Hence *education* is endogenous. The positive correlation means that the linear projection coefficient $\beta^{\ast}$ will be upward biased relative to the structural coefficient $\beta$. Thus least squares (which is estimating the projection coefficient) will tend to over-estimate the causal effect of education on wages.

This type of endogeneity occurs generally when $Y$ and $X$ are both choices made by an economic agent, even if they are made at different points in time.

Generally, when both the dependent variable and a regressor are choice variables made by the same agent, the variables should be treated as endogenous.

This example was illustrated back in Figure 2.8 which displayed the joint distribution of wages and education of the population of Jennifers and Georges. In Figure 2.8, the plotted Average Causal Effect is the structural impact (on average in the population) of college education on wages. The plotted regression line has a larger slope, as it adds the endogeneity bias due to the fact that education is a choice variable.

**Note (addendum).** Mathematical completion: Formalizing via omitted latent ability $A$ (Griliches (1977, Section 2)), suppose $\log(\mathit{wage}) = \alpha + \beta\thinspace\mathit{education} + \gamma A + u$ with $\mathop{\mathrm{Var}}\nolimits(\mathit{education}) \gt 0$ and $\mathop{\mathrm{Cov}}\nolimits(\mathit{education}, u) = 0$, so $e = \alpha + \gamma A + u$. By `Result (12.2 inconsistency and endogeneity bias of OLS)`, the bivariate linear projection slope equals $\beta^{\ast} = \beta + \gamma\frac{\mathop{\mathrm{Cov}}\nolimits(\mathit{education}, A)}{\mathop{\mathrm{Var}}\nolimits(\mathit{education})}$, which strictly exceeds $\beta$ whenever ability raises wages (${\gamma \gt 0}$) and higher-ability agents self-select into more schooling ($\mathop{\mathrm{Cov}}\nolimits(\mathit{education}, A) \gt 0$).

**Note.** Illustrates upward ability bias in a log-wage regression when schooling is chosen by the individual. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 154-166; manuscript p. 335.

**Note (references).** (1) Griliches, Zvi (1977): “Estimating the returns to schooling: Some econometric problems,” *Econometrica*, 45, 1-22. · [DOI 10.2307/1913285](https://doi.org/10.2307/1913285)
