[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.7 firm-specific correlation in investment residuals)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Example (17.5 pooled residuals and firm-specific error component), Definition (17.7 fixed effect model)

**Statement.**
To illustrate, consider the entries in Table 17.1. The final column displays the pooled regression residuals $\widehat{e} _ {i t}$ for the first 13 observations which we interpret as estimates of the error $e _ {i t}=u _ {i}+\varepsilon _ {i t}$. As described before, what is particularly striking about the residuals is that they are all strongly negative for firm \#209, clustering around -0.25. We can interpret this as an estimate of $u _ {i}$ for this firm. Examining the values of the regressor $Q$ for the two firms we can see that firm \#209 has very large values (in all time periods) for $Q$. (The average value $\bar{Q} _ {i}$ for the two firms appears in the seventh column.) Thus it appears (though we are only looking at two observations) that $u _ {i}$ and $Q _ {i t}$ are correlated. It is not reasonable to infer too much from these limited observations, but the relevance is that such correlation violates strict mean independence.

**Note (addendum).** Mathematical completion: Because $\widehat{e} _ {it} = I _ {it} - X _ {it}^{\prime}\widehat{\beta} _ {\mathrm{pool}} = u _ {i} + \varepsilon _ {it} - X _ {it}^{\prime}(\widehat{\beta} _ {\mathrm{pool}} - \beta)$, the average pooled residual for firm $i$ estimates $u _ {i} - \bar{X} _ {i}^{\prime}(\widehat{\beta} _ {\mathrm{pool}} - \beta)$ rather than $u _ {i}$ directly when $\widehat{\beta} _ {\mathrm{pool}}$ is biased; nevertheless, under the null of strict mean independence (17.2) we would have $\widehat{\beta} _ {\mathrm{pool}} \xrightarrow{p} \beta$ and $𝔼[\bar{Q} _ {i}\bar{e} _ {i}] = 0$, so systematic dependence between $\bar{Q} _ {i}$ and firm-mean pooled residuals contradicts (17.2).

**Note.** Section 17.7 Fixed Effect Model. Source passage: Ch_17/Ch_17.md, lines 346-346; manuscript p. 607-608.
