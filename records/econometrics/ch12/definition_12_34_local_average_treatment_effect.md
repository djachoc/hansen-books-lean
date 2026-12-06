[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.34 local average treatment effect)

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
We can distinguish the types in the table by the relative values of $X(1)-X(0)$. For Never-Takers and Always-Takers $X(1)-X(0)=0$, while for Compliers $X(1)-X(0)=1$.

We are interested in the causal effect $C=h(1, U)-h(0, U)$ of college on wages. The average causal effect (ACE) is its expectation $𝔼[Y(1)-Y(0)]$. To estimate the ACE we need observations of both $Y(0)$ and $Y(1)$ which means we need to observe some individuals who attend college and some who do not attend college. Consider the group "Never-Takers". They never attend college so we only observe $Y(0)$. It is thus impossible to estimate the ACE of college for this group. Similarly consider the group "Always-Takers". They always attend college so we only observe $Y(1)$ and again we cannot estimate the ACE of college for this group. The group for which we can estimate the ACE are the "Compliers". The ACE for this group is

$$
    \text { LATE }=𝔼[Y(1)-Y(0) \mid X(1)\gt X(0)] .
$$

Imbens and Angrist call this the **local average treatment effect (LATE)** as it is the average treatment effect for the sub-population whose endogenous regressor is affected by the instrument. Examining the definition, the LATE is the average causal effect of college attendence on wages for the sub-sample of individuals who choose to attend college if (and only if) they live close to one.

**Note (addendum).** Mathematical completion: Well-posedness of the conditional expectation $\mathrm{LATE} := 𝔼[Y(1) - Y(0) \mid X(1) \gt X(0)] = \frac{𝔼[(Y(1) - Y(0))\mathbb{1}\lbrace X(1) \gt X(0)\rbrace]}{ℙ(X(1) \gt X(0))}$ on $(\Omega, ℱ, ℙ)$ (`hansen_2022_probabilitystatistics :: Definition 4.14`) requires integrability $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$ (or at minimum $𝔼[\vert Y(1) - Y(0)\vert\mathbb{1}\lbrace X(1) \gt X(0)\rbrace] \lt \infty$) together with a strictly positive Complier share $ℙ(X(1) \gt X(0)) \gt 0$. Importantly, unlike a constant structural slope $\beta$, $\mathrm{LATE}$ is *instrument-dependent*: two valid binary instruments $Z^{(a)}$ and $Z^{(b)}$ define distinct Complier events $\lbrace X^{(a)}(1) \gt X^{(a)}(0)\rbrace$ and $\lbrace X^{(b)}(1) \gt X^{(b)}(0)\rbrace$ and hence distinct causal parameters whenever individual gains $C = Y(1) - Y(0)$ covary with latent resistance to treatment (in the Heckman and Vytlacil (2005, Section 3) marginal treatment effect representation $X(z) = \mathbb{1}\lbrace p(z) \ge V\rbrace$ with $V \sim \mathrm{Uniform}[0, 1]$, $\mathrm{LATE} = \frac{1}{p(1) - p(0)}\int _ {p(0)}^{p(1)}𝔼[Y(1) - Y(0) \mid V = v]\thinspace dv$).

**Note.** Defines the Imbens-Angrist (1994) local average treatment effect $\mathrm{LATE} = 𝔼[Y(1) - Y(0) \mid X(1) \gt X(0)]$ as the average causal effect for Compliers. Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2456-2464; manuscript p. 383.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Heckman, James J. and Edward Vytlacil (2005): “Structural equations, treatment effects, and econometric policy evaluation,” *Econometrica*, 73, 669-738. · [DOI 10.1111/j.1468-0262.2005.00594.x](https://doi.org/10.1111/j.1468-0262.2005.00594.x) (3) Imbens, Guido W. and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-475. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620) (4) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620)
