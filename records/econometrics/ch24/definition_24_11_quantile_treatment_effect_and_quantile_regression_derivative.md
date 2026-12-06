[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.11 quantile treatment effect and quantile regression derivative)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Statement.**
Recall that the treatment response model is $Y=h(D, X, U)$ where $Y$ is the outcome, $D$ is the treatment variable, $X$ are controls, and $U$ is an unobserved structural random error. For simplicity take the case that $D$ is binary. For concreteness let $Y$ be wage, $D$ college attendence, and $U$ unobserved ability.

In this framework, the causal effect of $D$ on $Y$ is

$$
    C(X, U)=h(1, X, U)-h(0, X, U) .
$$

In general this is heterogeneous. While the average causal effect is the expectation of this random variable, the **quantile treatment effect** is its $\tau^{th}$ conditional quantile

$$
    Q _ {\tau}(x)=ℚ _ {\tau}[C(X, U) \mid X=x] .
$$

From observational data we can estimate the quantile regression function

$$
    q _ {\tau}(d, x)=ℚ _ {\tau}[Y \mid D=d, X=x]=ℚ _ {\tau}[h(D, X, U) \mid D=d, X=x]
$$

and its implied effect of $D$ on $Y$ :

$$
    D _ {\tau}(x)=q _ {\tau}(1, x)-q _ {\tau}(0, x) .
$$

**Note (addendum).** Mathematical completion: Two structural distinctions are crucial for formalization: (1) *Overlap*: Well-posedness of both $q _ {\tau}(1, x)$ and $q _ {\tau}(0, x)$ at $X = x$ requires common support (positivity) $0 \lt ℙ[D = 1 \mid X = x] \lt 1$ for $P _ {X}$-a.e. $x$ so neither conditioning event $\lbrace D = d, X = x\rbrace$ ($d \in \lbrace0, 1\rbrace$) has conditional probability zero. (2) *Quantile of treatment effects vs difference of marginal potential-outcome quantiles*: Because $ℚ _ {\tau}$ is nonlinear, the $\tau$-quantile of individual gains $Q _ {\tau}(x) := ℚ _ {\tau}[h(1, X, U) - h(0, X, U) \mid X = x]$ defined here generally differs from the marginal quantile treatment effect $\Delta _ {\tau}(x) := ℚ _ {\tau}[h(1, X, U) \mid X = x] - ℚ _ {\tau}[h(0, X, U) \mid X = x]$ studied in Doksum (1974) and Chernozhukov and Hansen (2005); conditional independence $D \perp U \mid X$ and overlap alone suffice for $D _ {\tau}(x) = \Delta _ {\tau}(x)$, whereas equating $D _ {\tau}(x)$ to $Q _ {\tau}(x)$ additionally requires comonotonicity of $h(0, x, \cdot)$, $h(1, x, \cdot)$, and $C(x, \cdot)$ in scalar $U$ (`Assumption 24.1`; Heckman, Smith, and Clements (1997)).

**Note.** Section 24.11 Quantile Causal Effects. Source passage: Ch_24/Ch_24.md, lines 477-489, 493-503; manuscript p. 803.

**Note (references).** (1) Chernozhukov, Victor and Christian B. Hansen (2005): “An IV model of quantile treatment effects,” *Econometrica*, 73, 245-261. · [DOI 10.1111/j.1468-0262.2005.00570.x](https://doi.org/10.1111/j.1468-0262.2005.00570.x) (2) Doksum, Kjell (1974): “Empirical probability plots and statistical inference for nonlinear models in the two-sample case,” *The Annals of Statistics*, 2, 267-277. · [DOI 10.1214/aos/1176342662](https://doi.org/10.1214/aos/1176342662) (3) Heckman, James J., Jeffrey Smith, and Nancy Clements (1997): “Making the most out of programme evaluations and social experiments: Accounting for heterogeneity in programme impacts,” *The Review of Economic Studies*, 64, 487-535. · [DOI 10.2307/2971729](https://doi.org/10.2307/2971729)
