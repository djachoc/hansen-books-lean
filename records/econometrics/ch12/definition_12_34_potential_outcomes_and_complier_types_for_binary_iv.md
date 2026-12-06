[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.34 potential outcomes and complier types for binary IV)

**Depends on:** none

**Statement.**
We will restrict attention to the case that the endogenous regressor $X$ and excluded instrument $Z$ are binary variables. We write the model as a pair of potential outcome functions. The dependent variable $Y$ is a function of the regressor and an unobservable vector $U, Y=h(X, U)$, and the endogenous regressor $X$ is a function of the instrument $Z$ and $U, X=g(Z, U)$. By specifying $U$ as a vector there is no loss of generality in letting both equations depend on $U$.

In this framework the outcomes are determined by the random vector $U$ and the exogenous instrument $Z$. This determines $X$ which determines $Y$. To put this in the context of the college proximity example the variable $U$ is everything specific about an individual. Given college proximity $Z$ the person decides to attend college or not. The person's wage is determined by the individual attributes $U$ as well as college attendence $X$ but is not directly affected by college proximity $Z$.

We can omit the random variable $U$ from the notation as follows. An individual has a realization $U$. We then set $Y(x)=h(x, U)$ and $X(z)=g(z, U)$. Also, given a realization $Z$ the observables are $X=X(Z)$ and $Y=Y(X)$.

In this model the causal effect of college for an individual is $C=Y(1)-Y(0)$. As discussed in Section 2.30, this is individual-specific and random.

We would like to learn about the distribution of the causal effects, or at least features of the distribution. A common feature of interest is the average treatment effect (ATE)

$$
    \mathrm{ATE}=𝔼[C]=𝔼[Y(1)-Y(0)] .
$$

This, however, it typically not feasible to estimate allowing for endogenous $X$ without strong assumptions (such as that the causal effect $C$ is constant across individuals). The treatment effect literature has explored what features of the distribution of $C$ can be estimated.

One particular feature of interest emphasized by Imbens and Angrist (1994) is the local average treatment effect (LATE). Roughly, this is the average effect upon those effected by the instrumental variable. To understand LATE, consider the college proximity example. In the potential outcomes framework each person is fully characterized by their individual unobservable $U$. Given $U$, their decision to attend college is a function of the proximity indicator $Z$. For some students, proximity has no effect on their decision. For other students, it has an effect in the specific sense that given $Z=1$ they choose to attend college while if $Z=0$ they choose to not attend. We can summarize the possibilites with the following chart which is based on labels developed by Angrist, Imbens and Rubin (1996).

$$
    \begin{array}{ccc}
    & X(0)=0 & X(0)=1 \cr
    X(1)=0 & \text { Never Takers } & \text { Defiers } \cr
    X(1)=1 & \text { Compliers } & \text { Always Takers }
    \end{array}
$$

The columns indicate the college attendence decision given $Z=0$ (not close to a college). The rows indicate the college attendence decision given $Z=1$ (close to a college). The four entries are labels for the four types of individuals based on these decisions. The upper-left entry are the individuals who do not attend college regardless of $Z$. They are called "Never Takers". The lower-right entry are the individuals who conversely attend college regardless of $Z$. They are called "Always Takers". The bottom left are the individuals who only attend college if they live close to one. They are called "Compliers". The upper right entry is a bit of a challenge. These are individuals who attend college only if they do not live close to one. They are called "Dediers". Imbens and Angrist discovered that to identify the parameters of interest we need to assume that there are no Dediers, or equivalently that $X(1) \geq X(0)$. They call this a "monotonicity" condition - increasing the instrument does not decrease $X$ for any individual.

**Note (addendum).** Mathematical completion: In the Rubin–Neyman / `Causalean` potential-outcomes formalism (Imbens and Angrist (1994, Section 2); Angrist, Imbens, and Rubin (1996, Section 2)), note two printed typos in the last paragraph ('Dediers' twice; read 'Defiers'), and observe that writing $X(z) = g(z, U) \in \lbrace0, 1\rbrace$ and $Y(x) = h(x, U) \in ℝ$ as functions of $(x, U)$ and $(z, U)$ for a single unit-level random element $U : \Omega \to 𝒰$ bundles two distinct substantive causal assumptions: (1) *Stable Unit Treatment Value Assumption (SUTVA)*—unit $i$'s potential treatment $X _ {i}(z)$ and potential outcome $Y _ {i}(x, z)$ do not depend on other units' instrument or treatment assignments; and (2) *Instrument Exclusion Restriction*$\text{—}Y _ {i}(x, 1) = Y _ {i}(x, 0) =: Y _ {i}(x)$ for each $x \in \lbrace0, 1\rbrace$, i.e., $Z$ has zero direct causal effect on $Y$ holding $X$ fixed! Measurability of $(Y(0), Y(1), X(0), X(1))$ on $(\Omega, ℱ, ℙ)$ partitions $\Omega$ into four pairwise disjoint $ℱ$-measurable principal strata: Never-Takers $\lbrace X(0) = 0, X(1) = 0\rbrace$, Always-Takers $\lbrace X(0) = 1, X(1) = 1\rbrace$, Compliers $\lbrace X(0) = 0, X(1) = 1\rbrace$, and Defiers $\lbrace X(0) = 1, X(1) = 0\rbrace$.

**Note.** Formulates potential outcomes $Y(x) = h(x, U)$ and $X(z) = g(z, U)$ for binary $(X, Z)$, individual causal effect $C = Y(1) - Y(0)$, ATE, and the Angrist-Imbens-Rubin (1996) classification into Never Takers, Always Takers, Compliers, and Defiers, together with monotonicity $X(1) \geq X(0)$. Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2426-2452; manuscript p. 382-383.

**Note (references).** (1) Angrist, Joshua D., Guido W. Imbens, and Donald B. Rubin (1996): “Identification of causal effects using instrumental variables,” *Journal of the American Statistical Association*, 91, 444-455. · [DOI 10.1080/01621459.1996.10476902](https://doi.org/10.1080/01621459.1996.10476902) (2) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620)
