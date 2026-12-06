[Econometrics: records](../README.md) / [`ch26`](README.md)

### Theorem 26.2

**Depends on:** Definition 26.1, Definition (26.6 nested logit model), Theorem 26.1

**Regime.** Nested latent utility maximization U\_{jk}^* = mu\_{jk} + varepsilon\_{jk} with error vector following the nested GEV distribution (26.13); no moment condition.

**Delivers.** Factored response probabilities P\_{jk} = P\_{k&#124;j} P_j with within-group conditional logit probabilities P\_{k&#124;j} and group probabilities P_j.

**Statement.**
**Theorem 26.2** Assume the utility of alternative $j k$ is $U _ {j k}^{\ast}=\mu _ {j k}+\varepsilon _ {j k}$ and the error vector has distribution function (26.13). Then the response probabilities equal $P _ {j k}=P _ {k \mid j} P _ {j}$ where

$$
    P _ {k \mid j}=\frac{\exp \left(\mu _ {j k} / \tau _ {j}\right)}{\sum _ {m=1}^{K _ {j}} \exp \left(\mu _ {j m} / \tau _ {j}\right)}
$$

and

$$
    P _ {j}=\frac{\left(\sum _ {m=1}^{K _ {j}} \exp \left(\mu _ {j m} / \tau _ {j}\right)\right)^{\tau _ {j}}}{\sum _ {\ell=1}^{J}\left(\sum _ {m=1}^{K _ {\ell}} \exp \left(\mu _ {\ell m} / \tau _ {\ell}\right)\right)^{\tau _ {\ell}}} .
$$

**Referenced equations:**

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {j=1}^{J}\left[\sum _ {k=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right)\right]^{\tau _ {j}}\right) . \qquad (26.13)
$$

**Proof.**
The proof method is similar to that of Theorem 26.1. The joint distribution of the errors is

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {\ell=1}^{J}\left[\sum _ {m=1}^{K _ {\ell}} \exp \left(-\frac{\varepsilon _ {\ell m}}{\tau _ {\ell}}\right)\right]^{\tau _ {\ell}}\right) .
$$

The derivative with respect to $\varepsilon _ {j k}$ is

$$
    \begin{aligned}
    F _ {j k}\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right) & =\frac{\partial}{\partial \varepsilon _ {j k}} F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right) \cr
    & =\exp \left(-\sum _ {\ell=1}^{J}\left[\sum _ {m=1}^{K _ {\ell}} \exp \left(-\frac{\varepsilon _ {\ell m}}{\tau _ {\ell}}\right)\right]^{\tau _ {\ell}}\right)\left[\sum _ {m=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j m}}{\tau _ {j}}\right)\right]^{\tau _ {j}-1} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right) .
    \end{aligned}
$$

The event $Y _ {j k}=1$ occurs if $U _ {j k}^{\ast} \geq U _ {\ell m}^{\ast}$ for all $\ell$ and $m$, which occurs when $\varepsilon _ {\ell m} \leq \varepsilon _ {j k}+\mu _ {j k}-\mu _ {l m}$. Setting $I _ {j}=\sum _ {m=1}^{K _ {j}} \exp \left(\mu _ {j m} / \tau _ {j}\right)$ and $I=\sum _ {\ell=1}^{J} I _ {\ell}^{\tau _ {\ell}}$ we find that

$$
    \begin{aligned}
    ℙ\left[Y _ {j k}=1\right] & =\int _ {-\infty}^{\infty} F _ {j k}\left(v+\mu _ {j k}-\mu _ {11}, \ldots, v+\mu _ {j k}-\mu _ {J K _ {J}}\right) d v \cr
    & =\int _ {-\infty}^{\infty} \exp \left(-\sum _ {\ell=1}^{J}\left[\sum _ {m=1}^{K _ {\ell}} \exp \left(-\frac{v+\mu _ {j k}-\mu _ {\ell m}}{\tau _ {\ell}}\right)\right]^{\tau _ {\ell}}\right)\left[\sum _ {m=1}^{K _ {j}} \exp \left(-\frac{v+\mu _ {j k}-\mu _ {j m}}{\tau _ {j}}\right)\right]^{\tau _ {j}-1} \exp \left(-\frac{v}{\tau _ {j}}\right) d v \cr
    & =I _ {j}^{\tau _ {j}-1}\left(\exp \left(-\mu _ {j k}\right)\right)^{\frac{\tau _ {j}-1}{\tau _ {j}}} \int _ {-\infty}^{\infty} \exp \left(-\exp \left(-v-\mu _ {j k}\right) \sum _ {\ell=1}^{J} \mkern0mu I _ {\ell}^{\tau _ {\ell}}\right) \exp (-v) d v \cr
    & =\frac{\exp \left(\mu _ {j k} / \tau _ {j}\right) I _ {j}^{\tau _ {j}-1}}{I} \int _ {-\infty}^{\infty} \exp \left(-\exp \left(-v-\mu _ {j k}+\log I\right)\right) \exp \left(-v-\mu _ {j k}+\log I\right) d v \cr
    & =\frac{\exp \left(\mu _ {j k} / \tau _ {j}\right) I _ {j}^{\tau _ {j}-1}}{I}=P _ {k \mid j} P _ {j}
    \end{aligned}
$$

as claimed.

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {11}, \dots, \varepsilon _ {JK _ {J}}) \mid (W, X)$ follows (26.13) with $0 \lt \tau _ {\ell} \le 1$ for all $\ell = 1, \dots, J$ (so (26.13) has a strictly positive Lebesgue density on $ℝ^{N}$, $N := \sum _ {\ell=1}^{J} K _ {\ell}$, ensuring ties $\lbrace U _ {jk}^{\ast} = U _ {\ell m}^{\ast}\rbrace$ have probability zero and justifying Tonelli's theorem and the $(N-1)$-fold Fundamental Theorem of Calculus step in $ℙ[Y = jk] = \int _ {-\infty}^{\infty} F _ {jk}(v + \mu _ {jk} - \mu _ {11}, \dots, v + \mu _ {jk} - \mu _ {JK _ {J}})\thinspace dv$; in the text, $Y _ {jk} := \mathbb{1}\lbrace Y = jk\rbrace$ and $\mu _ {lm}$ denotes $\mu _ {\ell m}$). Supplying the intermediate exponent algebra in the display: for each $\ell$, $\sum _ {m=1}^{K _ {\ell}}\exp\bigl(-\frac{v + \mu _ {jk} - \mu _ {\ell m}}{\tau _ {\ell}}\bigr) = \exp\bigl(-\frac{v + \mu _ {jk}}{\tau _ {\ell}}\bigr)I _ {\ell}$, so raising to $\tau _ {\ell} \gt 0$ gives $\exp(-v - \mu _ {jk})I _ {\ell}^{\tau _ {\ell}}$ (summing to $\exp(-v - \mu _ {jk})I$), while at $\ell = j$ raising to $\tau _ {j} - 1$ and multiplying by $\exp(-v/\tau _ {j})$ gives $I _ {j}^{\tau _ {j}-1}\exp\bigl(-\frac{(\tau _ {j}-1)(v + \mu _ {jk}) + v}{\tau _ {j}}\bigr) = I _ {j}^{\tau _ {j}-1}\exp(\mu _ {jk}/\tau _ {j})\exp(-v - \mu _ {jk})$. Multiplying and dividing by $I \gt 0$ and changing variables to $u = v + \mu _ {jk} - \log I$ ($d u = d v$) evaluates the standard Gumbel density integral $\int _ {-\infty}^{\infty}\exp(-e^{-u})e^{-u}\thinspace du = 1$, leaving $\frac{\exp(\mu _ {jk}/\tau _ {j})I _ {j}^{\tau _ {j}-1}}{I} = \frac{\exp(\mu _ {jk}/\tau _ {j})}{I _ {j}}\cdot\frac{I _ {j}^{\tau _ {j}}}{I} = P _ {k \mid j}P _ {j}$. Defining the inclusive value $\mathrm{IV} _ {j} := \log I _ {j} = \log\bigl(\sum _ {m=1}^{K _ {j}}\exp(\mu _ {jm}/\tau _ {j})\bigr)$, nest probabilities take the upper-level logit form $P _ {j} = \frac{\exp(\tau _ {j}\mathrm{IV} _ {j})}{\sum _ {\ell=1}^{J}\exp(\tau _ {\ell}\mathrm{IV} _ {\ell})}$, overall expected maximum utility is $𝔼[\max _ {j,k} U _ {jk}^{\ast}] = \log\bigl(\sum _ {\ell=1}^{J}\exp(\tau _ {\ell}\mathrm{IV} _ {\ell})\bigr) + \gamma _ {\mathrm{Euler}}$, and for $\mu _ {jk} = w'\beta _ {jk} + x _ {jk}'\gamma$ the marginal effects are $\frac{\partial P _ {jk}}{\partial x _ {jk}} = \frac{\gamma}{\tau _ {j}}P _ {jk}\bigl(1 - (1 - \tau _ {j})P _ {k \mid j} - \tau _ {j}P _ {jk}\bigr)$, $\frac{\partial P _ {jk}}{\partial x _ {jm}} = -\frac{\gamma}{\tau _ {j}}P _ {jk}P _ {m \mid j}(1 - \tau _ {j} + \tau _ {j}P _ {j})$ ($m \ne k$), and $\frac{\partial P _ {jk}}{\partial x _ {\ell m}} = -\gamma P _ {jk}P _ {\ell m}$ ($\ell \ne j$).

**Note.** Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 295-305; proof lines 742-769; manuscript p. 839.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L410-L424). Also: [`theorem_26_2`](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L390-L408)
