[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.4 conditional logit model)

**Depends on:** Definition (26.2 latent utility model and base alternative), Definition 26.1

**Statement.**
In the simple multinomial logit model of the previous section the regressors $X$ (e.g., age) are specific to the individual but not the alternative (they do not have a $j$ subscript). In most applications, however, there are regressors which vary across alternatives. A typical example is the price or cost of an alternative. In a latent utility model it is reasonable to assume that these alternative-specific regressors only affect an individual's utility if that specific alternative is selected. A choice model which allows for regressors which differ across alternatives was developed by McFadden in the 1970s, which he called the **Conditional Logit** model.

The conditional logit model posits that the utility of alternative $j$ is a function of regressors $X _ {j}$ which vary across alternative $j$ :

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.6)
$$

Here, $\gamma$ are coefficients and $\varepsilon _ {j}$ is an alternative-specific error. Notice that in contrast to (26.1) that $X _ {j}$ varies across $j$ while the coefficients $\gamma$ are common. For example, in the `Koppelman` data set the variables *cost* and *intime* are recorded for each individual/alternative pair. (For example, the first observation in the sample is a traveler who could have selected train travel for &#8203;\$58.25 and a travel time of 215 minutes, air travel for &#8203;\$142.80 and 56 minutes, bus travel for &#8203;\$27.52 and 301 minutes, or car travel for &#8203;\$71.63 and 262 minutes. This traveler selected to travel by air.)

More generally the conditional logit model allows some regressors $X _ {j}$ to vary across alternatives while other regressors $W$ do not vary across $j$. This model is

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.7)
$$

In model (26.7) the coefficients $\gamma$ and coefficient differences $\beta _ {j}-\beta _ {\ell}$ are identified up to scale. Identification is achieved by normalizing the scale of $\varepsilon _ {j}$ and setting $\beta _ {J}=0$ for a base alternative $J$.

The conditional logit model is (26.6) or (26.7) plus the assumption that the errors $\varepsilon _ {j}$ are distributed i.i.d. Type I extreme value ${ }^{5}$.

**Referenced equations:**

$$
    U _ {j}^{\ast}=X^{\prime} \beta _ {j}+\varepsilon _ {j} \qquad (26.1)
$$

**Note (addendum).** Mathematical completion: In (26.7), adding any alternative-invariant individual shift $c _ {i}$ to every utility $U _ {ij}^{\ast} = W _ {i}'\beta _ {j} + X _ {ij}'\gamma + \varepsilon _ {ij}$ leaves all pairwise comparisons $U _ {ij}^{\ast} - U _ {i\ell}^{\ast} = W _ {i}'(\beta _ {j} - \beta _ {\ell}) + (X _ {ij} - X _ {i\ell})'\gamma + (\varepsilon _ {ij} - \varepsilon _ {i\ell})$ invariant. This invariance has two immediate identification consequences alongside scale normalization $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {ij}] = \pi^{2}/6$ (`Definition 26.1`): (1) $\beta _ {J} = 0$ must be imposed on a base alternative $J$ to identify $\beta _ {1}, \dots, \beta _ {J-1}$; and (2) $X _ {i j}$ *cannot* contain an intercept or any regressor component that is constant across alternatives $j = 1, \dots, J$ (if $X _ {i j,m} = Z _ {i}$ for all $j$, then $(X _ {ij,m} - X _ {iJ,m})\gamma _ {m} \equiv 0$, so $\gamma _ {m}$ drops out of every choice probability and is unidentified unless $Z _ {i}$ is interacted with alternative-specific dummies as in $W _ {i}'\beta _ {j}$). Stacking $Z _ {ij} := \bigl((e _ {j}^{(J-1)})' \otimes W _ {i}',\thinspace X _ {ij}'\bigr)' \in ℝ^{(J-1)k _ {W} + k _ {X}}$ (with $e _ {J}^{(J-1)} := 0$) and $\theta := (\beta _ {1}', \dots, \beta _ {J-1}', \gamma')'$ embeds (26.7) into pure conditional logit $U _ {ij}^{\ast} = Z _ {ij}'\theta + \varepsilon _ {ij}$, and the log-odds $\log(P _ {j}(W _ {i}, X _ {i})/P _ {J}(W _ {i}, X _ {i})) = (Z _ {ij} - Z _ {iJ})'\theta$ point-identifies $\theta$ if and only if $𝔼\bigl[\sum _ {j=1}^{J-1}(Z _ {ij} - Z _ {iJ})(Z _ {ij} - Z _ {iJ})'\bigr] \gt 0$.

**Note.** Footnote 5 notes that the model is unaltered if the errors are jointly GEV with dissimilarity parameter tau, since tau is not identified and is set to 1 without loss of generality. Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 133-133, 139-145, 149-153, 157-159; manuscript p. 833-834.
