[Econometrics: records](../README.md) / [`ch26`](../ch26.md) / part 2 of 4

### Result (26.3 multinomial logit marginal effects)

**Depends on:** Definition (26.3 simple multinomial logit), Exercise 26.3

**Regime.** Simple multinomial logit response probabilities (26.2) differentiable in continuous regressor vector x; deterministic calculus identity.

**Delivers.** Analytical derivative delta_j(x) = (partial / partial x) P_j(x) = P_j(x)(beta_j - sum\_{ell=1}^J beta_ell P_ell(x)).

**Statement.**
The coefficients of a multinomial choice model can be difficult to interpret. Therefore in applications it may be useful to examine and report marginal effects. We can calculate ${ }^{2}$ that the marginal effects are

$$
    \delta _ {j}(x)=\frac{\partial}{\partial x} P _ {j}(x)=P _ {j}(x)\left(\beta _ {j}-\sum _ {\ell=1}^{J} \beta _ {\ell} P _ {\ell}(x)\right) . \qquad (26.4)
$$

**Referenced equations:**

$$
    P _ {j}(x)=\frac{\exp \left(x^{\prime} \beta _ {j}\right)}{\sum _ {\ell=1}^{J} \exp \left(x^{\prime} \beta _ {\ell}\right)} . \qquad (26.2)
$$

**Proof.** Not proved in source. Footnote 2 says: "See Exercise 26.3."

**Note (addendum).** Mathematical completion (omitted proof of (26.4) and sign-ambiguity analysis): Let $D(x) := \sum _ {\ell=1}^{J} \exp(x'\beta _ {\ell}) \gt 0$, so $\frac{\partial}{\partial x}\exp(x'\beta _ {j}) = \exp(x'\beta _ {j})\beta _ {j}$ and $\frac{\partial}{\partial x}D(x) = \sum _ {\ell=1}^{J}\exp(x'\beta _ {\ell})\beta _ {\ell}$. Applying the quotient rule to $P _ {j}(x) = \exp(x'\beta _ {j})/D(x)$ yields $\delta _ {j}(x) = \frac{\partial}{\partial x}P _ {j}(x) = \frac{\exp(x'\beta _ {j})\beta _ {j}}{D(x)} - \frac{\exp(x'\beta _ {j})}{D(x)^{2}}\sum _ {\ell=1}^{J}\exp(x'\beta _ {\ell})\beta _ {\ell} = P _ {j}(x)\bigl(\beta _ {j} - \sum _ {\ell=1}^{J}\beta _ {\ell}P _ {\ell}(x)\bigr)$, which is invariant to shifting all $\beta _ {\ell}$ by a constant vector (hence invariant to the base normalization $\beta _ {J} = 0$), satisfies $\sum _ {j=1}^{J}\delta _ {j}(x) = \bar{\beta}(x) - \bigl(\sum _ {j=1}^{J} P _ {j}(x)\bigr)\bar{\beta}(x) = 0$ where $\bar{\beta}(x) := \sum _ {\ell=1}^{J} P _ {\ell}(x)\beta _ {\ell}$, and implies elasticities $\frac{\partial\log P _ {j}(x)}{\partial\log x _ {m}} = x _ {m}(\beta _ {j,m} - \bar{\beta} _ {m}(x))$. Crucially, unlike binary logit (`Definition (25.3 binary choice index model)`), when $J \ge 3$ the $m$-th component $[\delta _ {j}(x)] _ {m} = P _ {j}(x)(\beta _ {j,m} - \bar{\beta} _ {m}(x))$ need *not* have the same sign as $\beta _ {j,m}$ even under $\beta _ {J} = 0$: for $J = 3$, scalar $x$, $\beta _ {3} = 0$, $\beta _ {1} = 1 \gt 0$, and $\beta _ {2} = 4 \gt 0$, at $x = 0$ we have $P _ {1}(0) = P _ {2}(0) = P _ {3}(0) = 1/3$ and $\bar{\beta}(0) = 5/3$, so $\delta _ {1}(0) = \frac{1}{3}(1 - \frac{5}{3}) = -\frac{2}{9} \lt 0$ despite $\beta _ {1} \gt 0$ (for binary or discrete components of $X$, finite differences $P _ {j}(x^{(1)}) - P _ {j}(x^{(0)})$ replace derivatives).

**Note.** Footnote 2 defers the derivation to Exercise 26.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 111-115; manuscript p. 832.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/ChoiceCalculus.lean#L58-L69)

---

### Definition (26.3 multinomial logit AME estimator)

**Depends on:** Definition (26.3 simple multinomial logit), Definition (26.3 multinomial logit MLE)

**Statement.**
This is estimated by

$$
    \widehat{\delta} _ {j}(x)=\widehat{P} _ {j}(x)\left(\widehat{\beta} _ {j}-\sum _ {\ell=1}^{J} \widehat{\beta} _ {\ell} \widehat{P} _ {\ell}(x)\right) .
$$

The average marginal effect $\mathop{\mathrm{AME}}\nolimits _ {j}=𝔼\left[\delta _ {j}(X)\right]$ can be estimated by

$$
    \widehat{\mathrm{AME}} _ {j}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\delta} _ {j}\left(X _ {i}\right) . \qquad (26.5)
$$

**Referenced equations:**

$$
    \delta _ {j}(x)=\frac{\partial}{\partial x} P _ {j}(x)=P _ {j}(x)\left(\beta _ {j}-\sum _ {\ell=1}^{J} \beta _ {\ell} P _ {\ell}(x)\right) . \qquad (26.4)
$$

**Note (addendum).** Mathematical completion: Because $0 \lt P _ {j}(X) \lt 1$ and $\sum _ {\ell=1}^{J} P _ {\ell}(X) = 1$, the triangle inequality gives $\Vert\delta _ {j}(X)\Vert \le P _ {j}(X)\bigl(\Vert\beta _ {j}\Vert + \sum _ {\ell=1}^{J} P _ {\ell}(X)\Vert\beta _ {\ell}\Vert\bigr) \le 2\max _ {1 \le \ell \le J}\Vert\beta _ {\ell}\Vert$ everywhere, so $\mathop{\mathrm{AME}}\nolimits _ {j} = 𝔼[\delta _ {j}(X)]$ is finite without any moment assumption on $X$. Under i.i.d. observations $(Y _ {i}, X _ {i})$ and base normalization $\beta _ {J} = 0$, if $\widehat{\beta} _ {-J} \xrightarrow{p} \beta _ {0,-J}$ and $𝔼\Vert X\Vert \lt \infty$, the Lipschitz bound $\Vert P _ {j}(x \mid \beta) - P _ {j}(x \mid \beta _ {0})\Vert \le \Vert x\Vert\Vert\beta _ {-J} - \beta _ {0,-J}\Vert$ and the Weak Law of Large Numbers (`Theorem 6.1`) yield $\widehat{\mathrm{AME}} _ {j} = \frac{1}{n}\sum _ {i=1}^{n}\delta _ {j}(X _ {i}) + O _ {p}(\Vert\widehat{\beta} _ {-J} - \beta _ {0,-J}\Vert) \xrightarrow{p} \mathop{\mathrm{AME}}\nolimits _ {j}$; if moreover $𝔼\Vert X\Vert^{2} \lt \infty$ and $\sqrt{n}(\widehat{\beta} _ {-J} - \beta _ {0,-J}) = \frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\psi _ {i} + o _ {p}(1)$, two-step M-estimation theory (Newey and McFadden (1994, Theorem 6.1)) gives $\sqrt{n}(\widehat{\mathrm{AME}} _ {j} - \mathop{\mathrm{AME}}\nolimits _ {j}) = \frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\bigl[(\delta _ {j}(X _ {i}) - \mathop{\mathrm{AME}}\nolimits _ {j}) + 𝔼\bigl[\frac{\partial\delta _ {j}(X)}{\partial\beta _ {-J}'}\bigr]\psi _ {i}\bigr] + o _ {p}(1)$, accounting for both covariate sampling variation and parameter estimation error.

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 117-127; manuscript p. 832.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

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

---

### Result (26.4 conditional logit response probabilities)

**Depends on:** Definition (26.4 conditional logit model), Theorem 26.1

**Regime.** Conditional logit latent utility U_j^* = W'beta_j + X_j'gamma + varepsilon_j with i.i.d. Type I extreme value errors; no moment condition; inherited: Definition (26.4 conditional logit model), Theorem 26.1.

**Delivers.** Closed-form conditional logit response probabilities P_j(w, x) = exp(w'beta_j + x_j'gamma) / sum\_{ell=1}^J exp(w'beta_ell + x_ell'gamma).

**Statement.**
From Theorem 26.1 we deduce that the probability response functions equal

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Referenced equations:**

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.6)
$$

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.7)
$$

**Proof.**
This is multinomial logit but with regressors and coefficients $W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma$.

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {1}, \dots, \varepsilon _ {J})$ is conditionally independent of $(W, X)$ with conditional i.i.d. Type I extreme value distribution (`Definition 26.1`), or more generally conditional GEV distribution (26.3) with ${0 \lt \tau \le 1}$ (Footnote 5; omitting conditional independence $\varepsilon \perp (W, X)$—for instance when an unobserved product attribute in $\varepsilon _ {j}$ correlates with price in $X _ {j}$, as in Section 26.12—invalidates (26.8)). Conditional on $(W, X) = (w, x)$, set $V _ {j} := w'\beta _ {j} + x _ {j}'\gamma$; because the proof of `Theorem 26.1` depends on $X'\beta _ {j}$ solely through the deterministic utility differences $\mu _ {j\ell} = V _ {j} - V _ {\ell} = w'(\beta _ {j} - \beta _ {\ell}) + (x _ {j} - x _ {\ell})'\gamma$, `Theorem 26.1` applies verbatim with $V _ {j}$ in place of $X'\beta _ {j}$ to give $P _ {j}(w, x) = \frac{\exp((w'\beta _ {j} + x _ {j}'\gamma)/\tau)}{\sum _ {\ell=1}^{J}\exp((w'\beta _ {\ell} + x _ {\ell}'\gamma)/\tau)}$, which equals (26.8) at $\tau = 1$ (and for ${0 \lt \tau \lt 1}$ is observationally indistinguishable from $\tau = 1$ with rescaled parameters $(\beta _ {j}/\tau, \gamma/\tau){}$).

**Note.** Section 26.4 states the reduction to Theorem 26.1 (with tau = 1 and deterministic utility part W'beta_j + X_j'gamma) in the sentence immediately after (26.8); Exercise 26.4 asks the reader to write out the verification. Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 160-164; proof lines 166-166; manuscript p. 834.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L486-L506). Also: [`result_26_4_conditional_logit_response_probabilities`](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L441-L484)

---

### Definition (26.4 conditional logit MLE)

**Depends on:** Definition (26.4 conditional logit model)

**Statement.**
Let $\theta=\left(\beta _ {1}, \ldots \beta _ {J}, \gamma\right)$. Given the observations $\left\lbrace Y _ {i}, W _ {i}, X _ {i}\right\rbrace$ where $X _ {i}=\left\lbrace X _ {1 i}, \ldots, X _ {J i}\right\rbrace$, the log-likelihood function is

$$
    \ell _ {n}(\theta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(W _ {i}, X _ {i} \mid \theta\right) .
$$

The maximum likelihood estimator (MLE) $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)$. There is no algebraic solution so $\widehat{\theta}$ needs to be found numerically.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Note (addendum).** Mathematical completion: Imposing the base normalization $\beta _ {J} = 0$ so $\theta = (\beta _ {1}', \dots, \beta _ {J-1}', \gamma')' \in ℝ^{d}$ ($d = (J-1)k _ {W} + k _ {X}$) and stacking $Z _ {ij} := \bigl((e _ {j}^{(J-1)})' \otimes W _ {i}',\thinspace X _ {ij}'\bigr)' \in ℝ^{d}$ ($e _ {J}^{(J-1)} := 0$) into $Z _ {i} := [Z _ {i1}, \dots, Z _ {iJ}]' \in ℝ^{J \times d}$, the log-likelihood $\ell _ {n}(\theta) = \sum _ {i=1}^{n}\bigl[\sum _ {j=1}^{J} Y _ {ij}Z _ {ij}'\theta - \log\bigl(\sum _ {\ell=1}^{J}\exp(Z _ {i\ell}'\theta)\bigr)\bigr]$ ($Y _ {ij} := \mathbb{1}\lbrace Y _ {i} = j\rbrace$) is $C^{\infty}$ on $ℝ^{d}$ with score $\frac{\partial\ell _ {n}(\theta)}{\partial\theta} = \sum _ {i=1}^{n} Z _ {i}'(Y _ {i}^{\mathrm{vec}} - P _ {i}(\theta))$ and Hessian $\frac{\partial^{2}\ell _ {n}(\theta)}{\partial\theta\partial\theta'} = -\sum _ {i=1}^{n} Z _ {i}'\bigl(\mathop{\mathrm{diag}}\nolimits(P _ {i}(\theta)) - P _ {i}(\theta)P _ {i}(\theta)'\bigr)Z _ {i}$ (McFadden (1974, Theorem 2)). For every $v \in ℝ^{d}$, setting $u _ {i} := Z _ {i}v \in ℝ^{J}$ and $\bar{u} _ {i} := P _ {i}(\theta)'u _ {i}$, Cauchy–Schwarz gives $\bar{u} _ {i}^{2} \le \sum _ {j=1}^{J} P _ {ij}(\theta)u _ {ij}^{2}$, so $v'\bigl(\frac{\partial^{2}\ell _ {n}(\theta)}{\partial\theta\partial\theta'}\bigr)v = -\sum _ {i=1}^{n}\sum _ {j=1}^{J} P _ {ij}(\theta)(u _ {ij} - \bar{u} _ {i})^{2} \le 0$ globally on $ℝ^{d}$; since $P _ {ij}(\theta) \gt 0$, equality holds if and only if $u _ {i1} = \dots = u _ {iJ}$ for all $i$, so $\ell _ {n}(\theta)$ is globally strictly concave if and only if $\sum _ {i=1}^{n}\sum _ {j=1}^{J-1}(Z _ {ij} - Z _ {iJ})(Z _ {ij} - Z _ {iJ})' \gt 0$. Under i.i.d. sampling with $𝔼\Vert Z _ {ij} - Z _ {iJ}\Vert^{2} \lt \infty$ and $𝔼\bigl[\sum _ {j=1}^{J-1}(Z _ {ij} - Z _ {iJ})(Z _ {ij} - Z _ {iJ})'\bigr] \gt 0$, concavity yields existence of $\widehat{\theta}$ w.p.a. 1, consistency $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ without compactness (Newey and McFadden (1994, Theorem 2.7)), and $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, ℐ(\theta _ {0})^{-1})$ under correct specification where $ℐ(\theta _ {0}) = 𝔼\bigl[Z _ {i}'(\mathop{\mathrm{diag}}\nolimits(P _ {i}(\theta _ {0})) - P _ {i}(\theta _ {0})P _ {i}(\theta _ {0})')Z _ {i}\bigr] \gt 0$ (Newey and McFadden (1994, Theorem 3.3), with consistency from Theorem 2.7).

**Note.** Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 168-174; manuscript p. 834.

**Note (references).** (1) McFadden, Daniel (1974): “Conditional logit analysis of qualitative choice behavior,” in Paul Zarembka (editor) *Frontiers in Econometrics*, 105-142, Academic Press. · [ISBN 0-12-776150-0](https://openlibrary.org/isbn/0127761500) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Result (26.4 conditional logit marginal effects)

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities), Exercise 26.5

**Regime.** Conditional logit response probabilities (26.8) differentiable in alternative-specific regressors x_j and x_ell; deterministic calculus identity.

**Delivers.** Own marginal effect delta\_{jj}(w,x) = gamma P_j(w,x)(1 - P_j(w,x)), cross marginal effect delta\_{j ell}(w,x) = -gamma P_j(w,x) P_ell(w,x) for j != ell, and cross-effect symmetry delta\_{j ell}(w,x) = delta\_{ell j}(w,x).

**Statement.**
For the inputs $X _ {j}$ we calculate ${ }^{6}$ that

$$
    \delta _ {j j}(w, x)=\frac{\partial}{\partial x _ {j}} P _ {j}(w, x)=\gamma P _ {j}(w, x)\left(1-P _ {j}(w, x)\right) \qquad (26.9)
$$

and for $j \neq \ell$

$$
    \delta _ {j \ell}(w, x)=\frac{\partial}{\partial x _ {\ell}} P _ {j}(w, x)=-\gamma P _ {j}(w, x) P _ {\ell}(w, x) . \qquad (26.10)
$$

Note that these are double indexed ( $j$ and $\ell$ ). For example for $X=$ cost, $j=$ train and $\ell=$ air, $\delta _ {j \ell}$ is the marginal effect of a change in the cost of air travel on the probability of train travel. In the conditional logit model, calculation (26.10) implies the symmetric response $\delta _ {j \ell}(w, x)=\delta _ {\ell j}(w, x)$. This means that the marginal effect of (for example) air cost on train travel equals the marginal effect of train cost on air travel ${ }^{7}$.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Proof.** Not proved in source. Footnote 6 says: "See Exercise 26.5."

**Note (addendum).** Mathematical completion (omitted proof of (26.9)–(26.10), elasticities, and Footnote 7): Write $D(w, x) := \sum _ {m=1}^{J}\exp(w'\beta _ {m} + x _ {m}'\gamma) \gt 0$, treating $x _ {1}, \dots, x _ {J} \in ℝ^{k _ {X}}$ as functionally independent continuous vectors; for each $\ell \in \lbrace1, \dots, J\rbrace$, $\frac{\partial}{\partial x _ {\ell}}D(w, x) = \exp(w'\beta _ {\ell} + x _ {\ell}'\gamma)\gamma = D(w, x)P _ {\ell}(w, x)\gamma$. When $\ell = j$, differentiating $P _ {j}(w, x) = \exp(w'\beta _ {j} + x _ {j}'\gamma)/D(w, x)$ by the quotient rule gives $\delta _ {jj}(w, x) = \frac{\exp(w'\beta _ {j} + x _ {j}'\gamma)\gamma}{D(w, x)} - \frac{\exp(w'\beta _ {j} + x _ {j}'\gamma)D(w, x)P _ {j}(w, x)\gamma}{D(w, x)^{2}} = \gamma P _ {j}(w, x)(1 - P _ {j}(w, x))$, proving (26.9). When $\ell \ne j$, $\exp(w'\beta _ {j} + x _ {j}'\gamma)$ is constant with respect to $x _ {\ell}$, so $\delta _ {j\ell}(w, x) = -\frac{\exp(w'\beta _ {j} + x _ {j}'\gamma)}{D(w, x)^{2}}D(w, x)P _ {\ell}(w, x)\gamma = -\gamma P _ {j}(w, x)P _ {\ell}(w, x) = \delta _ {\ell j}(w, x)$, proving (26.10) and probability conservation $\sum _ {j=1}^{J}\delta _ {j\ell}(w, x) = \gamma P _ {\ell}(1 - P _ {\ell}) - \gamma P _ {\ell}\sum _ {j \ne \ell} P _ {j} = 0$. The implied own-elasticity is $\frac{\partial\log P _ {j}(w, x)}{\partial\log x _ {j,m}} = \gamma _ {m}x _ {j,m}(1 - P _ {j}(w, x))$ and the cross-elasticity for $j \ne \ell$ is $\frac{\partial\log P _ {j}(w, x)}{\partial\log x _ {\ell,m}} = -\gamma _ {m}x _ {\ell,m}P _ {\ell}(w, x)$, which is identical across *every* $j \ne \ell$ (a direct consequence of IIA forcing proportional substitution). If instead $x _ {\ell}$ enters via a nonlinear $C^{1}$ transformation $h(x _ {\ell})'\gamma$ (Footnote 7), the chain rule gives $\frac{\partial P _ {j}}{\partial x _ {\ell}} = -\bigl(\frac{\partial h(x _ {\ell})'}{\partial x _ {\ell}}\gamma\bigr)P _ {j}P _ {\ell}$, breaking symmetry $\delta _ {j\ell} = \delta _ {\ell j}$ whenever $\frac{\partial h(x _ {\ell})'}{\partial x _ {\ell}}\gamma \ne \frac{\partial h(x _ {j})'}{\partial x _ {j}}\gamma$ (e.g., $h(u) = \log u$ when $x _ {\ell} \ne x _ {j}$).

**Note.** Footnote 6 defers the calculation to Exercise 26.5, which is marked UNVERIFIED (an exercise posed without a solution). Footnote 7 notes that cross-effect symmetry breaks down if nonlinear transformations of the regressors are included. Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 179-191; manuscript p. 834.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/ChoiceCalculus.lean#L71-L107)

---

### Definition (26.4 conditional logit average marginal effects)

**Depends on:** Definition (26.3 multinomial logit AME estimator), Definition (26.4 conditional logit model), Definition (26.4 conditional logit MLE)

**Statement.**
As discussed previously, coefficient estimates can be difficult to interpret. It may be useful to calculate transformations such as average marginal effects. The average marginal effects with respect to the input $W$ are estimated as in (26.5) with $\widehat{P} _ {\ell}\left(X _ {i}\right)$ replaced by $\widehat{P} _ {\ell}\left(W _ {i}, X _ {i}\right)$.

The **average marginal effects** $\mathrm{AME} _ {j \ell}=𝔼\left[\delta _ {j \ell}(W, X)\right]$ can be estimated by the analogous sample averages as in (26.5). One useful implication of (26.9) and (26.10) is that the components of $\mathrm{AME} _ {j j}$ have the same signs as the components of $\gamma$ and the components of $\mathrm{AME} _ {j \ell}$ have the opposite signs. Thus, for example, if the coefficient $\gamma$ on a cost variable is negative then the own-price effect is negative and the cross-price effects are positive.

**Referenced equations:**

$$
    \widehat{\mathrm{AME}} _ {j}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{\delta} _ {j}\left(X _ {i}\right) . \qquad (26.5)
$$

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

$$
    \delta _ {j j}(w, x)=\frac{\partial}{\partial x _ {j}} P _ {j}(w, x)=\gamma P _ {j}(w, x)\left(1-P _ {j}(w, x)\right) \qquad (26.9)
$$

$$
    \delta _ {j \ell}(w, x)=\frac{\partial}{\partial x _ {\ell}} P _ {j}(w, x)=-\gamma P _ {j}(w, x) P _ {\ell}(w, x) . \qquad (26.10)
$$

**Note (addendum).** Mathematical completion: On the open simplex $\lbrace P \in (0, 1)^{J} : \sum _ {j=1}^{J} P _ {j} = 1\rbrace$, $0 \lt P _ {j}(w, x)(1 - P _ {j}(w, x)) \le \frac{1}{4}$ and $0 \lt P _ {j}(w, x)P _ {\ell}(w, x) \le \frac{1}{4}(P _ {j}(w, x) + P _ {\ell}(w, x))^{2} \le \frac{1}{4}$ ($j \ne \ell$) hold pointwise for every $(w, x)$, so $\Vert\delta _ {j\ell}(W, X)\Vert \le \frac{1}{4}\Vert\gamma\Vert$ is bounded and $\mathrm{AME} _ {j\ell} = 𝔼[\delta _ {j\ell}(W, X)]$ is finite without moment conditions on $(W, X)$. Moreover, because $P _ {j}(W, X)(1 - P _ {j}(W, X)) \gt 0$ and $P _ {j}(W, X)P _ {\ell}(W, X) \gt 0$ everywhere, their expectations $c _ {jj} := 𝔼[P _ {j}(W, X)(1 - P _ {j}(W, X))] \gt 0$ and $c _ {j\ell} := 𝔼[P _ {j}(W, X)P _ {\ell}(W, X)] \gt 0$ are strictly positive scalars, proving $\mathrm{AME} _ {jj} = c _ {jj}\gamma$ and $\mathrm{AME} _ {j\ell} = -c _ {j\ell}\gamma$ ($j \ne \ell$) have exact componentwise sign agreement and sign reversal with $\gamma$. The sample plug-in estimator $\widehat{\mathrm{AME}} _ {j\ell} := \frac{1}{n}\sum _ {i=1}^{n}\widehat{\delta} _ {j\ell}(W _ {i}, X _ {i})$ (with $\widehat{\delta} _ {jj}(w, x) = \widehat{\gamma}\widehat{P} _ {j}(w, x)(1 - \widehat{P} _ {j}(w, x))$ and $\widehat{\delta} _ {j\ell}(w, x) = -\widehat{\gamma}\widehat{P} _ {j}(w, x)\widehat{P} _ {\ell}(w, x){}$) satisfies $\widehat{\mathrm{AME}} _ {j\ell} \xrightarrow{p} \mathrm{AME} _ {j\ell}$ under i.i.d. data, $\widehat{\theta} \xrightarrow{p} \theta _ {0}$, and $𝔼\Vert W\Vert + \sum _ {m=1}^{J}𝔼\Vert X _ {m}\Vert \lt \infty$.

**Note.** Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 178-178, 192-192; manuscript p. 834.

---

### Result (26.5 logit odds ratio and IIA)

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities)

**Regime.** Conditional or multinomial logit response probabilities (26.8) for fixed parameters theta and regressors (W, X); deterministic algebraic identity.

**Delivers.** Odds ratio P_j(W,X&#124;theta) / P_ell(W,X&#124;theta) = exp(W'beta_j + X_j'gamma) / exp(W'beta_ell + X_ell'gamma), depending only on inputs of alternatives j and ell.

**Statement.**
The multinomial logit model has an undesirable restriction. For fixed parameters and regressors the ratio of the probability of two alternatives is

$$
    \frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)}=\frac{\exp \left(W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma\right)}{\exp \left(W^{\prime} \beta _ {\ell}+X _ {\ell}^{\prime} \gamma\right)} . \qquad (26.11)
$$

This **odds ratio** is a function only of the inputs $X _ {j}$ and $X _ {\ell}$, does not depend on any of the inputs specific to the other alternatives, and is unaltered by the presence of other alternatives.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (26.11) and subset choice invariance): Because $\exp(u) \gt 0$ for all $u \in ℝ$, both $D(W, X \mid \theta) := \sum _ {m=1}^{J}\exp(W'\beta _ {m} + X _ {m}'\gamma) \gt 0$ and $P _ {\ell}(W, X \mid \theta) = \exp(W'\beta _ {\ell} + X _ {\ell}'\gamma)/D(W, X \mid \theta) \gt 0$ hold for all $(W, X)$ and $\theta$. Dividing $P _ {j}(W, X \mid \theta) = \exp(W'\beta _ {j} + X _ {j}'\gamma)/D(W, X \mid \theta)$ by $P _ {\ell}(W, X \mid \theta)$ cancels the common normalizing denominator $D(W, X \mid \theta)$ identically, yielding (26.11), or equivalently $\frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)} = \exp\bigl(W'(\beta _ {j} - \beta _ {\ell}) + (X _ {j} - X _ {\ell})'\gamma\bigr)$. More generally, conditioning on selection within any subset of alternatives $S \subseteq \lbrace1, \dots, J\rbrace$ ($\vert S\vert \ge 2$) gives $ℙ[Y = j \mid Y \in S, W, X] = \frac{P _ {j}(W, X \mid \theta)}{\sum _ {m \in S} P _ {m}(W, X \mid \theta)} = \frac{\exp(W'\beta _ {j} + X _ {j}'\gamma)}{\sum _ {m \in S}\exp(W'\beta _ {m} + X _ {m}'\gamma)}$ for every $j \in S$, which is the exact conditional logit probability on choice set $S$ with the same parameter vector $\theta$.

**Note.** Exercise 26.8 asks the reader to verify (26.11). Section 26.5 Independence of Irrelevant Alternatives. Source passage: Ch_26/Ch_26.md, lines 239-245; manuscript p. 836.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/ChoiceCalculus.lean#L109-L122)

---

### Definition (26.5 independence of irrelevant alternatives)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
This property is called **independence of irrelevant alternatives (IIA)**, meaning that the choice between option $j$ and $\ell$ is independent of the other alternatives and hence the latter are irrelevant to the bivariate choice. This property is strongly tied to the multinomial logit model as the latter was derived axiomatically by Luce (1959) from an IIA assumption.

**Referenced equations:**

$$
    \frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)}=\frac{\exp \left(W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma\right)}{\exp \left(W^{\prime} \beta _ {\ell}+X _ {\ell}^{\prime} \gamma\right)} . \qquad (26.11)
$$

**Note (addendum).** Mathematical completion: Two foundational results formalize IIA: (1) *Luce's Choice Axiom (Luce (1959))*: A family of strictly positive choice probabilities $\lbrace P(j \mid C) \gt 0 : j \in C \subseteq 𝒥,\thinspace \vert C\vert \ge 2\rbrace$ on a finite universe $𝒥 = \lbrace1, \dots, J\rbrace$ satisfies $P(j \mid \lbrace j, \ell\rbrace) = \frac{P(j \mid C)}{P(j \mid C) + P(\ell \mid C)}$ for all $\lbrace j, \ell\rbrace \subseteq C \subseteq 𝒥$ if and only if there exist positive scale values $v _ {j} \gt 0$ ($j \in 𝒥$, unique up to common positive scaling; setting $V _ {j} := \log v _ {j}$ gives logit) such that $P(j \mid C) = \frac{v _ {j}}{\sum _ {m \in C} v _ {m}}$ (proof: fix $j _ {0} \in 𝒥$ and set $v _ {j} := P(j \mid \lbrace j, j _ {0}\rbrace)/P(j _ {0} \mid \lbrace j, j _ {0}\rbrace) \gt 0$; for any $C$ and $j, \ell \in C$, $P(j \mid C)/P(\ell \mid C) = P(j \mid \lbrace j, \ell\rbrace)/P(\ell \mid \lbrace j, \ell\rbrace) = [P(j \mid 𝒥)/P(j _ {0} \mid 𝒥)]/[P(\ell \mid 𝒥)/P(j _ {0} \mid 𝒥)] = v _ {j}/v _ {\ell}$, and summing over $j \in C$ yields $P(\ell \mid C) = v _ {\ell}/\sum _ {j \in C} v _ {j}$). (2) *Hausman–McFadden IIA test and singular covariance caveat (Hausman and McFadden (1984, Theorem 2 and Theorem 4))*: Under $H _ {0}$ (IIA), restricting the sample to observations choosing inside $S \subsetneq \lbrace1, \dots, J\rbrace$ ($\vert S\vert \ge 2$) yields a consistent conditional logit MLE $\widehat{\theta} _ {S}$ for the subvector $\theta _ {S}$ identified on $S$, whereas the corresponding subvector $\widehat{\theta} _ {F,S}$ of the full-sample MLE is asymptotically efficient with $\mathop{\mathrm{avar}}\nolimits\bigl(\sqrt{n}(\widehat{\theta} _ {S} - \widehat{\theta} _ {F,S})\bigr) = 𝑽 _ {S} - 𝑽 _ {F,S} \ge 0$ (cf. Newey and McFadden (1994, Theorem 9.2)). Because $𝑽 _ {S} - 𝑽 _ {F,S}$ can be *singular* ($r := \mathop{\mathrm{rank}}\nolimits(𝑽 _ {S} - 𝑽 _ {F,S})$ strictly less than $\dim(\theta _ {S})$, and in finite samples $\widehat{𝑽} _ {S} - \widehat{𝑽} _ {F,S}$ may even have negative eigenvalues when separate sample Hessians are used), the test statistic $HM = n(\widehat{\theta} _ {S} - \widehat{\theta} _ {F,S})'(\widehat{𝑽} _ {S} - \widehat{𝑽} _ {F,S})^{+}(\widehat{\theta} _ {S} - \widehat{\theta} _ {F,S}) \xrightarrow{d} \chi _ {r}^{2}$ requires a Moore–Penrose generalized inverse $(\cdot)^{+}$ with degrees of freedom $r$.

**Note.** Section 26.5 Independence of Irrelevant Alternatives. Source passage: Ch_26/Ch_26.md, lines 246-246; manuscript p. 836.

**Note (references).** (1) Hausman, Jerry and Daniel McFadden (1984): “Specification tests for the multinomial logit model,” *Econometrica*, 52, 1219-1240. · [DOI 10.2307/1910997](https://doi.org/10.2307/1910997) (2) Luce, Robert Duncan (1959): *Individual Choice Behavior: A Theoretical Analysis*, Wiley. · [Digital reprint DOI 10.1037/14396-000](https://doi.org/10.1037/14396-000) · [2005 Dover reprint ISBN 0-486-44136-9](https://openlibrary.org/isbn/0486441369) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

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

---

[Previous part](part_01.md) · [Next part](part_03.md)
