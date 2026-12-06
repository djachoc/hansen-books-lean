[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.12 true models and model selection rule)

**Depends on:** none

**Statement.**
When a model is a parametric density or distribution $f(y, \theta)$ with $\theta \in \Theta$ (as in likelihood estimation) then the model is true if there is some $\theta _ {0} \in \Theta$ such that $f\left(y, \theta _ {0}\right)$ equals the true density or distribution. Notice that it is important in this context both that the function class $f(y, \theta)$ and parameter space $\Theta$ are appropriately defined.

In a semiparametric conditional moment condition model which states $𝔼[g(Y, X, \theta) \mid X]=0$ with $\theta \in \Theta$ then the model is true if there is some $\theta _ {0} \in \Theta$ such that $𝔼\left[g\left(Y, X, \theta _ {0}\right) \mid X\right]=0$. This includes the regression model $Y=m(X, \theta)+e$ with $𝔼[e \mid X]=0$ where the model is true if there is some $\theta _ {0} \in \Theta$ such that $m\left(X, \theta _ {0}\right)=𝔼[Y \mid X]$. It also includes the homoskedastic regression model which adds the requirement that $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ is a constant.

In a semiparametric unconditional moment condition model $𝔼[g(Y, X, \theta)]=0$ then the model is true if there is some $\theta _ {0} \in \Theta$ such that $𝔼\left[g\left(Y, X, \theta _ {0}\right)\right]=0$. A subtle issue here is that when the model is just identified and $\Theta$ is unrestricted then this condition typically holds and so the model is typically true. This includes least squares regression interpreted as a projection and just-identified instrumental variables regression.

In a nonparametric model such as $Y \sim f \in ℱ$ where $ℱ$ is some function class (such as second-order differentiable densities) then the model is true if the true density is a member of the function class $ℱ$.

In general, given a set of models $\overline{ℳ}=\left\lbrace ℳ _ {1}, \ldots, ℳ _ {M}\right\rbrace$ a subset $\overline{ℳ}^{\ast}$ are true models (as described above) while the remainder are not true models.

A model selection rule $\widehat{ℳ}$ selects one model from the set $\overline{ℳ}$. We say a method is consistent if it asymptotically selects a true model.

**Note (addendum).** Mathematical completion: Measure-theoretically, for parametric models dominated by $\mu$, $ℳ _ {m}$ is true iff $\exists \theta _ {0} \in \Theta _ {m}$ such that $f _ {m}(\cdot, \theta _ {0}) = g _ {0}(\cdot)$ $\mu$-almost everywhere ($P _ {m,\theta _ {0}} = P _ {0}$); for conditional moment models, iff $\exists \theta _ {0} \in \Theta _ {m}$ such that $𝔼[g(Y, X, \theta _ {0}) \mid X] = 0$ $P _ {X}$-almost surely. A model selection rule $\widehat{ℳ} = \widehat{ℳ} _ {n}(Y _ {1}, \dots, Y _ {n}) : 𝒴^{n} \to \overline{ℳ}$ is a Borel-measurable selector into the finite discrete set $\overline{ℳ}$ (equipped with a deterministic tie-breaking convention when criteria tie); note that $\overline{ℳ}^{\ast}$ may be empty when every candidate model in $\overline{ℳ}$ is misspecified.

**Note.** Defines when parametric likelihood, conditional/unconditional moment, and nonparametric models are true, and introduces the candidate model set $\overline{ℳ}$, true model subset $\overline{ℳ}^\ast$, and model selection rule $\widehat{ℳ}$. Section 28.12 Consistent Selection. Source passage: Ch_28/Ch_28.md, lines 542-548, 554-556; manuscript p. 883.
