[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.3 simple multinomial logit)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
The **simple multinomial logit** model is

$$
    P _ {j}(x)=\frac{\exp \left(x^{\prime} \beta _ {j}\right)}{\sum _ {\ell=1}^{J} \exp \left(x^{\prime} \beta _ {\ell}\right)} . \qquad (26.2)
$$

The model includes binary logit $(J=2)$ as a special case. We call (26.2) the *simple* multinomial logit to distinguish it from the conditional logit model of the next section.

**Note (addendum).** Mathematical completion: Because $\exp(u) \gt 0$ for all $u \in ℝ$, the denominator $\sum _ {\ell=1}^{J} \exp(x'\beta _ {\ell})$ is strictly positive for all $x, \beta _ {1}, \dots, \beta _ {J} \in ℝ^{k}$, ensuring strict interiority $0 \lt P _ {j}(x) \lt 1$ (when $J \ge 2$) and $\sum _ {j=1}^{J} P _ {j}(x) = 1$. Multiplying numerator and denominator of (26.2) by $\exp(-x'\beta _ {J})$ yields $P _ {j}(x) = \frac{\exp(x'(\beta _ {j} - \beta _ {J}))}{1 + \sum _ {\ell=1}^{J-1} \exp(x'(\beta _ {\ell} - \beta _ {J}))}$ for $j = 1, \dots, J - 1$ and $P _ {J}(x) = \bigl(1 + \sum _ {\ell=1}^{J-1} \exp(x'(\beta _ {\ell} - \beta _ {J}))\bigr)^{-1}$; setting $J = 2$ and $\beta _ {2} = 0$ gives $P _ {1}(x) = (1 + \exp(-x'\beta _ {1}))^{-1} = \Lambda(x'\beta _ {1})$, recovering `Definition (25.3 logit model)`. Under $\beta _ {J} = 0$, the log-odds identity $\log(P _ {j}(X)/P _ {J}(X)) = X'\beta _ {j}$ ($j = 1, \dots, J - 1$) implies that $(\beta _ {1}, \dots, \beta _ {J-1})$ is uniquely identified from $(P _ {1}(X), \dots, P _ {J}(X))$ if and only if $𝔼[XX'] \gt 0$ (no nonzero $c \in ℝ^{k}$ satisfies $X'c = 0$ a.s.).

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 49-55; manuscript p. 831.
