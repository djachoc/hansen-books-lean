[Econometrics: records](../README.md) / [`ch26`](README.md)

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
