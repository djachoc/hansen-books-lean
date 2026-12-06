[Econometrics: records](../README.md) / [`ch26`](README.md)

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
