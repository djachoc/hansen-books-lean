[Econometrics: records](../README.md) / [`ch26`](README.md)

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
