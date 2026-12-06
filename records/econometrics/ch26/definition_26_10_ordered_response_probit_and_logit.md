[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.10 ordered response probit and logit)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
A multinomial $Y$ is **ordered** if the alternatives have ordinal (ordered) interpretation. For example, a student may be asked to "rate your [econometrics] professor" with possible responses: poor, fair, average, good, or excellent, coded as \{1,2,3,4,5\}. These responses are categorical but are also ordinally related. We could use standard multinomial methods (e.g. multinomial logit or probit) but this ignores the ordinal structure and is therefore inefficient.

The standard approach to ordered response is based on the latent variable framework

$$
    \begin{aligned}
    U^{\ast} & =X^{\prime} \beta+\varepsilon \cr
    \varepsilon & \sim G
    \end{aligned}
$$

where $X$ does not include an intercept. The model specifies that the response $Y$ is determined by $U^{\ast}$ crossing a series of ordered thresholds $\alpha _ {1}\lt\alpha _ {2}\lt\cdots\lt\alpha _ {J-1}$. Thus

$$
    \begin{array}{ccc}
    Y=1 & \text { if } & U^{\ast} \leq \alpha _ {1} \cr
    Y=2 & \text { if } & \alpha _ {1}\lt U^{\ast} \leq \alpha _ {2} \cr
    \vdots & \vdots & \vdots \cr
    Y=J-1 & \text { if } & \alpha _ {J-2}\lt U^{\ast} \leq \alpha _ {J-1} \cr
    Y=J & \text { if } & \alpha _ {J-1}\lt U^{\ast} .
    \end{array}
$$

Writing $\alpha _ {0}=-\infty$ and $\alpha _ {J}=\infty$ we can write these $J$ equations more compactly as $Y=j$ if $\alpha _ {j-1}\lt U^{\ast} \leq \alpha _ {j}$. When $J=2$ this model specializes to binary choice.

The standard interpretation is that $U^{\ast}$ is a latent continuous response and $Y$ is a discretized version. Consider again the example of "rate your professor". In the model, $U^{\ast}$ is a student's true assessment. The response $Y$ is a discretized version. The threshold crossing model postulates that responses are increasing in the latent variable and are determined by the thresholds.

In the standard ordered response framework the distribution $G(x)$ of the error $\varepsilon$ is assumed known; in practice either the normal or logistic distribution is used. When $\varepsilon$ is normal the model is called **ordered probit**. When $\varepsilon$ is logistic the model is called **ordered logit**. The coefficients and thresholds are only identified up to scale; the standard normalization is to fix the scale of the distribution of $\varepsilon$.

The parameters are $\theta=\left(\beta, \alpha _ {1}, \ldots \alpha _ {J-1}\right)$. Given the sample $\left\lbrace Y _ {i}, X _ {i}\right\rbrace$ the log-likelihood is

$$
    \ell _ {n}(\theta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(X _ {i} \mid \theta\right) .
$$

The maximum likelihood estimator (MLE) $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)$.

**Note (addendum).** Mathematical completion (identification, strict cutpoint ordering, and Pratt (1981) global log-concavity): Assume $\varepsilon \mid X \sim G$ where $G : ℝ \to (0, 1)$ is strictly increasing ($G = \Phi$ with $𝔼[\varepsilon] = 0, \mathop{\mathrm{var}}\nolimits[\varepsilon] = 1$ for ordered probit; $G = \Lambda$ with $𝔼[\varepsilon] = 0, \mathop{\mathrm{var}}\nolimits[\varepsilon] = \pi^{2}/3$ for ordered logit). (1) *Identification and threshold ordering*: Adding $c \in ℝ$ to both $\alpha _ {j}$ and $X'\beta$ or multiplying $(\beta, \alpha _ {1}, \dots, \alpha _ {J-1}, \varepsilon)$ by $s \gt 0$ leaves $\lbrace\alpha _ {j-1} \lt X'\beta + \varepsilon \le \alpha _ {j}\rbrace$ unchanged, explaining why $X$ must exclude an intercept and $G$ fixes location and scale (yielding point identification of $\theta = (\beta', \alpha _ {1}, \dots, \alpha _ {J-1})'$ whenever $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ since $G^{-1}(ℙ[Y \le j \mid X]) = \alpha _ {j} - X'\beta$). Moreover, because $G$ is strictly increasing, strict cutpoint ordering $\alpha _ {1} \lt \alpha _ {2} \lt \dots \lt \alpha _ {J-1}$ is necessary and sufficient for $P _ {j}(x) = G(\alpha _ {j} - x'\beta) - G(\alpha _ {j-1} - x'\beta) \gt 0$ across all $j = 1, \dots, J$ (if $\alpha _ {j-1} = \alpha _ {j}$, $P _ {j}(x) \equiv 0$; if $\alpha _ {j-1} \gt \alpha _ {j}$, $P _ {j}(x) \lt 0$). (2) *Global concavity of* $\ell _ {n}(\theta)$ *(Pratt (1981))*: Both densities $g = \phi$ ($\frac{d^{2}}{du^{2}}\log\phi(u) = -1 \lt 0$) and $g = \Lambda(1 - \Lambda)$ ($\frac{d^{2}}{du^{2}}\log g(u) = -2\Lambda(u)(1 - \Lambda(u)) \lt 0$) are strictly log-concave on $ℝ$. Because $(u, a, b) \mapsto \mathbb{1}\lbrace a \lt u \le b\rbrace g(u)$ is log-concave on $ℝ^{3}$ (as $\lbrace(u, a, b) : a \lt u \le b\rbrace$ is convex), Prékopa's theorem (Prékopa (1973, Theorem 6)) implies $(a, b) \mapsto \log(G(b) - G(a))$ is concave on $\lbrace(a, b) : a \lt b\rbrace$. Composing with the affine map $\theta \mapsto (\alpha _ {j-1} - X _ {i}'\beta, \alpha _ {j} - X _ {i}'\beta)$ on the convex open cone $\Theta := \lbrace\theta \in ℝ^{k+J-1} : \alpha _ {1} \lt \alpha _ {2} \lt \dots \lt \alpha _ {J-1}\rbrace$ proves $\ell _ {n}(\theta)$ is globally concave on $\Theta$ (and strictly concave whenever every category $j = 1, \dots, J$ is observed at least once and $\sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})' \gt 0$, Pratt (1981)).

**Note.** Section 26.10 Ordered Response. Source passage: Ch_26/Ch_26.md, lines 484-511, 547-553; manuscript p. 844-845.

**Note (references).** (1) Pratt, John W. (1981): “Concavity of the log likelihood,” *Journal of the American Statistical Association*, 76, 103-106. · [DOI 10.1080/01621459.1981.10477613](https://doi.org/10.1080/01621459.1981.10477613) (2) Prékopa, András (1973): “On logarithmic concave measures and functions,” *Acta Scientiarum Mathematicarum (Szeged)*, 34, 335-343. · No DOI, ISBN or JSTOR identifier found.
