[Econometrics: records](../README.md) / [`ch26`](README.md)

### Theorem 26.1

**Depends on:** Definition (26.2 multinomial response and response probability), Definition (26.2 latent utility model and base alternative), Definition 26.1, Definition 26.2

**Regime.** Latent utility maximization U_j^* = X'beta_j + varepsilon_j with joint GEV error vector (varepsilon_1, ..., varepsilon_J) having parameter 0 < tau <= 1; no moment condition.

**Delivers.** Closed-form multinomial logit response probabilities P_j(X) = exp(X'beta_j/tau) / sum\_{ell=1}^J exp(X'beta_ell/tau).

**Statement.**
**Theorem 26.1** Assume the utility of alternative $j$ is $U _ {j}^{\ast}=X^{\prime} \beta _ {j}+\varepsilon _ {j}$ and the error vector $\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right)$ has GEV distribution (26.3). Then the response probabilities equal

$$
    P _ {j}(X)=\frac{\exp \left(X^{\prime} \beta _ {j} / \tau\right)}{\sum _ {\ell=1}^{J} \exp \left(X^{\prime} \beta _ {\ell} / \tau\right)} .
$$

**Referenced equations:**

$$
    F\left(\varepsilon _ {1}, \varepsilon _ {2}, \ldots, \varepsilon _ {J}\right)=\exp \left(-\left[\sum _ {j=1}^{J} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right)\right]^{\tau}\right) \qquad (26.3)
$$

**Proof.**
Define $\mu _ {j \ell}=X^{\prime}\left(\beta _ {j}-\beta _ {\ell}\right)$. It will useful to observe that

$$
    P _ {j}(X)=\frac{\exp \left(X^{\prime} \beta _ {j} / \tau\right)}{\sum _ {\ell=1}^{J} \exp \left(X^{\prime} \beta _ {\ell} / \tau\right)}=\left(\sum _ {\ell=1}^{J} \exp \left(-\frac{\mu _ {j \ell}}{\tau}\right)\right)^{-1} .
$$

Define

$$
    \begin{aligned}
    F _ {j}\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right) & =\frac{\partial}{\partial \varepsilon _ {j}} F\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right) \cr
    & =\exp \left(-\left[\sum _ {\ell=1}^{J} \exp \left(-\frac{\varepsilon _ {\ell}}{\tau}\right)\right]^{\tau}\right)\left[\sum _ {\ell=1}^{J} \exp \left(-\frac{\varepsilon _ {\ell}}{\tau}\right)\right]^{\tau-1} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right) .
    \end{aligned}
$$

The event $Y=j$ occurs if $U _ {j}^{\ast} \geq U _ {\ell}^{\ast}$ for all $\ell$, which occurs when $\varepsilon _ {\ell} \leq \varepsilon _ {j}+\mu _ {j \ell}$. The probability $ℙ[Y=j]$ is the integral of the joint density $f\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right)$ over the region $\varepsilon _ {\ell} \leq \varepsilon _ {j}+\mu _ {j \ell}$. This is

$$
    ℙ[Y=j]=ℙ\left[\varepsilon _ {\ell} \leq \varepsilon _ {j}+\mu _ {j \ell}, \text { all } \ell\right]=\int _ {-\infty}^{\infty}\left[\int _ {-\infty}^{\varepsilon _ {j}+\mu _ {j 1}} \cdots \int _ {-\infty}^{\varepsilon _ {J}+\mu _ {j J}} f\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right) d \varepsilon _ {1} d \varepsilon _ {2} \cdots d \varepsilon _ {J}\right] d \varepsilon _ {j}
$$

where the outer integral is over $\varepsilon _ {j}$. The $J-1$ inner set of integrals equals $F _ {j}\left(\varepsilon _ {j}+\mu _ {j 1}, \ldots, \varepsilon _ {j}+\mu _ {j J}\right)$. Thus

$$
    ℙ[Y=j]=\int _ {-\infty}^{\infty} F _ {j}\left(\varepsilon _ {j}+\mu _ {j 1}, \ldots, \varepsilon _ {j}+\mu _ {j J}\right) d \varepsilon _ {j} . \qquad (26.27)
$$

Next, we substute the above expression for $F _ {j}$ and collect terms to find that (26.27) equals

$$
    \begin{aligned}
    & \int _ {-\infty}^{\infty} \exp \left(-\left[\sum _ {\ell=1}^{J} \exp \left(-\frac{\varepsilon _ {\ell}+\mu _ {j \ell}}{\tau}\right)\right]^{\tau}\right)\left[\sum _ {\ell=1}^{J} \exp \left(-\frac{\varepsilon _ {\ell}+\mu _ {j \ell}}{\tau}\right)\right]^{\tau-1} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right) d \varepsilon _ {j} \cr
    & =\int _ {-\infty}^{\infty} \exp \left(-\exp \left(-\varepsilon _ {j}\right) P _ {j}(X)^{-\tau}\right) P _ {j}(X)^{1-\tau} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right)^{\tau-1} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right) d \varepsilon _ {j} \cr
    & =\int _ {-\infty}^{\infty} \exp \left(-\exp \left(-\varepsilon _ {j}-\log P _ {j}(X)^{\tau}\right)\right) P _ {j}(X)^{1-\tau} \exp \left(-\varepsilon _ {j}\right) d \varepsilon _ {j} \cr
    & =P _ {j}(X)^{1-\tau} \int _ {-\infty}^{\infty} \exp \left(-\exp \left(-\varepsilon _ {j}-\log P _ {j}(X)^{\tau}\right)\right) \exp \left(-\varepsilon _ {j}\right) d \varepsilon _ {j} \cr
    & =P _ {j}(X) \int _ {-\infty}^{\infty} \exp (-\exp (-u)) \exp (-u) d u \cr
    & =P _ {j}(X) .
    \end{aligned}
$$

The second-to-last equality makes the change of variables $u=\varepsilon _ {j}+\log P _ {j}(X)^{\tau}$. The final uses the fact that $\exp (-\exp (-u)) \exp (-u)$ is the Type I extreme value density which integrates to one. This shows $ℙ[Y=j]=P _ {j}(X)$, as claimed.

**Note (printed slip).** In the iterated integral before (26.27) in the proof, the last inner upper limit prints varepsilon_J + mu\_{jJ} and the inner differential list prints d varepsilon_1 d varepsilon_2 ... d varepsilon_J; read upper limit varepsilon_j + mu\_{jJ} and integration over the J - 1 variables varepsilon_ell with ell != j.

**Note (printed slip).** In the first line of the aligned display after (26.27) in the proof, both sums print varepsilon_ell + mu\_{j ell} in the numerator; read varepsilon_j + mu\_{j ell}.

**Note (addendum).** Mathematical completion: Four points make the statement, proof, and welfare corollary completely rigorous: (1) *Conditional independence and tie-freeness*: Require $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid X$ to follow the GEV distribution (26.3) with ${0 \lt \tau \le 1}$ (if $\varepsilon$ depends on $X$, e.g. $\varepsilon _ {1} = -X'\beta _ {1}$, the formula fails). Because $F$ has a strictly positive Lebesgue density $f = \frac{\partial^{J} F}{\partial\varepsilon _ {1}\cdots\partial\varepsilon _ {J}}$ on $ℝ^{J}$ (`Definition 26.2`), hyperplanes $\lbrace\varepsilon _ {j} - \varepsilon _ {\ell} = -\mu _ {j\ell}\rbrace$ ($\ell \ne j$) have measure zero, so ties $\lbrace U _ {j}^{\ast} = U _ {\ell}^{\ast}\rbrace$ have conditional probability ${0}$ and $ℙ[Y = j \mid X] = ℙ[U _ {j}^{\ast} \gt \max _ {\ell \ne j} U _ {\ell}^{\ast} \mid X] = ℙ[\forall \ell \ne j,\thinspace \varepsilon _ {\ell} \le \varepsilon _ {j} + \mu _ {j\ell} \mid X]$ (with $\mu _ {jj} = 0$). (2) *Fubini/Tonelli step in (26.27)*: Since $f \ge 0$ integrates to ${1}$, Tonelli's theorem justifies integrating out the $J - 1$ variables $(\varepsilon _ {\ell}) _ {\ell \ne j}$ over $\prod _ {\ell \ne j}(-\infty, \varepsilon _ {j} + \mu _ {j\ell}]$ first; applying the Fundamental Theorem of Calculus successively in each $\varepsilon _ {\ell}$ ($\ell \ne j$) and using $\lim _ {\varepsilon _ {\ell} \to -\infty}\frac{\partial^{m} F}{\partial\varepsilon _ {i _ {1}}\cdots\partial\varepsilon _ {i _ {m}}} = 0$ yields the integrand $F _ {j}(\varepsilon _ {j} + \mu _ {j1}, \dots, \varepsilon _ {j} + \mu _ {jJ})$ in (26.27). (3) *Direct* $\tau = 1$ *i.i.d. Gumbel derivation (McFadden (1974))*: Writing $V _ {k} := X'\beta _ {k}$, when $\tau = 1$ ($\varepsilon _ {k} \mid X \stackrel{\mathrm{i.i.d.}}{\sim} \exp(-e^{-\varepsilon}){}$), conditioning on $\varepsilon _ {j}$ gives directly $ℙ[U _ {j}^{\ast} \gt \max _ {k \ne j} U _ {k}^{\ast} \mid X] = \int _ {-\infty}^{\infty} e^{-\varepsilon _ {j}}\exp(-e^{-\varepsilon _ {j}})\prod _ {k \ne j}\exp\bigl(-e^{-(\varepsilon _ {j} + V _ {j} - V _ {k})}\bigr)\thinspace d\varepsilon _ {j} = \int _ {-\infty}^{\infty} e^{-\varepsilon _ {j}}\exp\bigl(-e^{-\varepsilon _ {j}}\sum _ {k=1}^{J} e^{V _ {k} - V _ {j}}\bigr)\thinspace d\varepsilon _ {j}$; substituting $t = e^{-\varepsilon _ {j}} \in (0, \infty)$ ($dt = -e^{-\varepsilon _ {j}}\thinspace d\varepsilon _ {j}$) yields $\int _ {0}^{\infty} \exp\bigl(-t\sum _ {k=1}^{J} e^{V _ {k} - V _ {j}}\bigr)\thinspace dt = \bigl(\sum _ {k=1}^{J} e^{V _ {k} - V _ {j}}\bigr)^{-1} = \frac{e^{V _ {j}}}{\sum _ {k=1}^{J} e^{V _ {k}}}$. (4) *Expected maximum utility / log-sum-exp inclusive value (McFadden (1981); Daly and Zachary (1978))*: For $U _ {\max}^{\ast} := \max _ {1 \le j \le J}(V _ {j} + \varepsilon _ {j})$ under (26.3), $ℙ[U _ {\max}^{\ast} \le u \mid X] = F(u - V _ {1}, \dots, u - V _ {J}) = \exp\bigl(-\bigl[\sum _ {j=1}^{J} e^{-(u - V _ {j})/\tau}\bigr]^{\tau}\bigr) = \exp\bigl(-\exp(-(u - I _ {V}))\bigr)$ where $I _ {V} := \tau\log\bigl(\sum _ {j=1}^{J} e^{V _ {j}/\tau}\bigr)$, so $U _ {\max}^{\ast} - I _ {V} \mid X$ follows the standard Type I extreme value law (`Definition 26.1`) and $𝔼[\max _ {1 \le j \le J}(V _ {j} + \varepsilon _ {j}) \mid X] = \tau\log\bigl(\sum _ {j=1}^{J} e^{V _ {j}/\tau}\bigr) + \gamma _ {\mathrm{Euler}}$ (at $\tau = 1$, $\log\bigl(\sum _ {j=1}^{J} e^{V _ {j}}\bigr) + \gamma _ {\mathrm{Euler}}$, whose gradient with respect to $V _ {j}$ recovers $P _ {j}(X){}$).

**Note.** Due to McFadden (1978, 1981). Section 26.3 notes that the response probabilities take the simple multinomial logit form (26.2) with rescaled coefficients beta_j^* = beta_j / tau (so tau is not identified), and that setting tau = 1 yields the i.i.d. Type I extreme value special case. Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 77-81; proof lines 700-740; manuscript p. 831.

**Note (references).** (1) Daly, Andrew and Stanley Zachary (1978): “Improved multiple choice models,” in David A. Hensher and M. Quasim Dalvi (editors) *Determinants of Travel Choice*, Saxon House. · [Containing volume ISBN 0-566-00184-5](https://openlibrary.org/isbn/0566001845) (2) McFadden, Daniel (1974): “Conditional logit analysis of qualitative choice behavior,” in Paul Zarembka (editor) *Frontiers in Econometrics*, 105-142, Academic Press. · [ISBN 0-12-776150-0](https://openlibrary.org/isbn/0127761500) (3) McFadden, Daniel (1978): “Modeling the choice of residential location,” in A. Karlgvist (editor) *Spatial Interaction Theory and Residential Location*, 75-96, North-Holland. · [Containing volume ISBN 0-444-85182-8](https://openlibrary.org/isbn/0444851828) (*Spatial Interaction Theory and Planning Models*) (4) McFadden, Daniel (1981): “Econometric models of probabilistic choice,” in Charles Manski and Daniel McFadden (editors) *Structural Analysis of Discrete Data with Econometric Applications*, 198-272, MIT Press. · [Containing volume ISBN 0-262-13159-5](https://openlibrary.org/isbn/0262131595)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L241-L253)
