[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.6 Powell identification of censored conditional quantiles)

**Depends on:** Definition 24.2

**Regime.** nonparametric censored quantile model Y* = q_tau(X) + e_tau with Q_tau[e_tau &#124; X] = 0 and Y = max(Y*, 0) for tau in (0, 1); no error independence or parametric distribution assumption

**Delivers.** censored conditional quantile equivariance Q_tau[Y &#124; X = x] = max(q_tau(x), 0) and nonparametric identification of q_tau(x) on {x : q_tau(x) > 0}

**Statement.**
The model is

$$
    \begin{aligned}
    Y^{\ast} & =q _ {\tau}(X)+e _ {\tau} \cr
    ℚ _ {\tau}\left[e _ {\tau} \mid X\right] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right)
    \end{aligned}
$$

for some $\tau \in(0,1)$. This model defines $q _ {\tau}(x)$ as the $\tau^{th}$ conditional quantile function.

$$
    ℚ _ {\tau}[Y \mid X=x]=\max \left(q _ {\tau}(x), 0\right) .
$$

Consequently the function $q _ {\tau}(x)$ is identified for any $x$ such that $q _ {\tau}(x)\gt0$. This is an important conceptual breakthrough. Powell's result shows that identification of $q _ {\tau}(x)$ does not require the error to be independent of $X$ nor have a known distribution. The key insight is that quantiles, not means, are nonparametrically identified from a censored distribution.

A limitation with Powell's result is that the function $q _ {\tau}(x)$ is only identifed on sub-populations for which censoring does not exceed $\tau {\char"25}$.

**Proof.**
Since quantiles are equivariant to monotone transformations we have the relationship

$$
    ℚ _ {\tau}[Y \mid X=x]=\max \left(q _ {\tau}(x), 0\right) .
$$

Thus the conditional quantile function of $Y$ is the censored quantile function of $Y^{\ast}$. The function $ℚ _ {\tau}[Y \mid X=x]$ is identified from the joint distribution of $(Y, X)$.

**Note (printed slip).** With $\tau \in (0,1)$, the text prints 'censoring does not exceed $\tau {\char"25}$'; read 'censoring probability is less than $\tau$' (or $\text{'}100\tau{\char"25}$').

**Note (addendum).** Mathematical completion: Because $Y = \max(Y^{\ast}, 0)$ has an atom $ℙ[Y = 0 \mid X = x] = F _ {Y^{\ast} \mid X}(0 \mid x)$ at ${0}$, the continuous-variable equality $ℙ[Y \le q \mid X = x] = \tau$ in `Definition 24.2` has no solution $q \in ℝ$ whenever $F _ {Y^{\ast} \mid X}(0 \mid x) \gt \tau$ (since $F _ {Y \mid X}(y \mid x)$ jumps from ${0}$ for $y \lt 0$ to $F _ {Y^{\ast} \mid X}(0 \mid x) \gt \tau$ at $y = 0$). Formalizing $ℚ _ {\tau}[Y \mid X = x] = \max(q _ {\tau}(x), 0)$ everywhere requires the generalized left-continuous quantile operator $ℚ _ {\tau}[W \mid X = x] := \inf\lbrace y \in ℝ : F _ {W \mid X}(y \mid x) \ge \tau\rbrace$ for $\tau \in (0, 1)$ (compare `Result (24.4 monotone equivariance of conditional quantiles)`). Proof: let $F^{\ast}(y \mid x) := F _ {Y^{\ast} \mid X}(y \mid x)$ and $q _ {\tau}(x) := ℚ _ {\tau}[Y^{\ast} \mid X = x]$ (under $ℚ _ {\tau}[e _ {\tau} \mid X = x] = 0$). Since $\lbrace\max(Y^{\ast}, 0) \le y\rbrace$ equals $\emptyset$ for $y \lt 0$ and $\lbrace Y^{\ast} \le y\rbrace$ for $y \ge 0$, we have $F _ {Y \mid X}(y \mid x) = 0 \lt \tau$ for $y \lt 0$ and $F _ {Y \mid X}(y \mid x) = F^{\ast}(y \mid x)$ for $y \ge 0$. By right-continuity of $F^{\ast}(\cdot \mid x)$, $q _ {\tau}(x) \le 0 \iff F^{\ast}(0 \mid x) \ge \tau$: if $F^{\ast}(0 \mid x) \ge \tau$, then $\lbrace y \in ℝ : F _ {Y \mid X}(y \mid x) \ge \tau\rbrace = [0, \infty)$ has infimum $0 = \max(q _ {\tau}(x), 0)$; if $F^{\ast}(0 \mid x) \lt \tau$ (so $q _ {\tau}(x) \gt 0$), then $F _ {Y \mid X}(y \mid x) \lt \tau$ for all $y \le 0$ and $\lbrace y \in ℝ : F _ {Y \mid X}(y \mid x) \ge \tau\rbrace = \lbrace y \in ℝ : F^{\ast}(y \mid x) \ge \tau\rbrace$, whose infimum is $q _ {\tau}(x) = \max(q _ {\tau}(x), 0) \gt 0$ (Powell (1984); Powell (1986)). When $F _ {e _ {\tau} \mid X}(\cdot \mid x)$ is continuous and strictly increasing in a neighborhood of ${0}$, $q _ {\tau}(x)$ is unique and satisfies $ℙ[Y \le q _ {\tau}(x) \mid X = x] = \tau$ on $\lbrace x : q _ {\tau}(x) \gt 0\rbrace = \lbrace x : ℚ _ {\tau}[Y \mid X = x] \gt 0\rbrace$, identifying $q _ {\tau}(x)$ there without error independence, symmetry, or homoskedasticity.

**Note.** The monotone-equivariance derivation sits between the model display and the identification conclusion in Section 27.6. Section 27.6 Identification in Tobit Regression. Source passage: Ch_27/Ch_27.md, lines 228-238, 241-243, 246-248; proof lines 239-245; manuscript p. 859.

**Note (references).** (1) Powell, James L. (1984): “Least absolute deviations estimation for the censored regression model,” *Journal of Econometrics*, 25, 303-325. · [DOI 10.1016/0304-4076(84)90004-6](https://doi.org/10.1016/0304-4076%2884%2990004-6) (2) Powell, James L. (1986): “Censored regression quantiles,” *Journal of Econometrics*, 32, 143-155. · [DOI 10.1016/0304-4076(86)90016-3](https://doi.org/10.1016/0304-4076%2886%2990016-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/CensoredQuantiles.lean#L27-L70)
