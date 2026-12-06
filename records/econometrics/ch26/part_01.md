[Econometrics: records](../README.md) / [`ch26`](../ch26.md) / part 1 of 4

### Definition (26.2 multinomial response and response probability)

**Depends on:** none

**Statement.**
A **multinomial** random variable $Y$ takes values in a finite set, typically written as $Y \in\lbrace1,2, \ldots, J\rbrace$. The elements of the set are often called **alternatives**. In most applications the alternatives are categorical (car, bicycle, airplane, train) and unordered. When there are no regressors the model is fully described by the $J$ probabilities $P _ {j}=ℙ[Y=j]$.

We typically describe the pair ( $Y, X$ ) as **multinomial response** when $Y$ is multinomial and $X \in ℝ^{k}$ are regressors. The conditional distribution of $Y$ given $X$ is summarized by the **response probability**

$$
    P _ {j}(x)=ℙ[Y=j \mid X=x] .
$$

The response probabilities are nonparametrically identified and can be arbitrary functions of $x$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with measurable outcome $Y : \Omega \to \lbrace1, \dots, J\rbrace$ ($J \ge 2$) and regressor vector $X : \Omega \to ℝ^{k}$, each bounded indicator $\mathbb{1}\lbrace Y = j\rbrace \in [0, 1]$ is integrable without moment assumptions on $X$, so the conditional response probability $P _ {j}(X) := ℙ[Y = j \mid X] = 𝔼[\mathbb{1}\lbrace Y = j\rbrace \mid X]$ exists uniquely up to $P _ {X}$-null sets (by the Radon–Nikodym theorem, as for any integrable random variable). By nonnegativity, monotonicity, and finite additivity of conditional expectation on the partition $\lbrace\lbrace Y = j\rbrace\rbrace _ {j=1}^{J}$, any regular conditional version satisfies the unit-simplex constraints $0 \le P _ {j}(x) \le 1$ and $\sum _ {j=1}^{J} P _ {j}(x) = 1$ for $P _ {X}$-a.e. $x \in ℝ^{k}$; hence $P _ {J}(x) = 1 - \sum _ {j=1}^{J-1} P _ {j}(x)$ is determined by the first $J - 1$ functions, and nonparametric identification of $P _ {j}(x)$ from the joint law of $(Y, X)$ holds only $P _ {X}$-almost everywhere on the support $\mathop{\mathrm{supp}}\nolimits(P _ {X}) \subseteq ℝ^{k}$.

**Note.** Section 26.2 Multinomial Response. Source passage: Ch_26/Ch_26.md, lines 13-21; manuscript p. 829.

---

### Definition (26.2 latent utility model and base alternative)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
Multinomial response is typically motivated and derived from a model of latent utility. The utility of alternative $j$ is assumed to equal

$$
    U _ {j}^{\ast}=X^{\prime} \beta _ {j}+\varepsilon _ {j} \qquad (26.1)
$$

where $\beta _ {j}$ are coefficients and $\varepsilon _ {j}$ is an alternative-specific error. The coefficients $\beta _ {j}$ describe how the variable $X$ affects an individual's utility of alternative $j$. The error $\varepsilon _ {j}$ is individual-specific and contains unobserved factors affecting an individual's utility. In the marriage status example (where $X$ is age) the coefficients $\beta _ {j}$ describe how the utility of each marriage status varies with *age*, while the error $\varepsilon _ {j}$ contains the individual factors which are not captured by *age*.

In the latent utility model an individual is assumed to select the alternative with the highest utility $U _ {j}^{\ast}$. Thus $Y=j$ if $U _ {j}^{\ast} \geq U _ {\ell}^{\ast}$ for all $\ell$. In model (26.1) this choice is unaltered if we add $X^{\prime} \gamma$ to each utility. This means that the coefficients $\beta _ {j}$ are not separately identified, at best the differences between alternatives $\beta _ {j}-\beta _ {\ell}$ are identified. Identification is achieved by imposing a normalization; the standard choice is to set $\beta _ {j}=0$ for a **base alternative** $j$, often taken as the last category $J$. Reported coefficients $\beta _ {j}$ should be interpreted as differences relative to the base alternative.

The choice is also unchanged if each utility (26.1) is multiplied by positive constant. This means that the scale of the coefficients $\beta _ {j}$ is not identified. To achieve identification it is typical to fix the scale of the errors $\varepsilon _ {j}$. Consequently the scale of the coefficients $\beta _ {j}$ has no interpretive meaning.

**Note (addendum).** Mathematical completion: Three conditions make the random utility model (RUM) $U _ {j}^{\ast} = X'\beta _ {j} + \varepsilon _ {j}$ ($j = 1, \dots, J$) mathematically well-posed and identified: (1) *Tie-freeness*: The argmax rule $Y = j \iff \forall \ell,\thinspace U _ {j}^{\ast} \ge U _ {\ell}^{\ast}$ defines a single-valued random variable $Y \in \lbrace1, \dots, J\rbrace$ a.s. (so $\sum _ {j=1}^{J} P _ {j}(X) = 1$) if and only if $ℙ[U _ {j}^{\ast} = U _ {\ell}^{\ast} \mid X] = ℙ[\varepsilon _ {j} - \varepsilon _ {\ell} = X'(\beta _ {\ell} - \beta _ {j}) \mid X] = 0$ for all $j \ne \ell$, which holds automatically whenever $(\varepsilon _ {1} - \varepsilon _ {J}, \dots, \varepsilon _ {J-1} - \varepsilon _ {J}) \mid X$ is absolutely continuous with respect to Lebesgue measure on $ℝ^{J-1}$ (counterexample: if $\varepsilon _ {j} \equiv 0$ and $\beta _ {1} = \beta _ {2}$, both $j = 1$ and $j = 2$ satisfy $U _ {j}^{\ast} \ge U _ {\ell}^{\ast}$ simultaneously without a tie-breaking rule). (2) *Location invariance*: Adding any choice-invariant random shift $c(X)$ (such as $X'\gamma$) to every $U _ {j}^{\ast}$ leaves all utility differences $U _ {j}^{\ast} - U _ {\ell}^{\ast} = X'(\beta _ {j} - \beta _ {\ell}) + (\varepsilon _ {j} - \varepsilon _ {\ell})$ unchanged, so $P _ {j}(x) = ℙ[\forall \ell \ne j,\thinspace \varepsilon _ {\ell} - \varepsilon _ {j} \le x'(\beta _ {j} - \beta _ {\ell}) \mid X = x]$ depends on $(\beta _ {1}, \dots, \beta _ {J})$ only through $(\beta _ {1} - \beta _ {J}, \dots, \beta _ {J-1} - \beta _ {J})$; normalizing a base alternative $\beta _ {J} = 0$ resolves location indeterminacy, while point identification of $\beta _ {j}$ ($j \lt J$) further requires regressor full rank $𝔼[XX'] \gt 0$. (3) *Scale invariance*: Multiplying every $U _ {j}^{\ast}$ by $s \gt 0$ replaces $(\beta _ {j}, \varepsilon _ {j})$ by $(s\beta _ {j}, s\varepsilon _ {j})$ while preserving $\mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} U _ {j}^{\ast}$; scale identification fixes the error dispersion (e.g., $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = \pi^{2}/6$ for standard Type I extreme value errors vs $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = 1$ for standard normal errors).

**Note.** Section 26.2 Multinomial Response. Source passage: Ch_26/Ch_26.md, lines 33-43; manuscript p. 830.

---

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

---

### Definition 26.1

**Depends on:** none

**Statement.**
**Definition 26.1** The **Type I Extreme Value** distribution function is

$$
    F(\varepsilon)=\exp (-\exp (-\varepsilon)) .
$$

**Note (addendum).** Mathematical completion: This is the standard maximum (Gumbel) form of `hansen_2022_probabilitystatistics :: Definition (3.24 Type I extreme value distribution)`: since $\varepsilon \mapsto e^{-\varepsilon}$ is $C^{\infty}$, strictly positive, and strictly decreasing from $+\infty$ to ${0}$ on $ℝ$, $F(\varepsilon) = \exp(-e^{-\varepsilon}) \in (0, 1)$ is a valid smooth CDF with $\lim _ {\varepsilon \to -\infty} F(\varepsilon) = 0$, $\lim _ {\varepsilon \to +\infty} F(\varepsilon) = 1$, and strictly positive log-concave Lebesgue density $f(\varepsilon) = F'(\varepsilon) = e^{-\varepsilon}\exp(-e^{-\varepsilon})$ ($\frac{d^{2}}{d\varepsilon^{2}}\log f(\varepsilon) = -e^{-\varepsilon} \lt 0$). Substituting $t = e^{-\varepsilon} \in (0, \infty)$ ($dt = -e^{-\varepsilon}\thinspace d\varepsilon$) yields its moment generating function $M _ {\varepsilon}(s) = \int _ {-\infty}^{\infty} e^{s\varepsilon}e^{-\varepsilon}\exp(-e^{-\varepsilon})\thinspace d\varepsilon = \int _ {0}^{\infty} t^{-s}e^{-t}\thinspace dt = \Gamma(1 - s)$ for $s \lt 1$ ($+\infty$ for $s \ge 1$), giving non-zero mean $𝔼[\varepsilon] = -\Gamma'(1) = \gamma _ {\mathrm{Euler}} \approx 0.5772$ (the Euler–Mascheroni constant) and variance $\mathop{\mathrm{var}}\nolimits[\varepsilon] = \frac{d^{2}}{ds^{2}}\log\Gamma(1 - s)\big\vert _ {s=0} = \sum _ {m=1}^{\infty} m^{-2} = \frac{\pi^{2}}{6}$; moreover, if $\varepsilon _ {1}, \varepsilon _ {2}$ are independent Type I extreme value, $\varepsilon _ {1} - \varepsilon _ {2}$ follows the standard logistic distribution (`hansen_2022_probabilitystatistics :: Result (3.24 extreme value transformations)`).

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 59-63; manuscript p. 831.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition 26.2

**Depends on:** none

**Statement.**
**Definition 26.2** The **Generalized Extreme Value (GEV)** joint distribution is

$$
    F\left(\varepsilon _ {1}, \varepsilon _ {2}, \ldots, \varepsilon _ {J}\right)=\exp \left(-\left[\sum _ {j=1}^{J} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right)\right]^{\tau}\right) \qquad (26.3)
$$

for ${0\lt\tau \leq 1}$.

**Note (addendum).** Mathematical completion: For $J \ge 2$, the parameter restriction ${0 \lt \tau \le 1}$ is both necessary and sufficient for (26.3) to define a valid multivariate CDF on $ℝ^{J}$ (McFadden (1978, Theorem 1)): writing $y _ {j} = e^{-\varepsilon _ {j}} \gt 0$ and $G(y _ {1}, \dots, y _ {J}) := \bigl(\sum _ {j=1}^{J} y _ {j}^{1/\tau}\bigr)^{\tau}$, $F(\varepsilon) = \exp(-G(y))$ is smooth, right-continuous, satisfies $\lim _ {\varepsilon _ {j} \to -\infty} F(\varepsilon) = 0$ for each $j$ and $\lim _ {\min _ {j} \varepsilon _ {j} \to +\infty} F(\varepsilon) = 1$ (provided ${\tau \gt 0}$), and has standard Type I extreme value univariate marginals $F _ {j}(\varepsilon _ {j}) = \lim _ {\min _ {\ell \ne j} \varepsilon _ {\ell} \to +\infty} F(\varepsilon) = \exp(-e^{-\varepsilon _ {j}})$. For any $k$ distinct coordinates $(j _ {1}, \dots, j _ {k})$ ($1 \le k \le J$), differentiating $G$ yields $(-1)^{k-1}\frac{\partial^{k} G}{\partial y _ {j _ {1}}\cdots\partial y _ {j _ {k}}}(y) = \tau^{-(k-1)}\bigl(\prod _ {m=1}^{k-1}(m - \tau)\bigr)\bigl(\sum _ {j=1}^{J} y _ {j}^{1/\tau}\bigr)^{\tau - k}\prod _ {m=1}^{k} y _ {j _ {m}}^{1/\tau - 1}$. When ${0 \lt \tau \le 1}$, every factor $m - \tau \ge 0$ ($m \ge 1$), so Faà di Bruno's formula over all partitions $\pi \in \Pi _ {J}$ of $\lbrace1, \dots, J\rbrace$ shows the $J$-dimensional joint density $f(\varepsilon _ {1}, \dots, \varepsilon _ {J}) = \frac{\partial^{J} F}{\partial\varepsilon _ {1}\cdots\partial\varepsilon _ {J}}(\varepsilon) = \bigl(\prod _ {j=1}^{J} y _ {j}\bigr)\exp(-G(y))\sum _ {\pi \in \Pi _ {J}} \prod _ {B \in \pi}\bigl[(-1)^{\vert B\vert-1}\frac{\partial^{\vert B\vert}G}{\partial y _ {B}}(y)\bigr]$ is strictly positive everywhere on $ℝ^{J}$ (since the singleton partition is strictly positive and all other terms are nonnegative). Conversely, if ${\tau \gt 1}$ (with $J \ge 2$), the bivariate marginal mixed partial $\frac{\partial^{2} F _ {12}}{\partial\varepsilon _ {1}\partial\varepsilon _ {2}}(\varepsilon _ {1}, \varepsilon _ {2}) = e^{-(\varepsilon _ {1}+\varepsilon _ {2})/\tau}\exp(-S^{\tau})S^{\tau - 2}\bigl[S^{\tau} + \frac{1 - \tau}{\tau}\bigr]$ ($S := e^{-\varepsilon _ {1}/\tau} + e^{-\varepsilon _ {2}/\tau}$) is strictly negative whenever $S^{\tau} \lt \frac{\tau - 1}{\tau}$ (as $\varepsilon _ {1}, \varepsilon _ {2} \to +\infty$), violating rectangular 2-monotonicity, and if ${\tau \lt 0}$ then $\lim _ {\varepsilon _ {1} \to -\infty} F(\varepsilon) = \exp\bigl(-\bigl(\sum _ {j \ne 1} e^{-\varepsilon _ {j}/\tau}\bigr)^{\tau}\bigr) \gt 0$, so $F$ is not a CDF (even though $F(\varepsilon) \to 1$ as $\min _ {j}\varepsilon _ {j} \to +\infty$), while at $\tau = 0$ the formula is undefined.

**Note.** Special case of the Generalized Extreme Value family introduced by McFadden (1981); see Definition (26.3 dissimilarity parameter) for special cases and correlation properties. Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 65-71; manuscript p. 831.

**Note (references).** (1) McFadden, Daniel (1978): “Modeling the choice of residential location,” in A. Karlgvist (editor) *Spatial Interaction Theory and Residential Location*, 75-96, North-Holland. · [Containing volume ISBN 0-444-85182-8](https://openlibrary.org/isbn/0444851828) (*Spatial Interaction Theory and Planning Models*) (2) McFadden, Daniel (1981): “Econometric models of probabilistic choice,” in Charles Manski and Daniel McFadden (editors) *Structural Analysis of Discrete Data with Econometric Applications*, 198-272, MIT Press. · [Containing volume ISBN 0-262-13159-5](https://openlibrary.org/isbn/0262131595)

---

### Definition (26.3 dissimilarity parameter)

**Depends on:** Definition 26.1, Definition 26.2

**Statement.**
For $J=1$ the GEV distribution (26.3) equals the Type I extreme value. For $J\gt1$ and $\tau=1$ the GEV distribution equals the product of independent Type I extreme value distributions. For $J\gt1$ and ${\tau\lt1}$ GEV random variables are dependent with correlation equal to $1-\tau^{2}$ (see Kotz and Nadarajah (2000)). The parameter $\tau$ is known as the **dissimilarity** parameter. The distribution (26.3) is a special case of the "GEV distribution" introduced by McFadden (1981). Furthermore, there is heterogeneity among authors regarding the choice of notation and labeling. The notation used above is consistent with the Stata manual. In contrast, McFadden (1978, 1981) used $1-\sigma$ in place of $\tau$ and called $\sigma$ the similarity parameter. Cameron and Trivedi (2005) used $\rho$ instead of $\tau$ and called $\rho$ the scale parameter.

**Referenced equations:**

$$
    F\left(\varepsilon _ {1}, \varepsilon _ {2}, \ldots, \varepsilon _ {J}\right)=\exp \left(-\left[\sum _ {j=1}^{J} \exp \left(-\frac{\varepsilon _ {j}}{\tau}\right)\right]^{\tau}\right) \qquad (26.3)
$$

**Note (addendum).** Mathematical completion (omitted proof of $\mathop{\mathrm{corr}}\nolimits(\varepsilon _ {j}, \varepsilon _ {\ell}) = 1 - \tau^{2}$): Fix ${0 \lt \tau \le 1}$ and $j \ne \ell$ in $\lbrace1, \dots, J\rbrace$. Sending $\varepsilon _ {m} \to +\infty$ for all $m \ne j$ in (26.3) shows each marginal CDF is $F _ {j}(\varepsilon _ {j}) = \exp(-e^{-\varepsilon _ {j}})$, so $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = \mathop{\mathrm{var}}\nolimits[\varepsilon _ {\ell}] = \frac{\pi^{2}}{6}$ by `hansen_2022_probabilitystatistics :: Definition (3.24 Type I extreme value distribution)`. Sending $\varepsilon _ {m} \to +\infty$ for all $m \notin \lbrace j, \ell\rbrace$ yields the bivariate GEV marginal $F _ {j\ell}(\varepsilon _ {j}, \varepsilon _ {\ell}) = \exp\bigl(-[e^{-\varepsilon _ {j}/\tau} + e^{-\varepsilon _ {\ell}/\tau}]^{\tau}\bigr)$. Applying `Theorem 26.1` to the pair $(j, \ell)$ with $X = 1$, $\beta _ {j} = 0$, and $\beta _ {\ell} = t \in ℝ$ gives $ℙ[\varepsilon _ {j} - \varepsilon _ {\ell} \ge t] = (1 + e^{t/\tau})^{-1}$, which means $(\varepsilon _ {j} - \varepsilon _ {\ell})/\tau$ has the standard logistic distribution (`hansen_2022_probabilitystatistics :: Result (3.15 logistic moments)`) with variance $\frac{\pi^{2}}{3}$, hence $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j} - \varepsilon _ {\ell}] = \frac{\pi^{2}}{3}\tau^{2}$. Expanding $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j} - \varepsilon _ {\ell}] = \mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] + \mathop{\mathrm{var}}\nolimits[\varepsilon _ {\ell}] - 2\mathop{\mathrm{cov}}\nolimits(\varepsilon _ {j}, \varepsilon _ {\ell}) = \frac{\pi^{2}}{3} - 2\mathop{\mathrm{cov}}\nolimits(\varepsilon _ {j}, \varepsilon _ {\ell})$ yields $\mathop{\mathrm{cov}}\nolimits(\varepsilon _ {j}, \varepsilon _ {\ell}) = \frac{\pi^{2}}{6}(1 - \tau^{2})$ and $\mathop{\mathrm{corr}}\nolimits(\varepsilon _ {j}, \varepsilon _ {\ell}) = 1 - \tau^{2} \in [0, 1)$ (Tiago de Oliveira (1961); Kotz and Nadarajah (2000)); in the boundary limit ${\tau \downarrow 0}$, $\bigl(\sum _ {j=1}^{J} e^{-\varepsilon _ {j}/\tau}\bigr)^{\tau} \to \max _ {1 \le j \le J} e^{-\varepsilon _ {j}}$, so $F(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \to \min _ {1 \le j \le J}\exp(-e^{-\varepsilon _ {j}})$ (perfect comonotonicity $\varepsilon _ {1} = \dots = \varepsilon _ {J}$ a.s., correlation ${1}$).

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 73-73; manuscript p. 831.

**Note (references).** (1) Cameron, A. Colin and Pravin K. Trivedi (2005): *Microeconometrics: Methods and Applications*, Cambridge University Press. · [DOI 10.1017/cbo9780511811241](https://doi.org/10.1017/cbo9780511811241) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Kotz, Samuel and Saralees Nadarajah (2000): *Extreme Value Distributions: Theory and Applications*, Imperical College Press. · [DOI 10.1142/p191](https://doi.org/10.1142/p191) (4) McFadden, Daniel (1978): “Modeling the choice of residential location,” in A. Karlgvist (editor) *Spatial Interaction Theory and Residential Location*, 75-96, North-Holland. · [Containing volume ISBN 0-444-85182-8](https://openlibrary.org/isbn/0444851828) (*Spatial Interaction Theory and Planning Models*) (5) McFadden, Daniel (1981): “Econometric models of probabilistic choice,” in Charles Manski and Daniel McFadden (editors) *Structural Analysis of Discrete Data with Econometric Applications*, 198-272, MIT Press. · [Containing volume ISBN 0-262-13159-5](https://openlibrary.org/isbn/0262131595) (6) Tiago de Oliveira, J. (1961): “La représentation des distributions extrémales bivariées,” *Bulletin de l'Institut International de Statistique*, 39, 477-480. · No DOI, ISBN or JSTOR identifier found.

---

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

---

### Definition (26.3 multinomial logit MLE)

**Depends on:** Definition (26.2 multinomial response and response probability), Definition (26.3 simple multinomial logit)

**Statement.**
The likelihood function given a random sample $\left\lbrace Y _ {i}, X _ {i}\right\rbrace$ is straightforward to construct. Write the response probabilities $P _ {j}(X \mid \beta)$ as functions of the parameter vector $\beta=\left(\beta _ {1}, \ldots, \beta _ {J}\right)$. The probability mass function for $Y$ is

$$
    \pi(Y \mid X, \beta)=\prod _ {j=1}^{J} P _ {j}(X \mid \beta)^{\mathbb{1}\lbrace Y=j\rbrace} .
$$

The log-likelihood function is

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(X _ {i} \mid \beta\right) .
$$

The maximum likelihood estimator (MLE) is:

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\beta) .
$$

There is no algebraic solution so $\widehat{\beta}$ needs to be found numerically. The log-likelihood function is globally concave so maximization is numerically straightforward.

**Note (addendum).** Mathematical completion (omitted proof of global concavity and normalization/existence conditions): Writing $Y _ {ij} := \mathbb{1}\lbrace Y _ {i} = j\rbrace$ and $P _ {ij}(\beta) := P _ {j}(X _ {i} \mid \beta)$, $\ell _ {n}(\beta) = \sum _ {i=1}^{n}\bigl[\sum _ {j=1}^{J} Y _ {ij}X _ {i}'\beta _ {j} - \log\bigl(\sum _ {\ell=1}^{J}\exp(X _ {i}'\beta _ {\ell})\bigr)\bigr]$ has block gradient $\frac{\partial\ell _ {n}(\beta)}{\partial\beta _ {j}} = \sum _ {i=1}^{n}(Y _ {ij} - P _ {ij}(\beta))X _ {i}$ and $Jk \times Jk$ Hessian $\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'} = -\sum _ {i=1}^{n}\bigl(\mathop{\mathrm{diag}}\nolimits(P _ {i}(\beta)) - P _ {i}(\beta)P _ {i}(\beta)'\bigr) \otimes (X _ {i}X _ {i}')$, where $P _ {i}(\beta) = (P _ {i1}(\beta), \dots, P _ {iJ}(\beta))'$. For any $v = (v _ {1}', \dots, v _ {J}')' \in ℝ^{Jk}$, set $u _ {i j} := X _ {i}'v _ {j}$ and $\bar{u} _ {i} := \sum _ {j=1}^{J} P _ {ij}(\beta)u _ {ij}$; by the Cauchy–Schwarz inequality on the probability weights $P _ {ij}(\beta) \gt 0$ ($\sum _ {j=1}^{J} P _ {ij}(\beta) = 1$), $\bar{u} _ {i}^{2} = \bigl(\sum _ {j=1}^{J}\sqrt{P _ {ij}(\beta)}\thinspace\sqrt{P _ {ij}(\beta)}u _ {ij}\bigr)^{2} \le \bigl(\sum _ {j=1}^{J} P _ {ij}(\beta)\bigr)\bigl(\sum _ {j=1}^{J} P _ {ij}(\beta)u _ {ij}^{2}\bigr) = \sum _ {j=1}^{J} P _ {ij}(\beta)u _ {ij}^{2}$, so $v'\bigl(\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'}\bigr)v = -\sum _ {i=1}^{n}\sum _ {j=1}^{J} P _ {ij}(\beta)(u _ {ij} - \bar{u} _ {i})^{2} \le 0$, proving global concavity. However, on unnormalized $\beta \in ℝ^{Jk}$, $\ell _ {n}(\beta)$ is *never* strictly concave because $v = 𝟏 _ {J} \otimes c$ ($c \in ℝ^{k} \setminus \lbrace0\rbrace$) yields $u _ {ij} = X _ {i}'c = \bar{u} _ {i}$ and $\nabla^{2}\ell _ {n}(\beta)v = 0$. Imposing the base normalization $\beta _ {J} = 0$ restricts to $\beta _ {-J} = (\beta _ {1}', \dots, \beta _ {J-1}')' \in ℝ^{(J-1)k}$, where $u _ {i J} = 0$ and the $(J-1)\times(J-1)$ multinomial covariance block $\Lambda _ {-J}(P _ {i}) := \mathop{\mathrm{diag}}\nolimits(P _ {i,-J}) - P _ {i,-J}P _ {i,-J}'$ satisfies $w'\Lambda _ {-J}(P _ {i})w = \sum _ {j=1}^{J-1} P _ {ij}(w _ {j} - \bar{w})^{2} + P _ {iJ}\bar{w}^{2} \gt 0$ for all $w \in ℝ^{J-1} \setminus \lbrace0\rbrace$ (since every $P _ {ij} \gt 0$); hence $\nabla _ {\beta _ {-J}}^{2}\ell _ {n}(\beta _ {-J}) \lt 0$ is strictly negative definite everywhere if and only if $\sum _ {i=1}^{n} X _ {i}X _ {i}' \gt 0$. Strict concavity guarantees uniqueness of any finite MLE, while finite-sample existence additionally requires absence of complete or quasi-complete separation across categories (Albert and Anderson (1984)); asymptotically, under i.i.d. sampling with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼[XX'] \gt 0$, global concavity yields existence w.p.a. 1, consistency, and $\sqrt{n}$-asymptotic normality without parameter-space compactness (Newey and McFadden (1994, Theorem 2.7 for consistency and Theorem 3.3 for asymptotic normality, whose Hessian envelope $𝔼\sup _ {\theta \in 𝒩}\Vert\nabla _ {\theta\theta}\ell\Vert \le 𝔼\Vert X\Vert^{2} \lt \infty$ is met)).

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 89-107; manuscript p. 832.

**Note (references).** (1) Albert, A. and J. A. Anderson (1984): “On the existence of maximum likelihood estimates in logistic regression models,” *Biometrika*, 71, 1-10. · [DOI 10.1093/biomet/71.1.1](https://doi.org/10.1093/biomet/71.1.1) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

[Next part](part_02.md)
