<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch26.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 18 entries (18 Exercise); 18 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 26.1

**Depends on:** Definition (26.3 simple multinomial logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.1** For the multinomial logit model (26.2) show that $0 \leq P _ {j}(x) \leq 1$ and $\sum _ {j=1}^{J} P _ {j}(x)=1$.

**Referenced equations:**

$$
    P _ {j}(x)=\frac{\exp \left(x^{\prime} \beta _ {j}\right)}{\sum _ {\ell=1}^{J} \exp \left(x^{\prime} \beta _ {\ell}\right)} . \qquad (26.2)
$$

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 787-787; manuscript p. 851.

---

### Exercise 26.2

**Depends on:** Definition (26.3 simple multinomial logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.2** Show that $P _ {j}(x)$ in the multinomial logit model (26.2) only depends on the coefficient differences $\beta _ {j}-\beta _ {J}$.

**Referenced equations:**

$$
    P _ {j}(x)=\frac{\exp \left(x^{\prime} \beta _ {j}\right)}{\sum _ {\ell=1}^{J} \exp \left(x^{\prime} \beta _ {\ell}\right)} . \qquad (26.2)
$$

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 789-789; manuscript p. 851.

---

### Exercise 26.3

**Depends on:** Definition (26.3 simple multinomial logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.3** For the multinomial logit model (26.2) show that the marginal effects equal (26.4).

**Referenced equations:**

$$
    P _ {j}(x)=\frac{\exp \left(x^{\prime} \beta _ {j}\right)}{\sum _ {\ell=1}^{J} \exp \left(x^{\prime} \beta _ {\ell}\right)} . \qquad (26.2)
$$

$$
    \delta _ {j}(x)=\frac{\partial}{\partial x} P _ {j}(x)=P _ {j}(x)\left(\beta _ {j}-\sum _ {\ell=1}^{J} \beta _ {\ell} P _ {\ell}(x)\right) . \qquad (26.4)
$$

**Note.** Asks for a proof of Result (26.3 multinomial logit marginal effects). Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 791-791; manuscript p. 851.

---

### Exercise 26.4

**Depends on:** Definition (26.4 conditional logit model), Theorem 26.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.4** Show that (26.8) holds for the conditional logit model.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the error vector $(\varepsilon _ {1}, \dots, \varepsilon _ {J})$ is conditionally independent of $(W, X)$—so conditional on $(W, X) = (w, x)$, $\varepsilon _ {1}, \dots, \varepsilon _ {J}$ are i.i.d. with the Type I extreme value CDF of `Definition 26.1`.

**Note.** Asks for a proof of Result (26.4 conditional logit response probabilities). Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 793-793; manuscript p. 851.

---

### Exercise 26.5

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.5** For the conditional logit model (26.8) show that the marginal effects are (26.9) and (26.10).

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

$$
    \delta _ {j j}(w, x)=\frac{\partial}{\partial x _ {j}} P _ {j}(w, x)=\gamma P _ {j}(w, x)\left(1-P _ {j}(w, x)\right) \qquad (26.9)
$$

$$
    \delta _ {j \ell}(w, x)=\frac{\partial}{\partial x _ {\ell}} P _ {j}(w, x)=-\gamma P _ {j}(w, x) P _ {\ell}(w, x) . \qquad (26.10)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Treat the alternative-specific regressor vectors $x _ {1}, \dots, x _ {J} \in ℝ^{k _ {X}}$ and individual-specific vector $w \in ℝ^{k _ {W}}$ as functionally independent continuous arguments (with $j \ne \ell$ in (26.10)).

**Note.** Asks for a proof of Result (26.4 conditional logit marginal effects). Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 795-795; manuscript p. 851.

---

### Exercise 26.6

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.6** Show that $P _ {j}(w, x)$ in the conditional logit model (26.8) only depends on the coefficient differences $\beta _ {j}-\beta _ {J}$ and variable differences $x _ {j}-x _ {J}$.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 797-797; manuscript p. 851.

---

### Exercise 26.7

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit marginal effects), Definition (26.4 conditional logit average marginal effects)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.7** In the conditional logit model find an estimator for $\mathrm{AME} _ {j j}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. random sample $\lbrace(Y _ {i}, W _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and a consistent parameter estimator $\widehat{\theta} = (\widehat{\beta} _ {1}, \dots, \widehat{\beta} _ {J-1}, \widehat{\gamma})$ obtained under the base normalization $\beta _ {J} = 0$ and the conditional-logit identification conditions of `Definition (26.4 conditional logit model)`.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 799-799; manuscript p. 851.

---

### Exercise 26.8

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.8** Show (26.11).

**Referenced equations:**

$$
    \frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)}=\frac{\exp \left(W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma\right)}{\exp \left(W^{\prime} \beta _ {\ell}+X _ {\ell}^{\prime} \gamma\right)} . \qquad (26.11)
$$

**Note.** Asks for a proof of Result (26.5 logit odds ratio and IIA). Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 801-801; manuscript p. 851.

---

### Exercise 26.9

**Depends on:** Definition (26.4 conditional logit model), Result (26.5 logit odds ratio and IIA)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.9** In the conditional logit model with no alternative-invariant regressors $W$ show that (26.11) implies $P _ {j}(x) / P _ {\ell}(x)=\exp \left(\left(x _ {j}-x _ {\ell}\right)^{\prime} \gamma\right)$.

**Referenced equations:**

$$
    \frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)}=\frac{\exp \left(W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma\right)}{\exp \left(W^{\prime} \beta _ {\ell}+X _ {\ell}^{\prime} \gamma\right)} . \qquad (26.11)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret "no alternative-invariant regressors $W$" as setting $W'\beta _ {j} \equiv 0$ for all $j = 1, \dots, J$—including the exclusion of alternative-specific intercepts (constants)—so the utility specification is pure conditional logit (26.6), $U _ {j}^{\ast} = X _ {j}'\gamma + \varepsilon _ {j}$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 803-803; manuscript p. 851.

---

### Exercise 26.10

**Depends on:** Definition (26.6 nested logit model), Theorem 26.2, Definition (26.5 independence of irrelevant alternatives)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.10** Take the nested logit model. If $k$ and $\ell$ are alternatives in the same group $j$, show that the ratio $P _ {j k} / P _ {j \ell}$ is independent of variables in the other groups. What does this mean?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the dissimilarity parameters satisfy $0 \lt \tau _ {m} \le 1$ for every group $m = 1, \dots, J$ (in particular $\tau _ {j} \gt 0$) and deterministic utilities take the form $\mu _ {jk} = W'\beta _ {jk} + X _ {jk}'\gamma$ where $X _ {j k}$ depends only on alternative $j k$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 805-805; manuscript p. 851.

---

### Exercise 26.11

**Depends on:** Definition (26.6 nested logit model), Theorem 26.2, Definition (26.5 independence of irrelevant alternatives)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.11** Take the nested logit model. For groups $j$ and $\ell$, show that the ratio $P _ {j} / P _ {\ell}$ is independent of variables in the other groups. What does this mean?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $j \ne \ell$, dissimilarity parameters satisfy $0 \lt \tau _ {m} \le 1$ for all $m = 1, \dots, J$, and each $\mu _ {mk} = W'\beta _ {mk} + X _ {mk}'\gamma$ depends only on $W$ and variables in group $m$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 807-807; manuscript p. 851.

---

### Exercise 26.12

**Depends on:** Definition (26.3 simple multinomial logit), Definition (26.3 multinomial logit MLE), Example (26.2 CPS marital status probabilities), Example (26.3 CPS marital status multinomial logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.12** Use the `cps09mar` dataset and the subset of men. Estimate a multinomial logit model for marriage status similar to Figure 26.1 as a function of *age*. How do your findings compare with those for women?

**Note (addendum).** Mathematical completion (problem hypotheses): To match Figure 26.1 (`Example (26.2 CPS marital status probabilities)` and `Example (26.3 CPS marital status multinomial logit)`), partition `marital` into the same $J = 4$ categories (married `marital` ${\in \lbrace1, 2, 3, 4\rbrace}$ including widowed, divorced, separated, and never married), restrict to the analogous education group (college-educated men), use a quadratic spline in `age` with a single knot at age ${40}$, and normalize one base alternative $\beta _ {J} = 0$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 809-809; manuscript p. 851.

---

### Exercise 26.13

**Depends on:** Definition (26.3 simple multinomial logit), Definition (26.3 multinomial logit MLE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.13** Use the `cps09mar` dataset and the subset of women with ages up to 35. Estimate a multinomial logit model for marriage status as linear functions of *age* and *education*. Interpret your results.

**Note (addendum).** Mathematical completion (problem hypotheses): Partition `marital` into the $J = 4$ categories of `Example (26.2 CPS marital status probabilities)`, impose a base alternative normalization $\beta _ {J} = 0$, and verify that all four categories have positive counts without separation in the `age <= 35` subsample.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 811-811; manuscript p. 851.

---

### Exercise 26.14

**Depends on:** Definition (26.6 nested logit model), Definition (26.6 nested logit MLE), Example (26.2 CPS marital status probabilities)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.14** Use the `cps09mar` dataset and the subset of women. Estimate a nested logit model for marriage status as a function of *age*. Describe how you decide on the grouping of alternatives.

**Note (addendum).** Mathematical completion (problem hypotheses): Because `age` is an individual-specific (alternative-invariant) regressor $W$ with no alternative-varying regressors $X _ {j k}$, identification of the dissimilarity parameters $\tau _ {j} \in (0, 1]$ on multi-alternative nests ($K _ {j} \ge 2$) requires allowing the `age` coefficients $\beta _ {jk}$ to vary across alternatives *within* nests (fixing one base alternative $\beta _ {JK _ {J}} = 0$ and setting $\tau _ {j} = 1$ on any singleton nest with $K _ {j} = 1$; if `age` slopes vary only across groups as in Stata `nlogit`'s default upper-level specification, $\tau _ {j}$ is absorbed into the intercepts and is unidentified).

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 813-813; manuscript p. 851.

---

### Exercise 26.15

**Depends on:** Definition (26.4 conditional logit model), Definition (26.4 conditional logit MLE), Example (26.4 Koppelman transportation conditional logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.15** Use the `Koppelman` dataset. Estimate conditional logit models similar to those reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for conditional logit with the same variables. Note: the regressors used in Table 26.1 are *cost*, *intime*, *income*, and *urban*.
(b) Add the variable *outtime*, which is out-of-vehicle time.
(c) Replace *intime* with *time=intime+outtime*.
(d) Replace *cost* and *intime* with log(*cost*) and log(*intime*).

**Note (addendum).** Mathematical completion (problem hypotheses): Replicating Table 26.1 requires setting `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$) and including alternative-specific constants together with `income` and `urban` slopes for `air`, `bus`, and `car`; part (d) additionally requires strict positivity $\mathtt{cost} _ {ij} \gt 0$ and $\mathtt{intime} _ {ij} \gt 0$ across all observations and alternatives.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 815-820; manuscript p. 852.

---

### Exercise 26.16

**Depends on:** Definition (26.6 nested logit model), Definition (26.6 nested logit MLE), Example (26.4 Koppelman transportation conditional logit), Example (26.6 Koppelman transportation nested logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.16** Use the `Koppelman` dataset. Estimate a nested logit model similar to those reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for nested logit with the same variables. Note: You will need to constrain the dissimilarity parameter for \{train, bus\}.
(b) Replace *cost* and *intime* with log(*cost*) and log(*intime*).
(c) Use the groupings \{car\} and \{train, bus, air\}. Why (or why not) might this nesting make sense?
(d) Use the groupings \{air\} and \{train, bus, car\}.Why (or why not) might this nesting make sense?

**Note (addendum).** Mathematical completion (problem hypotheses): Set `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$) with alternative-specific constants for `air`, `bus`, and `car`, require $\mathtt{cost} _ {ij} \gt 0$ and $\mathtt{intime} _ {ij} \gt 0$ in part (b), and in parts (c)–(d) fix the dissimilarity parameter of the singleton nest ($\lbrace\mathtt{car}\rbrace$ or $\lbrace\mathtt{air}\rbrace$, $K _ {j} = 1$) to $\tau = 1$ (since it is unidentified) while constraining the three-alternative nest's dissimilarity parameter to $(0, 1]$ if the unconstrained maximizer exceeds ${1}$.

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 822-827; manuscript p. 852.

---

### Exercise 26.17

**Depends on:** Definition (26.7 mixed logit model and log-likelihood), Definition (26.7 Monte Carlo integration for mixed logit), Example (26.4 Koppelman transportation conditional logit), Example (26.7 Koppelman transportation mixed logit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.17** Use the `Koppelman` dataset. Estimate a mixed logit model similar to that reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for mixed logit with the same variables.
(b) Replace *intime* with *time=intime+outtime*.
(c) Treat the coefficient on *intime* as the negative of a lognormal random variable. (Replace *intime* with *nintime=-intime* and treat the coefficient as lognormally distributed.) How do you compare the results of the estimated models?

**Note (addendum).** Mathematical completion (problem hypotheses): Set `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$) with fixed slopes on `cost`, `income`, `urban`, and constants; because simulated maximum likelihood (`Definition (26.7 Monte Carlo integration for mixed logit)`) depends on the pseudo-random (or Halton) draw sequence of size $G$, exact numerical replication requires specifying $G$ and the random seed (with $G$ large enough that simulation error is negligible). Note in part (c) that if the random coefficient on `nintime = -intime` is $\exp(\zeta)$ with $\zeta \sim \mathrm{N}(\mu _ {\zeta}, \sigma _ {\zeta}^{2})$, the implied population mean and variance of the `intime` slope are $-\exp(\mu _ {\zeta} + \sigma _ {\zeta}^{2}/2)$ and $\exp(2\mu _ {\zeta} + \sigma _ {\zeta}^{2})(e^{\sigma _ {\zeta}^{2}} - 1)$ (`hansen_2022_probabilitystatistics :: Result (3.22 lognormal moments)`).

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 829-833; manuscript p. 852.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Exercise 26.18

**Depends on:** Definition (26.9 general multinomial probit and differenced utility), Definition (26.9 GHK simulated maximum likelihood), Example (26.4 Koppelman transportation conditional logit), Example (26.9 Koppelman transportation general multinomial probit)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 26.18** Use the `Koppelman` dataset. Estimate a general multinomial probit model similar to that reported in Table 26.1 but with the following modifications. For each case report the estimated coefficients and standard errors for the cost and time variables, the log-likelihood, and describe how the results change.

(a) Replicate the results of Table 26.1 for multinomial probit with the same variables.
(b) Replace *cost* and *intime* with log(*cost*) and log(*intime*).

**Note (addendum).** Mathematical completion (problem hypotheses): Replicating Table 26.1 requires setting `train` as the base alternative ($\beta _ {\mathtt{Train}} = 0$), `air` as the scale alternative with differenced error variance normalized to $\mathop{\mathrm{var}}\nolimits(\varepsilon _ {\mathtt{Air}} - \varepsilon _ {\mathtt{Train}}) = 2$ (`Example (26.9 Koppelman transportation general multinomial probit)`), positive definiteness of the ${3 \times 3}$ differenced covariance matrix $\Sigma _ {\mathtt{Train}} \gt 0$, a specified GHK simulation draw count $R$ and seed, and $\mathtt{cost} _ {ij} \gt 0$, $\mathtt{intime} _ {ij} \gt 0$ in part (b).

**Note.** Section 26.14 Exercises. Source passage: Ch_26/Ch_26.md, lines 835-838; manuscript p. 852.
