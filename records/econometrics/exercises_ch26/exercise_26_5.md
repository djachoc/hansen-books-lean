[Econometrics: records](../README.md) / [`exercises_ch26`](README.md)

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
