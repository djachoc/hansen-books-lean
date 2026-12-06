[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.16

**Depends on:** Definition (9.2 absolute t-statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.16** Consider two alternative regression models

$$
    \begin{aligned}[t]
    Y & =X _ {1}^{\prime} \beta _ {1}+e _ {1} \cr
    𝔼\left[X _ {1} e _ {1}\right] & =0
    \end{aligned} \qquad (9.21)
$$

$$
    \begin{aligned}[t]
    Y & =X _ {2}^{\prime} \beta _ {2}+e _ {2} \cr
    𝔼\left[X _ {2} e _ {2}\right] & =0
    \end{aligned} \qquad (9.22)
$$

where $X _ {1}$ and $X _ {2}$ have at least some different regressors. (For example, (9.21) is a wage regression on geographic variables and (2) is a wage regression on personal appearance measurements.) You want to know if model (9.21) or model (9.22) fits the data better. Define $\sigma _ {1}^{2}=𝔼\left[e _ {1}^{2}\right]$ and $\sigma _ {2}^{2}=𝔼\left[e _ {2}^{2}\right]$. You decide that the model with the smaller variance fit (e.g., model (9.21) fits better if $\sigma _ {1}^{2}\lt\sigma _ {2}^{2}$.) You decide to test for this by testing the hypothesis of equal fit $ℍ _ {0}: \sigma _ {1}^{2}=\sigma _ {2}^{2}$ against the alternative of unequal fit $ℍ _ {1}: \sigma _ {1}^{2} \neq \sigma _ {2}^{2}$. For simplicity, suppose that $e _ {1 i}$ and $e _ {2 i}$ are observed.

(a) Construct an estimator $\widehat{\theta}$ of $\theta=\sigma _ {1}^{2}-\sigma _ {2}^{2}$.

(b) Find the asymptotic distribution of $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$.

(c) Find an estimator of the asymptotic variance of $\widehat{\theta}$.

(d) Propose a test of asymptotic size $\alpha$ of $ℍ _ {0}$ against $ℍ _ {1}$.

(e) Suppose the test accepts $ℍ _ {0}$. Briefly, what is your interpretation?

**Note (printed slip).** The parenthetical example calls the second model “(2)”; read (9.22), the label of the second displayed regression.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace(e _ {1i}, e _ {2i})\rbrace _ {i=1}^{n}$ is an i.i.d. sample with finite fourth moments $𝔼[e _ {1}^{4}] \lt \infty$ and $𝔼[e _ {2}^{4}] \lt \infty$, and for parts (b)–(d) assume non-degeneracy $\mathop{\mathrm{var}}\nolimits[e _ {1}^{2} - e _ {2}^{2}] \gt 0$ (ruling out $e _ {1}^{2} - e _ {2}^{2} = \sigma _ {1}^{2} - \sigma _ {2}^{2}$ almost surely, as occurs when the two population regressions coincide on nested models under Vuong (1989)).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1150-1176; manuscript p. 252.

**Note (references).** (1) Vuong, Quang H. (1989): “Likelihood ratio tests for model selection and non-nested hypotheses,” *Econometrica*, 57, 307-333. · [DOI 10.2307/1912557](https://doi.org/10.2307/1912557)
