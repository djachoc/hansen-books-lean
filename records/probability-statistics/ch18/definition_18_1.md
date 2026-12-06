[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition 18.1

**Depends on:** none

**Statement.**
**Definition 18.1** $S _ {n}(\theta)$ **converges in probability** to $S(\theta)$ **uniformly** over $\theta \in \Theta$ if

$$
    \sup _ {\theta \in \Theta}\left\Vert S _ {n}(\theta)-S(\theta)\right\Vert \xrightarrow[p]{ } 0 \text {. }
$$

**Note (addendum).** Mathematical completion: Here $S _ {n}(\theta)$ and $S(\theta)$ take values in a common normed space $(ℝ^{d}, \Vert\cdot\Vert)$. When $\Theta$ is uncountable, the supremum $M _ {n} := \sup _ {\theta \in \Theta}\Vert S _ {n}(\theta) - S(\theta)\Vert \in [0, \infty]$ need not be $(\Omega, ℱ)$-measurable even if each $S _ {n}(\theta)$ and $S(\theta)$ is measurable (for example, on $\Omega = [0, 1]$ with Borel sets, Lebesgue measure, $X _ {1}(\omega) = \omega$, and a non-Borel set $A \subset [0, 1]$, $S _ {n}(\theta) = \mathbb{1}\lbrace X _ {1} = \theta\rbrace\mathbb{1}\lbrace\theta \in A\rbrace$ is Borel measurable for every $\theta \in [0, 1]$ with $S(\theta) = 0$, yet $\sup _ {\theta \in [0, 1]}\vert S _ {n}(\theta)\vert = \mathbb{1} _ {A}$ is non-measurable). Formalization therefore requires either (i) pointwise separability—existence of a countable subset $\Theta _ {0} \subset \Theta$ such that $\sup _ {\theta \in \Theta}\Vert S _ {n}(\theta) - S(\theta)\Vert = \sup _ {\theta \in \Theta _ {0}}\Vert S _ {n}(\theta) - S(\theta)\Vert$ almost surely for each $n$ (making $M _ {n}$ a.s. equal to a countable measurable supremum)—or (ii) convergence in Hoffmann-Jørgensen outer probability $ℙ^{\ast}(M _ {n} \gt \epsilon) \to 0$ (equivalently $M _ {n}^{\ast} \xrightarrow{p} 0$ for the minimal measurable majorant $M _ {n}^{\ast}$ of van der Vaart and Wellner (2023, Lemma 1.2.1) and Kosorok (2008, Lemma 6.3)) for every ${\epsilon \gt 0}$, where $ℙ^{\ast}(B) := \inf\lbrace ℙ(U) : B \subset U \in ℱ\rbrace$ as in van der Vaart and Wellner (2023, Definition 1.9.1). For the scalar M-estimation criterion specialization and proof that uniform convergence yields consistency of sample minimizers (motivating Figures 18.1 and 18.2), see `hansen_2022_econometrics :: Definition 22.1` and `hansen_2022_econometrics :: Theorem 22.1`.

**Note.** Section 18.3 Glivenko-Cantelli Theorem. Source passage: Ch_18/Ch_18.md, lines 46-50; manuscript p. 357.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)
