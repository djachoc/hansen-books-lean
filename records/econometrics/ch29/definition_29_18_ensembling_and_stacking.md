[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.18 ensembling and stacking)

**Depends on:** none

**Statement.**
Ensembling is the term used in machine learning for model averaging across machine learning algorithms. Ensembling is popular in applied machine learning.

We discussed model averaging models in Sections 28.26-28.31. Ensembling for machine learning can use many of the same methods. One popular method known as **stacking** is the same as Jackknife Model Averaging discussed in Section 28.29. This selects the model averaging weights by minimizing a cross-validation criterion, subject to the constraint that the weights are non-negative and sum to one.

**Note (addendum).** Mathematical completion: Given $M \ge 2$ candidate learners $(\widehat{m} _ {1}, \dots, \widehat{m} _ {M})$ and $K$-fold cross-fitted out-of-fold predictions $\widetilde{Y} _ {im} := \widehat{m} _ {m}^{(-k(i))}(X _ {i})$ (which generalize linear leave-one-out JMA to arbitrary nonlinear/tree/regularized learners where Sherman–Morrison shortcuts do not apply; Wolpert (1992); Breiman (1996b)), stacking selects weights on the compact convex probability simplex $𝒮 _ {M} := \lbrace w \in ℝ^{M} : w _ {m} \ge 0,\mkern5mu \sum _ {m=1}^{M} w _ {m} = 1\rbrace$ by solving the convex quadratic program $\widehat{w} _ {\mathrm{stack}} \in \mathop{\mathrm{argmin}}\nolimits _ {w \in 𝒮 _ {M}} \sum _ {i=1}^{n}(Y _ {i} - \sum _ {m=1}^{M} w _ {m}\widetilde{Y} _ {im})^{2}$. Because the objective is continuous and convex on compact $𝒮 _ {M}$, a measurable minimizer always exists (unique whenever the centered prediction differences $\lbrace\widetilde{𝒀} _ {m} - \widetilde{𝒀} _ {M}\rbrace _ {m=1}^{M-1}$ are linearly independent), and imposing $w \in 𝒮 _ {M}$ prevents extreme collinearity inflation when candidate learners produce nearly identical predictions (`Definition (28.30 Granger-Ramanathan weights)`). Moreover, van der Laan, Polley, and Hubbard (2007, Theorem 1) establish a finite-sample oracle inequality for $K$-fold cross-validated stacking (Super Learner) under uniformly bounded losses, proving it achieves the risk of the infeasible best simplex combination up to $O((\log M)/n)$.

**Note.** Section 29.18 Ensembling. Source passage: Ch_29/Ch_29.md, lines 692-692, 696-696; manuscript p. 943-944.

**Note (references).** (1) Breiman, Leo (1996): “Stacked regressions,” *Machine Learning*, 24, 49-64. · [DOI 10.1023/a:1018046112532](https://doi.org/10.1023/a:1018046112532) (2) van der Laan, Mark J., Eric C. Polley, and Alan E. Hubbard (2007): “Super learner,” *Statistical Applications in Genetics and Molecular Biology*, 6, Issue 1. · [DOI 10.2202/1544-6115.1309](https://doi.org/10.2202/1544-6115.1309) (3) Wolpert, David H. (1992): “Stacked generalization,” *Neural Networks*, 5, 241-259. · [DOI 10.1016/S0893-6080(05)80023-1](https://doi.org/10.1016/S0893-6080%2805%2980023-1)
