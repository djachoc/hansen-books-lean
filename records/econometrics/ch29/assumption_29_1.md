[Econometrics: records](../README.md) / [`ch29`](README.md)

### Assumption 29.1

**Depends on:** Definition (29.11 Lasso regression fit), Definition (29.11 restricted eigenvalue cone)

**Regime.** Asymptotic as n -> infinity; scaled design matrix Q_n = n^{-1} X'X restricted to cone B.

**Statement.**
**Assumption 29.1 Restricted Eigenvalue Condition (REC)**
With probability approaching 1 as $n \rightarrow \infty$

$$
    \min _ {b \in B} \frac{b^{\prime} 𝑸 _ {n} b}{b^{\prime} b} \geq c^{2}\gt0 . \qquad (29.13)
$$

**Note (addendum).** Mathematical completion: Because $0 \in B$ makes the Rayleigh quotient $b^{\prime}𝑸 _ {n}b/(b^{\prime}b) = 0/0$ undefined at $b = 0$, read the minimum in (29.13) over $b \in B \setminus \lbrace0\rbrace$, or equivalently write the zero-safe homogeneous inequality $b^{\prime}𝑸 _ {n}b \ge c^{2}\Vert b\Vert _ {2}^{2}$ for all $b \in B$ as in Wainwright (2019, Definition 7.12) (which also remains vacuously true when $\beta = 0$ makes $B = \lbrace0\rbrace$; when $B \ne \lbrace0\rbrace$, continuity on the compact intersection $B \cap \lbrace b \in ℝ^{p} : \Vert b\Vert _ {2} = 1\rbrace$ ensures the minimum is attained). Note that (29.13) is defined relative to $S = \mathop{\mathrm{supp}}\nolimits(\beta)$, whereas Bickel, Ritov, and Tsybakov (2009, Section 3) impose it uniformly over all $S \subset \lbrace1, \dots, p\rbrace$ with $\vert S\vert \le s$; for i.i.d. Gaussian rows $X _ {i} \sim \mathrm{N}(0, \Sigma)$ with $\lambda _ {\min}(\Sigma) \ge \kappa _ {0} \gt 0$, $\max _ {j}\Sigma _ {jj} \le \rho^{2} \lt \infty$, and $s(\log p)/n \to 0$, Raskutti, Wainwright, and Yu (2010, Theorem 1) (Wainwright (2019, Theorem 7.16)) prove this uniform RE condition holds w.p.a. 1 (extended to sub-Gaussian designs by Rudelson and Zhou (2013, Theorem 1)). A strictly weaker design condition sufficient for the prediction and $\ell _ {1}$ bounds (29.15)–(29.16) is the Compatibility Condition $b^{\prime}𝑸 _ {n}b \ge c _ {\mathrm{comp}}^{2}\Vert b _ {1}\Vert _ {1}^{2}/\Vert\beta\Vert _ {0}$ for all $b \in B$ (van de Geer and Bühlmann (2009, Section 2)).

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 452-457; manuscript p. 935.

**Note (references).** (1) Bickel, Peter J., Ya’acov Ritov, and Alexandre B. Tsybakov (2009): “Simultaneous analysis of Lasso and Dantzig selector,” *The Annals of Statistics*, 37, 1705-1732. · [DOI 10.1214/08-aos620](https://doi.org/10.1214/08-aos620) (2) Raskutti, Garvesh, Martin J. Wainwright, and Bin Yu (2010): “Restricted eigenvalue properties for correlated Gaussian designs,” *Journal of Machine Learning Research*, 11, 2241-2259. · No DOI, ISBN or JSTOR identifier found. (3) Rudelson, Mark and Shuheng Zhou (2013): “Reconstruction from anisotropic random measurements,” *IEEE Transactions on Information Theory*, 59, 3434-3447. · [DOI 10.1109/tit.2013.2243201](https://doi.org/10.1109/tit.2013.2243201) (4) van de Geer, Sara A. and Peter Bühlmann (2009): “On the conditions used to prove oracle results for the Lasso,” *Electronic Journal of Statistics*, 3, 1360-1392. · [DOI 10.1214/09-ejs506](https://doi.org/10.1214/09-ejs506) (5) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/SparseAssumptions.lean#L38-L46)
