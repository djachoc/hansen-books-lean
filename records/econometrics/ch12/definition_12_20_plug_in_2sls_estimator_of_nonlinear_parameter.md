[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.20 plug-in 2SLS estimator of nonlinear parameter)

**Depends on:** Definition (12.12 two-stage least squares estimator)

**Statement.**
Specifically, given a function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ we define the parameter $\theta=r(\beta)$. Given $\widehat{\beta} _ {2 \text { sls }}$ a natural estimator of $\theta$ is $\widehat{\theta} _ {2 \text { sls }}=r\left(\widehat{\beta} _ {2 \text { sls }}\right)$.

**Note (addendum).** Mathematical completion: In econometric applications (such as the experience-maximizing ratio $r(\beta) = -50\beta _ {\mathrm{exp}}/\beta _ {\mathrm{exp}^{2}}$ in `Example (12.20 Card return to experience delta method estimates)`), $r$ is often defined only on an open subset $𝒰 \subseteq ℝ^{k}$ containing the true parameter $\beta$ (e.g., $\lbrace\beta _ {\mathrm{exp}^{2}} \neq 0\rbrace$) rather than on all of $ℝ^{k}$. For Lean 4 total-function formalization, one extends $r$ Borel-measurably outside $𝒰$ (e.g., to $0 \in ℝ^{q}$ on $ℝ^{k} \setminus 𝒰$); under `Assumption 12.1`, $\widehat{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta \in 𝒰$ implies $ℙ(\widehat{\beta} _ {2\mathrm{sls}} \in 𝒰) \to 1$, so the extension coincides with $r(\widehat{\beta} _ {2\mathrm{sls}})$ with probability approaching ${1}$.

**Note.** Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1286-1286; manuscript p. 358.
