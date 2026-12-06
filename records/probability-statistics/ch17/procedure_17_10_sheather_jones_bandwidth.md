[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Procedure (17.10 Sheather-Jones bandwidth)

**Depends on:** Definition (17.10 plug-in bandwidth), Result (17.10 MSE-optimal pilot bandwidth), Result (17.10 normal-reference pilot bandwidths), Definition (17.10 derivative roughness estimator), Theorem 17.3

**Statement.**
Sheather and Jones (1991) improved on the plug-in bandwidth with the following algorithm which takes into account the interactions between $h$ and $b _ {2}$. Take the two equations for optimal $h$ and $b _ {2}$ with $S _ {2}$ and $S _ {3}$ replaced with the reference estimates $\widetilde{S} _ {2}$ and $\widetilde{S} _ {3}$

$$
    \begin{aligned}
    h & =\left(\frac{R _ {K}}{\widetilde{S} _ {2}}\right)^{1 / 5} n^{-1 / 5} \cr
    b _ {2} & =\left(\sqrt{\frac{2}{\pi}} \frac{3}{\widetilde{S} _ {3}}\right)^{1 / 7} n^{-1 / 7} .
    \end{aligned}
$$

Solve the first equation for $n$ and plug it into the second equation, viewing it as a function of $h$. We obtain

$$
    b _ {2}(h)=\left(\sqrt{\frac{2}{\pi}} \frac{3}{R _ {K}} \frac{\widetilde{S} _ {2}}{\widetilde{S} _ {3}}\right)^{1 / 7} h^{5 / 7} .
$$

Now use $\widetilde{b} _ {2}(h)$ to make the estimator $\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)$ a function of $h$. Find the $h$ which is the solution to the equation

$$
    h=\left(\frac{R _ {K}}{\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.20)
$$

The solution for $h$ must be found numerically but it is fast to solve by the Newton-Raphson method. Theoretical and simulation analysis have shown that the resulting bandwidth $h$ and density estimator $\widehat{f}(x)$ perform quite well in a range of contexts.

When the kernel $K(u)$ is Gaussian the relevant formulae are

$$
    b _ {2}(h)=1.357\left(\frac{\widetilde{S} _ {2}}{\widetilde{S} _ {3}}\right)^{1 / 7} h^{5 / 7}
$$

and

$$
    h=\frac{0.776}{\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)^{1 / 5}} n^{-1 / 5} .
$$

**Note (printed slip).** The pilot displayed as b₂(h) is called b̃₂(h) in the next sentence and in (17.20). Both denote the same pilot in this algorithm.

**Note (addendum).** Mathematical completion: Solving $h = (R _ K / \widetilde{S} _ 2)^{1/5}n^{-1/5}$ gives $n^{-1} = (\widetilde{S} _ 2 / R _ K)h^5$, which inserted into $b _ 2 = (\sqrt{2/\pi}\thinspace3 / \widetilde{S} _ 3)^{1/7}n^{-1/7}$ ($\mu _ 4 = 3$) yields $b _ 2(h) = \bigl(\sqrt{2/\pi}(3/R _ K)(\widetilde{S} _ 2/\widetilde{S} _ 3)\bigr)^{1/7}h^{5/7}$; for the Gaussian kernel $K = \phi$, $R _ \phi = (2\sqrt{\pi})^{-1}$ gives the exact factors $(6\sqrt{2})^{1/7} = 72^{1/14} \approx 1.357271$ and $R _ \phi^{1/5} = (2\sqrt{\pi})^{-1/5} = (4\pi)^{-1/10} \approx 0.776388$ (rounded in the text to ${1.357}$ and ${0.776}$; Sheather and Jones (1991)). Provided a positive sample scale estimate $\widehat{\sigma} \gt 0$ is inserted into $\widetilde{b} _ 2$ and $\widetilde{b} _ 3$, we have $\widetilde{S} _ 2, \widetilde{S} _ 3 \gt 0$, so $c := \bigl(\sqrt{2/\pi}(3/R _ K)(\widetilde{S} _ 2/\widetilde{S} _ 3)\bigr)^{1/7} \gt 0$ and $\widehat{S} _ 2(b) \gt 0$ for all $b \gt 0$. Rewriting the fixed-point equation (17.20) as $\Psi(h) := h^5 \widehat{S} _ 2(c h^{5/7}) - R _ K / n = 0$, observe that $\Psi \in C^\infty((0, \infty))$ with $h^5 \widehat{S} _ 2(c h^{5/7}) = c^{-5}h^{10/7}\cdot\frac{1}{n^2}\sum _ {i=1}^n\sum _ {j=1}^n \phi^{(4)}\negthinspace\left(\frac{X _ i - X _ j}{c h^{5/7}}\right)$; because $\phi^{(4)}(u) = (u^4 - 6u^2 + 3)\phi(u)$ is bounded on $ℝ$ with $\phi^{(4)}(0) = 3/\sqrt{2\pi} \gt 0$, we have $\lim _ {h \to 0^+}\Psi(h) = -R _ K / n \lt 0$ and $\Psi(h) \sim \frac{3 c^{-5}}{\sqrt{2\pi}}h^{10/7} \to +\infty$ as $h \to +\infty$, so the Intermediate Value Theorem guarantees that (17.20) admits at least one positive root $h \in (0, \infty)$ on every sample (note that $\Psi$ need not be globally monotone on strongly clustered samples, where Sheather and Jones (1991) select the largest root via safeguarded root-bracketing on $(0, \infty){}$). Under smooth $f$, Sheather and Jones (1991) prove the rapid relative convergence rate $\widehat{h} _ {\mathrm{SJ}} / h _ 0 - 1 = O _ p(n^{-5/14})$ (refined to $O _ p(n^{-1/2})$ via higher-order bias correction in Hall, Sheather, Jones, and Marron (1991)), substantially faster than the $O _ p(n^{-1/10})$ relative rate of least-squares cross-validation (Tsybakov (2009, Proposition 1.9), Hall and Marron (1987); cf. Härdle, Hall, and Marron (1988, Theorem 1)), while Einmahl and Mason (2005, Theorem 1) and Einmahl and Mason (2005, Corollary 1) transfer consistency, and the mean-value expansion of `Definition (17.9 sample reference bandwidth rules)` (with the relative rate $O _ p(n^{-5/14})$ in place of $O _ p(n^{-1/2}){}$) transfers asymptotic normality, from $h _ 0$ to $\widehat{h} _ {\mathrm{SJ}}$.

**Note.** The book gives the two bandwidth equations, eliminates sample size, then solves (17.20) numerically. The final two displays specialize the procedure to a Gaussian kernel. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 468-501; manuscript p. 348.

**Note (references).** (1) Einmahl, U. and Mason, D.M. (2005). "Uniform in bandwidth consistency of kernel-type function estimators." The Annals of Statistics, 33(3), 1380-1403. · [DOI 10.1214/009053605000000129](https://doi.org/10.1214/009053605000000129) (2) Hall, Peter, Simon J. Sheather, M. C. Jones, and J. S. Marron (1991): “On optimal data-based bandwidth selection in kernel density estimation,” *Biometrika*, 78, 263-269. · [DOI 10.1093/biomet/78.2.263](https://doi.org/10.1093/biomet/78.2.263) (3) Härdle, W., P. Hall and J. S. Marron (1988), "How far are automatically chosen regression smoothing parameters from their optimum?" Journal of the American Statistical Association, 83(401), 86-95. · [DOI 10.1080/01621459.1988.10478568](https://doi.org/10.1080/01621459.1988.10478568) (4) Sheather, Simon J. and M. C. Jones (1991): “A reliable data-based bandwidth selection method for kernel density estimation,” *Journal of the Royal Statistical Society*, *Series B*, 53, 683-690. · [DOI 10.1111/j.2517-6161.1991.tb01857.x](https://doi.org/10.1111/j.2517-6161.1991.tb01857.x) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
