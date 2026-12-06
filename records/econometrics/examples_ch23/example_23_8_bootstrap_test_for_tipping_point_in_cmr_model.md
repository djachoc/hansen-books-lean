[Econometrics: records](../README.md) / [`examples_ch23`](README.md)

### Example (23.8 bootstrap test for tipping point in CMR model)

**Depends on:** Example (23.7 Card-Mas-Rothstein tipping point threshold regression), Definition (23.8 sup-F test for nonlinear components), Procedure (23.8 multiplier bootstrap test for nonlinear components), Procedure (23.8 cluster multiplier bootstrap test for nonlinear components)

**Statement.**
As an example consider the threshold regression (23.9). The hypothesis of no tipping point corresponds to the joint hypothesis $\delta _ {0}=0$ and $\delta _ {1}=0$. Under this hypothesis the parameter $\gamma$ is not identified.

*[Figure 23.4: image not reproduced; see manuscript p. 785.]*
Figure 23.4: Test for Threshold Regression in CMR Model

To illustrate, Figure 23.4 plots the test statistic $\mathrm{F} _ {n}(\gamma)$ as a function of $\gamma$. You can see that the function is erratic, similar to the concentrated criterion $S _ {n}^{\ast}(\gamma)$. This is sensible, because $\mathrm{F} _ {n}(\gamma)$ is an affine function of the inverse of $S _ {n}^{\ast}(\gamma)$. The statistic is maximized at $\widehat{\gamma}$ because of this duality. The maximum value is $\mathrm{F}=\mathrm{F} _ {n}(\widehat{\gamma})$. In this application we find $\mathrm{F}=62.4$. This is extremely high by conventional standards.

To illustrate we apply this test to the threshold regression (23.9) estimated with the Card-Mas-Rothstein (2008) data. We use $B=10,000$ bootstrap replications. Applying the first algorithm (suitable for independent observations) the bootstrap p-value is 0\%. The 99\% critical value is 16.7, so the observed value of $\mathrm{F}=62.4$ far exceeds this threshold. Applying the second algorithm (suitable under cluster dependence) the bootstrap p-value is 3.1\%. The 95\% critical value is 56.6 and the 99\% is 75.3. Thus the observed value of $\mathrm{F}=62.4$ is "significant" at the 5\% but not the 1\% level. For a sample of size $n=35,656$ this is surprisingly mild significance. These critical values are indicated on Figure 23.4 by the dashed lines. The F statistic process breaks the 90\% and 95\% critical values but not the 99\%. Thus despite the visually strong evidence of a tipping effect from the previous section the statistical evidence of this effect is strong but not overwhelming.

**Referenced equations:**

$$
    \begin{aligned}
    \Delta W _ {c i t} & =\delta _ {0} \mathbb{1}\left\lbrace M _ {c i t-1} \geq \gamma\right\rbrace+\delta _ {1}\left(M _ {c i t-1}-\gamma\right) \mathbb{1}\left\lbrace M _ {c i t-1} \geq \gamma\right\rbrace \cr
    & +\beta _ {1} M _ {c i t-1}+\beta _ {2} M _ {c i t-1}^{2}+\theta^{\prime} X _ {c i t-1}+\alpha+u _ {c}+e _ {c i t} \qquad (23.9)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Writing $\mathrm{F} _ {n}(\gamma) = n\widetilde{S} _ {n}\cdot (S _ {n}^{\ast}(\gamma))^{-1} - n$ confirms the text's statement that $\mathrm{F} _ {n}(\gamma)$ is a strictly increasing affine function of $(S _ {n}^{\ast}(\gamma))^{-1}$ (with positive slope $n\widetilde{S} _ {n} \gt 0$ and intercept $-n$), so $\mathop{\mathrm{argmax}}\nolimits _ {\gamma \in \Gamma}\mathrm{F} _ {n}(\gamma) = \mathop{\mathrm{argmin}}\nolimits _ {\gamma \in \Gamma}S _ {n}^{\ast}(\gamma)$. Quantitatively, the dramatic jump in the $99{\char"25}$ critical value from ${16.7}$ under the i.i.d. multiplier bootstrap (already exceeding $\chi _ {2, 0.99}^{2} \approx 9.21$ due to maximization over $\gamma \in \Gamma$) to ${75.3}$ under the MSA-cluster multiplier bootstrap occurs because $\mathrm{F} _ {n}(\gamma) = n(\widetilde{S} _ {n} - S _ {n}^{\ast}(\gamma))/S _ {n}^{\ast}(\gamma)$ is an *unstudentized* homoskedastic $F$-statistic rather than a cluster-robust Wald statistic: under intra-MSA error correlation across an average of $\bar{n} _ {c} = 35656/104 \approx 342.8$ tracts per MSA, each $\text{fixed-}\gamma$ statistic $\mathrm{F} _ {n}(\gamma)$ converges under $ℍ _ {0}$ to $\lambda _ {1}(\gamma)Z _ {1}^{2} + \lambda _ {2}(\gamma)Z _ {2}^{2}$ ($Z _ {1}, Z _ {2} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1){}$), where $\lambda _ {j}(\gamma)$ are the eigenvalues of $\sigma^{-2}𝑲(\gamma, \gamma)^{-1}\Omega _ {\text{cl}}(\gamma, \gamma)$ inflated by the cluster design effect, and `Procedure (23.8 cluster multiplier bootstrap test for nonlinear components)` consistently replicates this non-pivotal supremum law as $N \to \infty$.

**Note.** Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 409-409, 433-436, 463-463; manuscript p. 784-786.

**Note (references).** (1) Card, David, Alexandre Mas and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177) (2) Card, David, Alexandre Mas, and Jesse Rothstein (2008): “Tipping and the dynamics of segregation,” *Quarterly Journal of Economics*, 123, 177-218. · [DOI 10.1162/qjec.2008.123.1.177](https://doi.org/10.1162/qjec.2008.123.1.177)
