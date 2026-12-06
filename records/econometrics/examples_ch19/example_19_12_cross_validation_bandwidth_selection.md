[Econometrics: records](../README.md) / [`examples_ch19`](README.md)

### Example (19.12 cross-validation bandwidth selection)

**Depends on:** Example (19.9 rule-of-thumb bandwidth calculation), Definition (19.12 cross-validation bandwidth)

**Statement.**
To illustrate, Figure 19.4(a) displays the cross-validation criteria $\mathrm{CV}(h)$ for the Nadaraya-Watson and Local Linear estimators using the data from Figure 19.1, both using the Gaussian kernel. The CV functions are computed on a grid on $\left[h _ {\text {rot }} / 3,3 h _ {\text{rot }}\right]$ with 200 gridpoints. The CV-minimizing bandwidths are $h _ {\mathrm{nw}}=0.830$ for the Nadaraya-Watson estimator and $h _ {\mathrm{LL}}=0.764$ for the local linear estimator. These are somewhat higher than the rule of thumb $h _ {\text{rot }}=0.551$ value calculated earlier. Figure 19.4(a) shows the minimizing bandwidths by the arrows.

The CV criterion can also be used to select between different nonparametric estimators. The CV-selected estimator is the one with the lowest minimized CV criterion. For example, in Figure 19.4(a), you can see that the LL estimator has a minimized CV criterion of 0.0699 which is lower than the minimum 0.0703 obtained by the NW estimator. Since the LL estimator achieves a lower value of the CV criterion, LL is the CV-selected estimator. The difference, however, is small, indicating that the two estimators achieve similar IMSE.

*[Figure 19.4: image not reproduced; see manuscript p. 687.]*
Figure 19.4: Bandwidth Selection

Figure 19.4(b) displays the local linear estimates $\widehat{m}(x)$ using the ROT and CV bandwidths along with the true conditional mean $m(x)$. The estimators track the true function quite well, and the difference between the bandwidths is relatively minor in this application.

**Note (addendum).** Mathematical completion: Selecting between competing nonparametric estimators (such as local linear vs Nadaraya–Watson, or competing kernels) by comparing their minimized cross-validation criteria $\mathrm{CV} _ {\mathrm{LL}}(h _ {\mathrm{LL}}) = 0.0699$ and $\mathrm{CV} _ {\mathrm{nw}}(h _ {\mathrm{nw}}) = 0.0703$ is mathematically justified by `Theorem 19.7`: because the irreducible error-variance offset $\bar{\sigma}^{2} = 𝔼[e^{2}w(X)]$ in $𝔼[\mathrm{CV}(h)] = \bar{\sigma}^{2} + \mathop{\mathrm{IMSE}}\nolimits _ {n-1}(h)$ depends *only* on the data-generating process and weight function $w(X)$—and not on the estimator class or bandwidth—it cancels identically in differences $𝔼[\mathrm{CV} _ {\mathrm{LL}}(h _ {1})] - 𝔼[\mathrm{CV} _ {\mathrm{nw}}(h _ {2})] = \mathop{\mathrm{IMSE}}\nolimits _ {n-1,\mathrm{LL}}(h _ {1}) - \mathop{\mathrm{IMSE}}\nolimits _ {n-1,\mathrm{nw}}(h _ {2})$. Moreover, comparing against the pilot residual variance $\widehat{\sigma}^{2} = 0.0687$ from `Example (19.9 rule-of-thumb bandwidth calculation)` shows why the raw difference ${0.0703} - 0.0699 = 0.0004$ looks small only because both criteria are dominated by $\bar{\sigma}^{2} \approx 0.0687$: subtracting $\widehat{\sigma}^{2}$ indicates an estimated $\mathop{\mathrm{IMSE}}\nolimits$ of roughly ${0.0012}$ for LL versus ${0.0016}$ for NW.

**Note.** Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 535-542; manuscript p. 686-687.
