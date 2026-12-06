[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.6 Koppelman transportation nested logit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.6 nested logit model), Theorem 26.2, Definition (26.6 nested logit MLE)

**Statement.**
To illustrate, we estimate a nested logit model of transportation choice using the `Koppelman` dataset. To facilitate comparisons we estimate the same specification as for conditional logit. The difference is that we use the GEV distribution (26.13) with the groupings \{car, air\} and \{train, bus\}. This adds two dissimilarity parameters. The results are reported in the second column of Table 26.1.

The dissimilarity parameter estimate for \{car, air\} is 0.24 which is small. It implies a correlation of 0.94 between the car and air utility shocks. This suggests that the conditional logit model - which assumes the utility errors are independent - is misspecified. The dissimilarity parameter estimate for \{train, bus\} is on the boundary ${ }^{8}$ 1.00 so has no standard error.

**Referenced equations:**

$$
    F\left(\varepsilon _ {11}, \ldots, \varepsilon _ {J K _ {J}}\right)=\exp \left(-\sum _ {j=1}^{J}\left[\sum _ {k=1}^{K _ {j}} \exp \left(-\frac{\varepsilon _ {j k}}{\tau _ {j}}\right)\right]^{\tau _ {j}}\right) . \qquad (26.13)
$$

**Note (addendum).** Mathematical completion: By `Definition (26.3 dissimilarity parameter)`, $\widehat{\tau} _ {\mathtt{Car},\mathtt{Air}} = 0.24$ implies within-nest error correlation $1 - 0.24^{2} = 0.9424 \approx 0.94$, and explains why the structural slope estimates in Table 26.1 (`Cost` $-0.011$, `Intime` $-0.005$) are smaller in magnitude than conditional logit (`Cost` $-0.022$, `Intime` $-0.015$): within the $\lbrace\mathtt{car}, \mathtt{air}\rbrace$ nest, `Theorem 26.2` divides utilities by $\widehat{\tau} _ {\mathtt{Car},\mathtt{Air}} = 0.24$, yielding effective within-nest slopes $-0.011/0.24 \approx -0.046$ and $-0.005/0.24 \approx -0.021$. Comparing log-likelihoods against conditional logit ($\tau _ {1} = \tau _ {2} = 1$) gives $L R = 2(-2044.4 - (-2100.6)) = 112.4$; because $H _ {0} : (\tau _ {1}, \tau _ {2}) = (1, 1)$ lies on a two-dimensional upper boundary of $(0, 1]^{2}$, the asymptotic null distribution of $L R$ is a $\bar{\chi}^{2}$ mixture of $\chi _ {0}^{2}, \chi _ {1}^{2}, \chi _ {2}^{2}$ (Self and Liang (1987, Case 7)), which $L R = 112.4$ overwhelmingly rejects.

**Note.** Reports estimates in the second column of Table 26.1. Footnote 8 explains that the unconstrained maximizer for the {train, bus} dissimilarity parameter exceeds 1, outside the parameter space, so estimation constrains tau = 1. Section 26.6 Nested Logit. Source passage: Ch_26/Ch_26.md, lines 319-321; manuscript p. 839-840.

**Note (references).** (1) Self, Steven G. and Kung-Yee Liang (1987): “Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions,” *Journal of the American Statistical Association*, 82, 605-610. · [DOI 10.1080/01621459.1987.10478472](https://doi.org/10.1080/01621459.1987.10478472)
