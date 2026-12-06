[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.21 VECM rank likelihood ratio trace statistic)

**Depends on:** Definition 16.5

**Statement.**
Take the model

$$
    \Delta Y _ {t}=\Pi Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.24)
$$

The Granger Representation Theorem shows that $Y _ {t}$ is cointegrated with $r$ cointegrating vectors if and only if the rank of $\Pi$ equals $r$. Thus testing for cointegration is equal to testing hypotheses on the rank of $\Pi$. Write the hypothesis that there are $r$ cointegrating vectors as $ℍ(r): \mathop{\mathrm{rank}}\nolimits(\Pi)=r$.

Cointegration is a restriction on the unrestricted model $ℍ(m)$. A test for $r$ cointegrating vectors against an unrestricted alternative is a test of $ℍ(r)$ against $ℍ(m)$. The likelihood ratio statistic for $ℍ(r)$ against $ℍ(m)$ is

$$
    \mathop{\mathrm{LR}}\nolimits(r)=2\left(\ell _ {n}(m)-\ell _ {n}(r)\right)=-n \sum _ {j=1}^{m} \log \left(1-\widehat{\lambda} _ {j}\right)+n \sum _ {j=1}^{r} \log \left(1-\widehat{\lambda} _ {j}\right)=-n \sum _ {j=r+1}^{m} \log \left(1-\widehat{\lambda} _ {j}\right)
$$

where $\widehat{\lambda} _ {j}$ are the eigenvalues from the estimation problem (16.21). The test accepts $ℍ(r)$ for small values of $\mathop{\mathrm{LR}}\nolimits(r)$; the test rejects $ℍ(r)$ for large values of $\mathop{\mathrm{LR}}\nolimits(r)$.

**Referenced equations:**

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.23)
$$

**Note (printed slip).** The sentence after the $\mathop{\mathrm{LR}}\nolimits(r)$ display states that $\widehat{\lambda} _ j$ are the eigenvalues 'from the estimation problem (16.21)'; equation (16.21) is the single-equation cointegrating regression, so read 'from the estimation problem in Theorem 16.21 (for the VECM (16.23))'.

**Note (addendum).** Mathematical completion: Two precision points are crucial for Lean-4 formalization of `Definition (16.21 VECM rank likelihood ratio trace statistic)`: (1) *Equivalence of cointegration and* $\mathop{\mathrm{rank}}\nolimits(\Pi) = r$ *requires the non-*$I(2)$ *side condition*: By `Theorem 16.17` and `Theorem 16.18`, $Y _ {t}$ is $I(1)$ and cointegrated with rank $r \in \lbrace1, \dots, m - 1\rbrace$ if and only if $\mathop{\mathrm{rank}}\nolimits(\Pi) = r$ ($\Pi = \alpha\beta^{\prime}$) *together with* the stability condition on $\det 𝑨(z)$ away from $z = 1$ and the full-rank $\text{non-}I(2)$ condition $\det\bigl(\alpha _ {\perp}^{\prime}(𝑰 _ {m} - \sum _ {j=1}^{p-1}\Gamma _ {j})\beta _ {\perp}\bigr) \ne 0$ (at $r = 0$, $\Pi = 0$ with invertible $𝑰 _ {m} - \sum _ {j=1}^{p-1}\Gamma _ {j}z^{j}$; at $r = m$, $\det(\Pi) \ne 0$ makes $Y _ {t}$ stationary $I(0){}$). Notice the hypotheses are nested $ℍ(0) \subset ℍ(1) \subset \dots \subset ℍ(m)$ because $\lbrace\Pi \in ℝ^{m \times m} : \mathop{\mathrm{rank}}\nolimits(\Pi) \le r\rbrace$ is nested! (2) *Trace vs maximum-eigenvalue LR statistics*: Because $0 \le \widehat{\lambda} _ {m} \le \dots \le \widehat{\lambda} _ {1} \lt 1$ w.p.a. 1, $-\log(1 - \widehat{\lambda} _ {j}) \ge 0$ ensures $\mathop{\mathrm{LR}}\nolimits(r) \ge 0$ and $\mathop{\mathrm{LR}}\nolimits(0) \ge \mathop{\mathrm{LR}}\nolimits(1) \ge \dots \ge \mathop{\mathrm{LR}}\nolimits(m - 1) \ge \mathop{\mathrm{LR}}\nolimits(m) = 0$. Alongside the trace statistic $\mathop{\mathrm{LR}}\nolimits(r) = 2(\ell _ {n}(m) - \ell _ {n}(r))$ testing $ℍ(r)$ against $ℍ(m)$, Johansen (1988, 1991) also defines the *maximum-eigenvalue* likelihood ratio statistic $\mathop{\mathrm{LR}}\nolimits _ {\max}(r) := 2(\ell _ {n}(r + 1) - \ell _ {n}(r)) = -n\log(1 - \widehat{\lambda} _ {r+1})$ testing $ℍ(r)$ against $ℍ(r + 1)$ (Lütkepohl (2005, Section 8.2.1)), whose null limit is the *largest eigenvalue* (rather than the trace) of the matrix in `Theorem 16.22`. Because $ℍ(r)$ places $\Pi$ on a lower-dimensional determinantal variety where $m - r$ unit roots appear on the boundary of stationarity, Wilks's $\chi _ {(m-r)^{2}}^{2}$ theorem fails and `Theorem 16.22` governs the limit.

**Note.** Defines the unrestricted $\mathop{\mathrm{VECM}}\nolimits(p)$ (16.24) with $\Pi = \alpha\beta'$, the cointegration rank hypothesis $ℍ(r): \mathop{\mathrm{rank}}\nolimits(\Pi) = r$, and Johansen's likelihood ratio trace statistic $\mathop{\mathrm{LR}}\nolimits(r) = -n\sum _ {j=r+1}^m \log(1 - \widehat{\lambda} _ j)$ testing $ℍ(r)$ against $ℍ(m)$ using the canonical eigenvalues $\widehat{\lambda} _ j$ of Theorem 16.21. Section 16.21 Testing for Cointegration in a VECM. Source passage: Ch_16/Ch_16.md, lines 1239-1253; manuscript p. 588.

**Note (references).** (1) Johansen, Soren (1988): “Statistical analysis of cointegrating vectors,” *Journal of Economic Dynamics and Control*, 12, 231-254. · [DOI 10.1016/0165-1889(88)90041-3](https://doi.org/10.1016/0165-1889%2888%2990041-3) (2) Johansen, Soren (1991): “Estimation and hypothesis testing of cointegration vectors in the presence of linear trend,” *Econometrica*, 59, 1551-1580. · [DOI 10.2307/2938278](https://doi.org/10.2307/2938278) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
