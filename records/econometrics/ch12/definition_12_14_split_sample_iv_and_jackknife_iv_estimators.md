[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.14 split-sample IV and jackknife IV estimators)

**Depends on:** Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator)

**Statement.**
A possible solution to this problem is to replace $\widehat{W}$ with a predicted value which is uncorrelated with the error $e$. One method is the **split-sample IV (SSIV)** estimator of Angrist and Krueger (1995). Divide the sample randomly into two independent halves $A$ and $B$. Use $A$ to estimate the reduced form and $B$ to estimate the structural coefficient. Specifically, use sample $A$ to construct $\widehat{\Gamma} _ {A}=\left(𝒁 _ {A}^{\prime} 𝒁 _ {A}\right)^{-1}\left(𝒁 _ {A}^{\prime} 𝑿 _ {A}\right)$. Combine this with sample $B$ to create the predicted values $\widehat{𝑾} _ {B}=𝒁 _ {B} \widehat{\Gamma} _ {A}$. The SSIV estimator is $\widehat{\beta} _ {\text {ssiv }}=$ $\left(\widehat{𝑾} _ {B}^{\prime} 𝑿 _ {B}\right)^{-1}\left(\widehat{𝑾} _ {B}^{\prime} 𝒀 _ {B}\right)$. This has lower bias than $\widehat{\beta} _ {2 \text { sls }}$.

A limitation of SSIV is that the results will be sensitive to the sample spliting. One split will produce one estimator; another split will produce a different estimator. Any specific split is arbitrary, so the estimator depends on the specific random sorting of the observations into the samples $A$ and $B$. A second limitation of SSIV is that it is unlikely to work well when the sample size $n$ is small.

A much better solution is obtained by a leave-one-out estimator for $\Gamma$. Specifically, let

$$
    \widehat{\Gamma} _ {(-i)}=\left(𝒁^{\prime} 𝒁-Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(𝒁^{\prime} 𝑿-Z _ {i} X _ {i}^{\prime}\right)
$$

be the least squares leave-one-out estimator of the reduced form matrix $\Gamma$, and let $\widehat{W} _ {i}=\widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i}$ be the reduced form predicted values. Using $\widehat{W} _ {i}=\widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i}$ as an instrument we obtain the estimator

$$
    \widehat{\beta} _ {\mathrm{jive1}}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right)=\left(\sum _ {i=1}^{n} \mkern0mu \widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i} Y _ {i}\right) .
$$

This was called the **jackknife instrumental variables (JIVE1)** estimator by Angrist, Imbens, and Krueger (1999). It first appeared in Phillips and Hale (1977).

Angrist, Imbens, and Krueger (1999) pointed out that a somewhat simpler adjustment also removes the correlation and bias. Define the estimator and predicted value

$$
    \begin{aligned}
    \widetilde{\Gamma} _ {(-i)} & =\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿-Z _ {i} X _ {i}^{\prime}\right) \cr
    \widetilde{W} _ {i} & =\widetilde{\Gamma} _ {(-i)}^{\prime} Z _ {i}
    \end{aligned}
$$

which only adjusts the $𝒁^{\prime} 𝑿$ component. Their **JIVE2** estimator is

$$
    \widehat{\beta} _ {\text {jive2 }}=\left(\sum _ {i=1}^{n} \widetilde{W} _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widetilde{W} _ {i} Y _ {i}\right)=\left(\sum _ {i=1}^{n} \mkern0mu \widetilde{\Gamma} _ {(-i)}^{\prime} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \widetilde{\Gamma} _ {(-i)}^{\prime} Z _ {i} Y _ {i}\right) .
$$

**Note (addendum).** Mathematical completion: Fast $O(n\ell k)$ computation and exact finite-sample domain conditions for JIVE1 and JIVE2 follow from the Sherman–Morrison leave-one-out formula (`Result (A.6 Sherman-Morrison formula)`, `Theorem 3.7`; Phillips and Hale (1977, Section 2); Angrist, Imbens, and Krueger (1999, Section 2)): assume $𝒁^{\prime}𝒁 \gt 0$ and define the instrument leverage $h _ {i} := Z _ {i}^{\prime}(𝒁^{\prime}𝒁)^{-1}Z _ {i} \in [0, 1]$ (`Theorem 3.6`). (1) *JIVE1 domain and fast formula*: By `Result (A.6 Sherman-Morrison formula)`, $𝒁^{\prime}𝒁 - Z _ {i}Z _ {i}^{\prime}$ is invertible if and only if $h _ {i} \lt 1$ for every $i = 1, \dots, n$ (which fails if any observation belongs to a singleton cell of a binary/categorical instrument!), in which case $\widehat{W} _ {i} = \widehat{\Gamma} _ {(-i)}^{\prime}Z _ {i} = \frac{\widehat{\Gamma}^{\prime}Z _ {i} - h _ {i}X _ {i}}{1 - h _ {i}}$ (using $(𝒁^{\prime}𝒁 - Z _ {i}Z _ {i}^{\prime})^{-1}Z _ {i} = (1 - h _ {i})^{-1}(𝒁^{\prime}𝒁)^{-1}Z _ {i}$), and existence of $\widehat{\beta} _ {\mathrm{jive1}}$ requires $\det(\sum _ {i=1}^{n}\widehat{W} _ {i}X _ {i}^{\prime}) \neq 0$. Under i.i.d. sampling with conditional mean independence $𝔼[e _ {i} \mid Z _ {i}] = 0$ $ℙ$-a.s., $\widehat{\Gamma} _ {(-i)}$ is measurable with respect to $\lbrace(X _ {j}, Z _ {j}) : j \neq i\rbrace \cup \lbrace Z _ {i}\rbrace$, so by `Theorem 2.1` $𝔼[\widehat{W} _ {i}e _ {i}] = 𝔼[\widehat{\Gamma} _ {(-i)}^{\prime}Z _ {i}𝔼[e _ {i} \mid Z _ {i}, \lbrace(X _ {j}, Z _ {j}) _ {j \neq i}\rbrace]] = 0$, completely eliminating the own-observation finite-sample covariance $𝔼[(\widehat{\Gamma}^{\prime}Z _ {i})e _ {i} \mid 𝒁] = h _ {i}𝔼[X _ {i}e _ {i} \mid Z _ {i}]$ that drives the $O(\ell/n)$ many-instrument bias $n^{-1}\sum _ {i=1}^{n}h _ {i}\Sigma _ {2e} = (\ell/n)\Sigma _ {2e}$ of 2SLS (`Theorem 12.19`)! (2) *JIVE2 domain and heteroskedastic many-instrument caveat*: $\widetilde{W} _ {i} = \widetilde{\Gamma} _ {(-i)}^{\prime}Z _ {i} = \widehat{\Gamma}^{\prime}Z _ {i} - h _ {i}X _ {i} = \sum _ {j \neq i}P _ {ij}X _ {j}$ (where $P _ {ij} := Z _ {i}^{\prime}(𝒁^{\prime}𝒁)^{-1}Z _ {j}$) is well-defined whenever $𝒁^{\prime}𝒁 \gt 0$ even if some $h _ {i} = 1$, and satisfies $𝔼[\widetilde{W} _ {i}e _ {i} \mid 𝒁] = \sum _ {j \neq i}P _ {ij}𝔼[X _ {j}e _ {i} \mid 𝒁] = 0$ under independent observations with $𝔼[e _ {i} \mid 𝒁] = 0$, making JIVE2 consistent even under heteroskedastic many-weak-instrument asymptotics where LIML can lose consistency (Chao, Swanson, Hausman, Newey, and Woutersen (2012, Theorem 2)), although in $\sum _ {i=1}^{n}\widetilde{W} _ {i}X _ {i}^{\prime} = 𝑿^{\prime}(𝑷 _ {𝒁} - 𝑫 _ {h})𝑿$ (with $𝑫 _ {h} := \mathop{\mathrm{diag}}\nolimits(h _ {1}, \dots, h _ {n}){}$) the denominator matrix is symmetric for JIVE2 ($𝑷 _ {𝒁} - 𝑫 _ {h}$) whereas JIVE1's matrix $(𝑰 _ {n} - 𝑫 _ {h})^{-1}(𝑷 _ {𝒁} - 𝑫 _ {h})$ is asymmetric unless leverages $h _ {i}$ are constant.

**Note.** Defines the Angrist-Krueger (1995) split-sample IV (SSIV) estimator and the Phillips-Hale (1977) / Angrist-Imbens-Krueger (1999) leave-one-out jackknife IV estimators JIVE1 and JIVE2 (whose fast leave-one-out computation uses Theorem 3.7). Section 12.14 Split-Sample IV and JIVE. Source passage: Ch_12/Ch_12.md, lines 929-960; manuscript p. 350-351.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1995): “Split sample instrumental variables estimates of the return to schooling,” *Journal of Business and Economic Statistics*, 13, 225-235. · [DOI 10.1080/07350015.1995.10524597](https://doi.org/10.1080/07350015.1995.10524597) (2) Angrist, Joshua D. and Alan B. Krueger (1995): “Split-sample instrumental variables estimates of the return to schooling,” *Journal of Business and Economic Statistics*, 13, 225-235. · [DOI 10.1080/07350015.1995.10524597](https://doi.org/10.1080/07350015.1995.10524597) (3) Angrist, Joshua D., Guido W. Imbens, and Alan B. Krueger (1999): “Jackknife instrumental variables estimation,” *Journal of Applied Econometrics*, 14, 57-67. · [DOI 10.1002/(sici)1099-1255(199901/02)14:1<57::aid-jae501>3.0.co;2-g](https://doi.org/10.1002/%28sici%291099-1255%28199901/02%2914:1%3C57::aid-jae501%3E3.0.co;2-g) (4) Chao, John C., Norman R. Swanson, Jerry A. Hausman, Whitney K. Newey, and Tiemen Woutersen (2012): “Asymptotic distribution of JIVE in a heteroskedastic IV regression with many instruments,” *Econometric Theory*, 28, 42-86. · [DOI 10.1017/s0266466611000120](https://doi.org/10.1017/s0266466611000120) (5) Phillips, G. D. A. and C. Hale (1977): “The bias of instrumental variable estimators of simultaneous equation systems,” *International Economic Review*, 18, 219-228. · [DOI 10.2307/2525779](https://doi.org/10.2307/2525779) (6) Phillips, Garry D. A. and C. Hale (1977): “The bias of instrumental variable estimators of simultaneous equation systems,” *International Economic Review*, 18, 219-228. · [DOI 10.2307/2525779](https://doi.org/10.2307/2525779)
