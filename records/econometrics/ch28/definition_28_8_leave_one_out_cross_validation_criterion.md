[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.8 leave-one-out cross-validation criterion)

**Depends on:** none

**Statement.**
In Section 3.20 we defined the leave-one-out estimator as that obtained by applying an estimation formula to the sample omitting the $i^{t h}$ observation. This is identical to the hold-out problem as described previously, where the estimation sample is $N=n-1$ and the evaluation sample is $P=1$. The estimator obtained omitting observation $i$ is written as $\widehat{\beta} _ {(-i)}$. The prediction error is $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}$.

The out-of-sample mean squared error "estimate" is $\widetilde{e} _ {i}^{2}$. This is repeated $n$ times, once for each observation $i$, and the MSFE estimate is the average of the $n$ squared prediction errors

$$
    \mathrm{CV}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} .
$$

The estimator CV is called the **cross-validation** (CV) criterion. It is a natural generalization of the hold-out criterion and eliminates the two disadvantages described in the previous section. First, the CV criterion is an unbiased estimator of $\mathop{\mathrm{MSFE}}\nolimits _ {n-1}$, which is essentially the same as $\mathop{\mathrm{MSFE}}\nolimits _ {n}$. Thus CV is essentially unbiased for model selection. Second, the CV criterion does not depend on a random sorting of the observations. As there is no random component the criterion takes the same value in any implementation.

**Note (addendum).** Mathematical completion: Under i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ ($n \ge 2$) and any permutation-symmetric measurable estimator $\widehat{\beta} _ {n-1}$ for which $\widehat{\beta} _ {(-i)}$ exists a.s. and $\mathrm{MSFE} _ {n-1} := 𝔼[(Y _ {n} - X _ {n}^{\prime}\widehat{\beta} _ {(-n)})^{2}] \lt \infty$, exchangeability gives $(Y _ {i}, X _ {i}, \widehat{\beta} _ {(-i)}) \stackrel{d}{=} (Y _ {n}, X _ {n}, \widehat{\beta} _ {(-n)})$ with $(Y _ {i}, X _ {i}) \perp \widehat{\beta} _ {(-i)}$ for each $i = 1, \dots, n$, so linearity of expectation yields exact unbiasedness $𝔼[\mathrm{CV}] = n^{-1}\sum _ {i=1}^{n}𝔼[\widetilde{e} _ {i}^{2}] = \mathrm{MSFE} _ {n-1}$ without homoskedasticity or parametric correct specification (Stone (1974); Allen (1974)).

**Note.** Defines the leave-one-out prediction error $\widetilde{e} _ i=Y _ i-X _ i'\widehat{\beta} _ {(-i)}$ and the sample-averaged cross-validation criterion $\mathrm{CV}=n^{-1}\sum _ {i=1}^n\widetilde{e} _ i^2$ (differing by the factor $n^{-1}$ from the unscaled sum in (28.5)). Section 28.8 Cross-Validation Criterion. Source passage: Ch_28/Ch_28.md, lines 374-382; manuscript p. 878-879.

**Note (references).** (1) Allen, David M. (1974): “The relationship between variable selection and data augmentation and a method for prediction,” *Technometrics*, 16, 125-127. · [DOI 10.1080/00401706.1974.10489157](https://doi.org/10.1080/00401706.1974.10489157) (2) Stone, M. (1974): “Cross-validatory choice and assessment of statistical predictions,” *Journal of the Royal Statistical Society, Series B*, 36, 111-133. · [DOI 10.1111/j.2517-6161.1974.tb00994.x](https://doi.org/10.1111/j.2517-6161.1974.tb00994.x)
