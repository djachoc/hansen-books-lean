[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.12 Card college proximity 2SLS estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.12 two-stage least squares estimator)

**Statement.**
Returning to Card's college proximity example suppose that we treat experience as exogeneous but that instead of using the single instrument college (grew up near a 4-year college) we use the two instruments (public, private) (grew up near a public/private 4-year college, respectively). In this case we have one endogenous variable (education) and two instruments (public, private). The estimated reduced form equation for education is presented in the sixth column of Table 12.2. In this specification the coefficient on public - growing up near a public 4-year college - is somewhat larger than that found for the variable college in the previous specification (column 2). Furthermore, the coefficient on private - growing up near a private 4-year college - is much smaller. This indicates that the key impact of proximity on education is via public colleges rather than private colleges.

The 2SLS estimates obtained using these two instruments are presented in the fourth column of Table 12.1. The coefficient on education increases to 0.161, indicating a 16\% return to a year of education. This is roughly twice as large as the estimate obtained by least squares in the first column.

Additionally, if we follow Card and treat experience as endogenous and use age as an instrument we now have three endogenous variables (education, experience, experience ${ }^{2}$ /100) and four instruments (public, private, age, age ${ }^{2}$ ). We present the 2SLS estimates using this specification in the fifth column of Table 12.1. The estimate of the return to education remains 16\% and the return to experience flattens.

You might wonder if we could use all three instruments - college, public, and private. The answer is no. This is because $\mathit{college}=\mathit{public}+\mathit{private}$ so the three variables are colinear. Since the instruments are linearly related the three together would violate the full-rank condition (12.6).

The 2SLS estimator may be calculated in Stata using the `ivregress 2sls` command.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[Z Z^{\prime}\right] & \gt0  \qquad (12.6)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Two exact algebraic facts illuminate 2SLS(a) in `Table 12.1`: (1) *Collinearity of* $(\mathit{college}, \mathit{public}, \mathit{private})$: In `Card1995`, `nearc4a` (`public`) and `nearc4b` (`private`) partition `nearc4` (`college`) into mutually exclusive indicators ($\mathit{college} _ {i} = \mathit{public} _ {i} + \mathit{private} _ {i}$ for all $i$), so $c^{\prime}Z _ {i} = 0$ identically for $c = (0 _ {k _ {1}}^{\prime}, 1, -1, -1)^{\prime} \neq 0$, giving $c^{\prime}𝔼[ZZ^{\prime}]c = 0$ and violating (12.6). (2) *Linear-combination representation of overidentified 2SLS*: For a single endogenous regressor ($k _ {2} = 1$) after partialling out $Z _ {1}$ via $\widetilde{𝒁} _ {2} = 𝑴 _ {1}𝒁 _ {2} = [\widetilde{𝒛} _ {\mathit{pub}}, \widetilde{𝒛} _ {\mathit{priv}}]$, the 2SLS slope (12.32) equals an affine combination of the two single-instrument IV slopes $\widehat{\beta} _ {\mathrm{iv},\mathit{pub}} = (\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {1})/(\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {2}) \approx 0.16$ and $\widehat{\beta} _ {\mathrm{iv},\mathit{priv}} = (\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {1})/(\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {2}) \approx 0.27$ (`Example (12.31 Card public versus private single-instrument IV comparison)`), namely $\widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = \frac{\widehat{\gamma} _ {\mathit{pub}}(\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {1}) + \widehat{\gamma} _ {\mathit{priv}}(\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {1})}{\widehat{\gamma} _ {\mathit{pub}}(\widetilde{𝒛} _ {\mathit{pub}}^{\prime}𝒀 _ {2}) + \widehat{\gamma} _ {\mathit{priv}}(\widetilde{𝒛} _ {\mathit{priv}}^{\prime}𝒀 _ {2})} = w _ {\mathit{pub}}\widehat{\beta} _ {\mathrm{iv},\mathit{pub}} + w _ {\mathit{priv}}\widehat{\beta} _ {\mathrm{iv},\mathit{priv}}$ with $w _ {\mathit{pub}} + w _ {\mathit{priv}} = 1$. Because `public` has a much stronger first stage ($\widehat{\gamma} _ {\mathit{pub}} = 0.430$, $t = 5.0$) than `private` ($\widehat{\gamma} _ {\mathit{priv}} = 0.123$, $t = 1.2$ in `Table 12.2` Column 6), $w _ {\mathit{pub}}$ is close to ${1}$, placing $\widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = 0.161$ right next to $\widehat{\beta} _ {\mathrm{iv},\mathit{pub}} = 0.16$.

**Note.** Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 773-781; manuscript p. 347.
