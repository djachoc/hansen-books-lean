[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.8 within transformation in investment panel)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Definition (17.8 within transformation and demeaning operators)

**Statement.**
We illustrate demeaning in Table 17.1. In the fourth and seventh columns we display the firm-specific means $\bar{I} _ {i}$ and $\bar{Q} _ {i}$ and in the fifth and eighth columns the demeaned values $\dot{I} _ {i t}$ and $\dot{Q} _ {i t}$.

The within transformation can greatly reduce the variance of the regressors. This can be seen in Table 17.1 where you can see that the variation between the elements of the transformed variables $\dot{I} _ {i t}$ and $\dot{Q} _ {i t}$ is less than that of the untransformed variables, as much of the variation is captured by the firm-specific means.

**Note (addendum).** Mathematical completion: For any panel variable $W _ {i t}$ with overall mean $\bar{W} = n^{-1}\sum _ {i=1}^{N}\sum _ {t \in S _ {i}} W _ {it}$, orthogonality $\sum _ {t \in S _ {i}}\dot{W} _ {it}(\bar{W} _ {i} - \bar{W}) = (\bar{W} _ {i} - \bar{W})\sum _ {t \in S _ {i}}\dot{W} _ {it} = 0$ yields the exact ANOVA sum-of-squares decomposition $\sum _ {i=1}^{N}\sum _ {t \in S _ {i}}(W _ {it} - \bar{W})^{2} = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\dot{W} _ {it}^{2} + \sum _ {i=1}^{N} T _ {i}(\bar{W} _ {i} - \bar{W})^{2}$. On the ${13}$ observations in Table 17.1, $\sum _ {i,t}(Q _ {it} - \bar{Q})^{2} \approx 1564.10$ decomposes into between-firm variation $\sum _ {i} T _ {i}(\bar{Q} _ {i} - \bar{Q})^{2} \approx 1353.30$ ($86.5{\char"25}$) and within-firm variation $\sum _ {i,t}\dot{Q} _ {it}^{2} \approx 210.80$ ($13.5{\char"25}$), quantifying how within-demeaning discards $86.5{\char"25}$ of $Q$'s raw sample variation across these two firms.

**Note.** Section 17.8 Within Transformation. Source passage: Ch_17/Ch_17.md, lines 421-421, 463-463; manuscript p. 610-611.
