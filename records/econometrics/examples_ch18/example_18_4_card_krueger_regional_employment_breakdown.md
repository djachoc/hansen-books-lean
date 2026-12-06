[Econometrics: records](../README.md) / [`examples_ch18`](README.md)

### Example (18.4 Card-Krueger regional employment breakdown)

**Depends on:** Example (Section 18.2 Minimum Wage in New Jersey), Definition (18.4 heterogeneous treatment effect and homogeneous control restriction)

**Statement.**
The Card-Krueger data set only contains observations from two states but the authors did record additional variables including the region of the state. They divided New Jersey into three regions (North, Central, and South) and eastern Pennsylvania into two regions (1 for northeast Philadelphia suburbs and 2 for the remainder).

Table 18.2 displays the mean number of full-time equivalent employees by region, before and after the minimum wage increase. We observe that two of the three New Jersey regions had nearly identical increases in employment and all three changes are small. We can also observe that both of the Pennsylvania regions had employment decreases though with different magnitudes.

Table 18.2: Average Employment at Fast Food Restaurants
| &nbsp; | South NJ | Central NJ | North NJ | PA 1 | PA 2 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Before Increase | 16.6 | 22.0 | 22.0 | 24.8 | 22.2 |
| After Increase | 17.3 | 21.4 | 22.7 | 21.0 | 21.2 |
| Difference | 0.7 | -0.6 | 0.7 | -3.8 | -1.0 |

**Note (addendum).** Mathematical completion: In the balanced restaurant panel ($N _ {\mathrm{NJ}} = \sum _ {r=1}^{3} m _ {\mathrm{NJ},r} = 331$ and $N _ {\mathrm{PA}} = \sum _ {r=1}^{2} m _ {\mathrm{PA},r} = 79$), the state-level differences in Table 18.1 equal the restaurant-share weighted averages of the regional differences in Table 18.2, namely $\Delta\bar{Y} _ {\mathrm{NJ}} = \sum _ {r=1}^{3}(m _ {\mathrm{NJ},r}/331)\Delta\bar{Y} _ {\mathrm{NJ},r} = 0.47$ and $\Delta\bar{Y} _ {\mathrm{PA}} = \sum _ {r=1}^{2}(m _ {\mathrm{PA},r}/79)\Delta\bar{Y} _ {\mathrm{PA},r} = -2.28$ (for example, $36/79 \approx 0.456$ in PA 1 and $43/79 \approx 0.544$ in PA 2 give $-3.8(36/79) - 1.0(43/79) \approx -2.28$, whereas unweighted regional averages would equal $(0.7 - 0.6 + 0.7)/3 \approx 0.27$ and $(-3.8 - 1.0)/2 = -2.40$). Note also that if region-level economic shocks induce within-region correlation across restaurants, $G _ {\mathrm{reg}} = 5$ regions remains too small for $\text{large-}G$ cluster-robust asymptotics (Donald and Lang (2007); Hansen and Lee (2019, Assumption 1)).

**Note.** Section 18.4 Multiple Units. Source passage: Ch_18/Ch_18.md, lines 151-153, 163-168; manuscript p. 659.

**Note (references).** (1) Donald, Stephen G. and Kevin Lang (2007): “Inference with difference-in-differences and other panel data,” *The Review of Economics and Statistics*, 89, 221-233. · [DOI 10.1162/rest.89.2.221](https://doi.org/10.1162/rest.89.2.221) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
