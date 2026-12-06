[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.2 FRED-QD and FRED-MD macroeconomic series)

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
Many economic time series are macroeconomic variables. An excellent resource for U.S. macroeconomic data are the FRED-MD and FRED-QD databases which contain a wide set of monthly and quarterly variables, assembled and maintained by the St. Louis Federal Reserve Bank. See McCracken and Ng (2016, 2021). The datasets FRED-MD and FRED-QD for 1959-2017 are posted on the textbook website. FRED-MD has 129 variables over 708 months. FRED-QD has 248 variables over 236 quarters.

When working with time series data one of the first tasks is to plot the series against time. In Figures 14.1-14.2 we plot eight example time series from FRED-QD and FRED-MD. As is conventional, the x-axis displays calendar dates (in this case years) and the y-axis displays the level of the series. The series plotted are: (1a) Real U.S. GDP (*gdpc1*); (1b) U.S.-Canada exchange rate (*excausx*); (1c) Interest rate on U.S. 10-year Treasury bond (*gs10*); (1d) Real crude oil price (*oilpricex*); (2a) U.S. unemployment rate (*unrate*); (2b) U.S. real non-durables consumption growth rate (growth rate of *pcndx*); (2c) U.S. CPI inflation rate (growth rate of *cpiaucsl*); (2d) S\&P 500 return (growth rate of *sp500*). (1a) and (2b) are quarterly series, the rest are monthly.

*[Figure 14.1: image not reproduced; see manuscript p. 445.]*
Figure 14.1: GDP, Exchange Rate, Interest Rate, Oil Price

Many of the plots are smooth, meaning that the neighboring values (in calendar time) are similar to one another and hence are serially correlated. Some of the plots are non-smooth, meaning that the neighboring values are less similar and hence less correlated. At least one plot (real GDP) displays an upward trend.

*[Figure 14.2: image not reproduced; see manuscript p. 446.]*
Figure 14.2: Unemployment Rate, Consumption Growth Rate, Inflation Rate, and S\&P 500 Return

**Note.** Section 14.2 Examples. Source passage: Ch_14/Ch_14.md, lines 17-27; manuscript p. 444-446.

**Note (references).** (1) McCracken, Michael W. and Serena Ng (2016): “FRED-MD: A Monthly Database for Macroeconomic Research,” *Journal of Business & Economic Statistics*, 34, 574-589. · [DOI 10.1080/07350015.2015.1086655](https://doi.org/10.1080/07350015.2015.1086655) (2) McCracken, Michael W. and Serena Ng (2021): “FRED-QD: A quarterly database for macroeconomic research,” *Federal Reserve Bank of St. Louis Review*, 1-44. · [DOI 10.20955/r.103.1-44](https://doi.org/10.20955/r.103.1-44)
