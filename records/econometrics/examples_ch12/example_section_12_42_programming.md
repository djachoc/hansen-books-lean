[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (Section 12.42 Programming)

**Depends on:** Example (Section 12.6 College Proximity), Example (Section 12.40 Acemoglu Johnson and Robinson 2001), Example (Section 12.41 Angrist and Krueger 1991)

**Statement.**
We now present Stata code for some of the empirical work reported in this chapter.

**Stata do File for Card Example**

```stata
use Card1995.dta, clear
set more off
gen exp = age76 - ed76 - 6
gen exp2 = (exp^2)/100
* Drop observations with missing wage
drop if lwage76==.
* Table 12.1 regressions
reg lwage76 ed76 exp exp2 black reg76r smsa76r, r
ivregress 2sls lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4), r
ivregress 2sls lwage76 black reg76r smsa76r (ed76 exp exp2 = nearc4 age76 age2), r perfect
ivregress 2sls lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4a nearc4b), r
ivregress 2sls lwage76 black reg76r smsa76r (ed76 exp exp2 = nearc4a nearc4b age76 age2), r perfect
ivregress liml lwage76 exp exp2 black reg76r smsa76r (ed76=nearc4a nearc4b), r
* Table 12.2 regressions
reg lwage76 exp exp2 black reg76r smsa76r nearc4, r
reg ed76 exp exp2 black reg76r smsa76r nearc4, r
reg ed76 black reg76r smsa76r nearc4 age76 age2, r
reg exp black reg76r smsa76r nearc4 age76 age2, r
reg exp2 black reg76r smsa76r nearc4 age76 age2, r
reg ed76 exp exp2 black reg76r smsa76r nearc4a nearc4b, r
reg lwage76 ed76 exp exp2 smsa76r reg76r, r
reg lwage76 nearc4 exp exp2 smsa76r reg76r, r
reg ed76 nearc4 exp exp2 smsa76r reg76r, r
```

**Stata do File for Acemoglu-Johnson-Robinson Example**

```stata
use AJR2001.dta, clear
reg loggdp risk
reg risk logmort0
predict u, residual
ivregress 2sls loggdp (risk=logmort0)
reg loggdp risk u
```

**Stata do File for Angrist-Krueger Example**

```stata
use AK1991.dta, clear
ivregress 2sls logwage black smsa married i.yob i.region (edu = i.qob#i.yob)
ivregress 2sls logwage black smsa married i.yob i.region i.state (edu = i.qob#i.yob i.qob#i.state)
reg edu black smsa married i.yob i.region i.qob#i.yob
testparm i.qob#i.yob
reg edu black smsa married i.yob i.region i.state i.qob#i.yob i.qob#i.state
testparm i.qob#i.yob i.qob#i.state
reg edu black smsa married i.yob i.region i.qob
testparm i.qob
ivregress 2sls logwage black smsa married i.yob i.region (edu = i.qob)
```

**Note (addendum).** Mathematical completion: Two replication details in the Stata code blocks correspond directly to theoretical results in Chapter 12: (1) In the `Card1995` block, the option `perfect` on the two three-endogenous-variable commands `ivregress 2sls ... (ed76 exp exp2 = ...), r perfect` disables Stata's collinearity check between endogenous regressors and instruments, which would otherwise halt on the exact identity `exp = age76 - ed76 - 6` even though the reduced-form rank condition (12.22) holds (`Example (12.9 Card college proximity IV and reduced form estimates)`), while the final three `reg` lines drop `black` (replicating an auxiliary check without race). (2) In the `AJR2001` and `AK1991` blocks, `ivregress 2sls` and `reg` are invoked *without* `, r`, producing the homoskedastic standard errors and homoskedastic `testparm` first-stage $F$ statistics needed for direct comparison with Stock–Yogo `Table 12.4` (`Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)`).

**Note.** Provides complete Stata do-files replicating the chapter's regressions for Card (1995), Acemoglu, Johnson, and Robinson (2001), and Angrist and Krueger (1991). Section 12.42 Programming. Source passage: Ch_12/Ch_12.md, lines 3408-3462; manuscript p. 405-407.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369) (2) Angrist, Joshua D. and Alan B. Krueger (1991): “Does compulsory school attendance affect schooling and earnings?” *Quarterly Journal of Economics*, 106, 979-1014. · [DOI 10.2307/2937954](https://doi.org/10.2307/2937954) (3) Card, David (1995): “Using geographic variation in college proximity to estimate the return to schooling,” in L. N. Christofides, E. K. Grant, and R. Swidinsky (editors) *Aspects of Labor Market Behavior: Essays in Honour of John Vanderkamp*, University of Toronto Press. · [Working-paper DOI 10.3386/w4483](https://doi.org/10.3386/w4483)
