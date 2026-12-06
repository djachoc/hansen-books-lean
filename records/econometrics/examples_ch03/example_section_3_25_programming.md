[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (Section 3.25 Programming)

**Depends on:** Example (Section 3.7 Illustration), Example (3.21 influential wage observation), Definition (3.19 leverage value), Procedure (3.23 numerical least squares computation)

**Statement.**
Most packages allow both interactive programming (where you enter commands one-by-one) and batch programming (where you run a pre-written sequence of commands from a file). Interactive programming can be useful for exploratory analysis but eventually all work should be executed in batch mode. This is the best way to control and document your work.

Batch programs are text files where each line executes a single command. For Stata, this file needs to have the filename extension ".do", and for MATLAB ".m". For R there is no specific naming requirements, though it is typical to use the extension ".r". When writing batch files it is useful to include comments for documentation and readability. To execute a program file you type a command within the program.

Stata: `do chapter3` executes the file `chapter3.do`.

MATLAB: `run chapter3` executes the file `chapter3.m`.

R: ``source(`chapter3.r')`` executes the file `chapter3.r`.

There are similarities and differences between the commands used in these packages. For example:

1. Different symbols are used to create comments. `*` in Stata, `#` in R, and `%` in MATLAB.
2. MATLAB uses the symbol `;` to separate lines. Stata and R use a hard return.
3. Stata uses `ln()` to compute natural logarithms. R and MATLAB use `log()`.
4. The symbol `=` is used to define a variable. R prefers `<-`. Double equality `==` is used to test equality.

We now illustrate programming files for Stata, R, and MATLAB, which execute a portion of the empirical illustrations from Sections 3.7 and 3.21. For the R and MATLAB code we illustrate using explicit matrix operations. Alternatively, R and MATLAB have built-in functions which implement least squares regression without the need for explicit matrix operations. In R the standard function is `lm`. In MATLAB the standard function is `regress`. The advantage of using explicit matrix operations as shown below is that you know exactly what computations are done and it is easier to go "out of the box" to execute new procedures. The advantage of using built-in functions is that coding is simplified and you are much less likely to make a coding error.

**Stata do File**

```stata
*    Clear memory and load the data
clear
use cps09mar.dta
*    Generate transformations
gen wage = ln(earnings/(hours*week))
gen experience = age - education - 6
gen exp2 = (experience^2)/100
*    Create indicator for subsamples
gen mbf = (race == 2) & (marital <= 2) & (female == 1)
gen mbf12 = (mbf == 1) & (experience == 12)
gen sam = (race == 4) & (marital == 7) & (female == 0)
*    Regressions
reg wage education if mbf12 == 1
reg wage education experience exp2 if sam == 1
*    Leverage and influence
predict leverage, hat
predict e, residual
gen d=e*leverage/(1-leverage)
summarize d if sam ==1
```

**R Program File**

```r
#    Load the data and create subsamples
dat <- read.table("cps09mar.txt")
experience <- dat[,1]-dat[,4]-6
mbf <- (dat[,11]==2)&(dat[,12]<=2)&(dat[,2]==1)&(experience==12)
sam <- (dat[,11]==4)&(dat[,12]==7)&(dat[,2]==0)
dat1 <- dat[mbf,]
dat2 <- dat[sam,]
#    First regression
y <- as.matrix(log(dat1[,5]/(dat1[,6]*dat1[,7])))
x <- cbind(dat1[,4],matrix(1,nrow(dat1),1))
xx <- t(x)%*%x
xy <- t(x)%*%y
beta <- solve(xx,xy)
print(beta)
#    Second regression
y <- as.matrix(log(dat2[,5]/(dat2[,6]*dat2[,7])))
experience <- dat2[,1]-dat2[,4]-6
exp2 <- (experience^2)/100
x <- cbind(dat2[,4],experience,exp2,matrix(1,nrow(dat2),1))
xx <- t(x)%*%x
xy <- t(x)%*%y
beta <- solve(xx,xy)
print(beta)
#    Create leverage and influence
e <- y-x%*%beta
xxi <- solve(xx)
leverage <- rowSums(x*(x%*%xxi))
r <- e/(1-leverage)
d <- leverage*e/(1-leverage)
print(max(abs(d)))
```

**MATLAB Program File**

```matlab
% Load the data and create subsamples
dat = load cps09mar.txt;
# An alternative to load the data from an excel file is
# dat = xlsread(’cps09mar.xlsx’);
experience = dat(:,1)-dat(:,4)-6;
mbf = (dat(:,11)==2)&(dat(:,12)<=2)&(dat(:,2)==1)&(experience==12);
sam = (dat(:,11)==4)&(dat(:,12)==7)&(dat(:,2)==0);
dat1 = dat(mbf,:);
dat2 = dat(sam,:);
%    First regression
y = log(dat1(:,5)./(dat1(:,6).*dat1(:,7)));
x = [dat1(:,4),ones(length(dat1),1)];
xx = x’*x
xy = x’*y
beta = xx\xy;
display(beta);
%    Second regression
y = log(dat2(:,5)./(dat2(:,6).*dat2(:,7)));
experience = dat2(:,1)-dat2(:,4)-6;
exp2 = (experience.^2)/100;
x = [dat2(:,4),experience,exp2,ones(length(dat2),1)];
xx = x’*x
xy = x’*y
beta = xx\xy;display(beta);
%    Create leverage and influence
e = y-x*beta;
xxi = inv(xx)
leverage = sum((x.*(x*xxi))’)’;
d = leverage.*e./(1-leverage);
influence = max(abs(d));
display(influence);
```

**Note (printed slip).** Section 3.25 prints the R call as source(`chapter3.r'), with a backquote before the file name and an apostrophe after it. R needs a matching pair of quote marks: source('chapter3.r').

**Note (printed slip).** The MATLAB listing prints the line “dat = load cps09mar.txt;”. MATLAB's command form of load cannot be assigned to a variable, so the line is an error as printed. Read the function form: dat = load('cps09mar.txt') followed by the semicolon.

**Note (printed slip).** Two lines of the MATLAB listing begin with #, which is the R comment character. MATLAB comments begin with %, as the list at the start of Section 3.25 says, so both lines are errors as printed. Read % in place of #.

**Note (printed slip).** The MATLAB listing prints the typographic right quote (’) where MATLAB needs the straight apostrophe ('): as the transpose in xx = x’*x, xy = x’*y and the leverage line, and around the file name in the commented xlsread line. Pasted as printed these lines fail; type the straight apostrophe.

**Note (addendum).** Mathematical completion: In the R and MATLAB listings, `rowSums(x*(x%*%xxi))` and `sum((x.*(x*xxi))')'` evaluate $h _ {ii} = \sum _ {j=1}^{k} X _ {ij}(𝑿(𝑿^{\prime}𝑿)^{-1}) _ {ij} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i}$ in $O(n k^{2})$ operations and $O(n k)$ memory without materializing the $n \times n$ matrix $𝑷$, and `d = leverage*e/(1-leverage)` computes $\widehat{Y} _ {i} - \widetilde{Y} _ {i} = h _ {ii}\widetilde{e} _ {i} = \frac{h _ {ii}}{1 - h _ {ii}}\widehat{e} _ {i}$ (`Theorem 3.7` and `Result (3.21 case deletion and fitted values)`), assuming $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $\max _ {i} h _ {ii} \lt 1$ on `dat2` (note also that in Stata, `predict leverage, hat` and `predict e, residual` populate all observations in memory using out-of-sample projections where `sam == 0`, so the `if sam == 1` filter on `summarize d if sam == 1` is essential to restrict $\max _ {i}\vert d _ {i}\vert$ to the estimation subsample).

**Note.** The listings reproduce the manuscript, including the MATLAB typography and syntax recorded in the printed-slip notes. Section 3.25 Programming. Source passage: Ch_03/Ch_03.md, lines 1301-1413; manuscript p. 90-93.
