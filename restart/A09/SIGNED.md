# Signed residue minorants do not evade the conductor obstruction (PROVED)

Notation is as in `SELECTIVE.md` and `ADAPTIVE.md`. In particular $C$ consists of the odd classes $n-t\bmod2^m$ with $s_2(t)\le k$ and $t\bmod2=\delta$. A signed minorant here means any real weight $w$ with $w\le0$ off $C$ and total $M=\sum w>0$. The normalization $w\le1$ on $C$ is immaterial to the statements: scale any such weight down to achieve it. A positive prime sum against a signed minorant is a sufficient criterion for a hit, just as for a nonnegative supported weight.

## 1. Signed high-conductor energy

With $g=\varphi(2^m)$, $B=2^{m-a}$, $V=\sum_{j=0}^{k-\delta}\binom{m-a}{j}$ and $w_+=\max(w,0)$ pointwise, one has

$$\sum_{\operatorname{cond}(\chi)>2^a}|\widehat w(\chi)|^2\ge g(1-V/B)\sum_b w_+(b)^2. \tag{1}$$

The projection onto the characters of conductor at most $2^a$ is the mean on each fiber of size $B$. The fiber has at most $V$ positive coordinates. If its mean is nonpositive, its squared residual on the positive coordinates is already at least the sum of their squares. If the mean is positive, the squared residual on the entire fiber equals $\sum w^2-(\sum w)^2/B$. Here $0<\sum w\le\sum w_+\le\sqrt{V\sum w_+^2}$, so the residual is at least $(1-V/B)\sum w_+^2$. Sum and apply Parseval. The coefficient is attained on a single fiber carrying exactly $V$ equal positive entries and zero elsewhere.

Let $s$ be the number of positive coordinates and $U=\sum w_+$; then $\|w\|_1=2U-M\le2U$. By (1), Cauchy–Schwarz and the bound $|\widehat w|\le2U$,

$$\sum_{\operatorname{cond}(\chi)>2^a}|\widehat w(\chi)|\ge \frac{g(1-V/B)U}{2s}. \tag{2}$$

For $k=o(m)$, use $m-a=2(k-\delta)+1$ so $V/B=1/2$. With a nonnegative fixed-profile smooth interval weight, the argument using absolute zero contributions in `ADAPTIVE.md` goes through: the principal term is $\asymp MH/g$ and the absolute high-conductor term is $\gg(U/s)\sqrt n\log(qn/H)$. For polynomial-size $q$ and $H\le n/\log n$, termwise domination still needs $H/q\ge n^{1/2-o(1)}$, using $U\ge M$ and $s=n^{o(1)}$. The result does not address signed, nonseparable weights jointly depending on the class and the height inside the interval, nor genuine cancellation of the zero terms.

## 2. Exact optimum for selected levels, even with negative mass

Normalize $M=1$, and compute $D_c$ from the projected signed masses exactly as in `SELECTIVE.md`. The minimum of $\sum_{c\in S}D_c$ over the signed minorants is still

$$|S|-2\mathbb E\min(\operatorname{Bin}(|S|,1/2),k-\delta). \tag{3}$$

First aggregate by the previously selected bits and use the triangle inequality on each group of prefixes. The resulting binary-tree lower bound has cost $|u_0-u_1|$ at a split of mass $u=u_0+u_1$, and leaf masses on patterns with more than $k-\delta$ ones must be nonpositive. At a subtree with total mass $u\le0$, one can attain cost zero by assigning every leaf the same nonpositive weight; if $u>0$ all the costs scale linearly with $u$. For a split with positive parent mass and one negative child, the other child is larger than $u$. The imbalance is larger than $u$, and the cost on the enlarged positive child is no smaller than its optimal cost at mass $u$. If the positive child is feasible at all, replacing the negative child by zero and putting exactly $u$ in the positive child can only improve the split. If it is infeasible, the original split was infeasible as well. Thus both children can be taken nonnegative in the optimum. The ordinary Bellman recurrence in `SELECTIVE.md` now applies and gives (3). The nonnegative stopped-fair measure on the selected bits, with all other nonparity bits zero, attains the bound also for the original refinement. In particular even a signed minorant must spend one allowed one per completely canceled exact conductor level. Negative compensating mass does not reduce the minimum cost.
