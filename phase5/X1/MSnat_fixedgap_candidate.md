# Erdős #10: fixed-gap middle sieve with joint tail control

## CHECKED — Result and scope

This is a proof candidate for the unrestricted **fixed-gap** version of MS♮, including its real-box mixed tail estimate. It handles arbitrary dense middle sets without a common period. The two mechanisms are (1) a decreasing-prime beta-sieve tree that deletes neighbors in exponent-coordinate space and charges a single pair on each deletion; (2) an extra sieve cutoff on the product of small primes in each monomial, allowing short-sum tail estimates even when the monomial has unbounded degree. Independent referee status: pending for this new proof. The dimension-one head bound and complete-model local-deletion results used below have already been independently refereed.

All sieving primes are odd. Write $d_p=\operatorname{ord}_p(2)$ and $B_p=\{\sum_{j=1}^K2^{a_j}=t_p\pmod p\}$, with arbitrary fixed targets, and let $x_S=\prod_{p\in S}1_{B_p}$ (including $x_\varnothing=1$). Use $U$ for the complete exponent law and $L_{\rm box}$ for independent uniform exponents on intervals of integer length $E\asymp H$. The complete period may be enlarged to include all orders in any comparison. For a prime set $Q$, put $V(Q)=\prod_{q\in Q}(1-1/q)$ and $p_S=\prod_{p\in S}1/p$.

Fix $0<c'<1/3$, $Z=\exp((\log H)^{c'})$, a fixed $b>2$, and a desired level exponent $0<a<1/2$. Take a sufficiently small fixed $\eta>0$, and put $X=H^{b\eta}$. Let $P_0$ be an arbitrary head with $d_p\le Z$, $G=\bigcap_{p\in P_0} B_p^c$, and $Q$ an arbitrary dense middle set with $Z<d_q<H^\eta$ and $q<d_q^b$ (so $Z<q<X$). Put $\Pi=V(P_0)V(Q)$. For sufficiently large fixed $K$, the weights constructed below satisfy:

1. $w^-\le1_{\cap_{q\in Q}B_q^c}\le w^+$ pointwise, and each is a squarefree divisor polynomial in the $x_S$, with coefficients of modulus at most 1 and level $H^a$.
2. For either law $L\in\{U,L_{\rm box}\}$, $c\Pi\le L(1_Gw^-)\le C'\Pi$ and $L(1_G(w^+-w^-))\le\kappa\Pi$, with $\kappa=c\eta^2/[4(C'+1)]$. This implies the requested fixed-gap inequality. The constants $c,C'$ can be chosen before $\eta$ and the final $K$.
3. For every tail set $J$ of at most $r$ primes, where $r$ is fixed, with $p\le A'H$ and $d_p\ge H^\eta$, put $A_J=\bigcap_{p\in J}B_p$ and $N_J=\prod_{p\in J}p$. Uniformly, for the **same weights** and either law,

$$L(1_G w^\pm1_{A_J})=L(1_G w^\pm)/N_J+o(\Pi/N_J).\tag{MS♮-tail}$$

There is no assumption on the gcd between a tail order and any middle exponent period. The proof uses no product-of-primes budget until the last conditional corollary.

## CHECKED — Inputs and choice of parameters

Use the independently checked $c_h V(P_0)\le U(G)\le C_h V(P_0)$ and the project one-order atom bound $U(B_p)\le 1/p+C_Dd_p^{-D}$ for any fixed $D$ and sufficiently large fixed even $K$, from project report, estimate (2). The head constants $c_h,C_h$ are uniform as $K$ increases over the proven budget: condition on extra exponent coordinates, which merely changes the forbidden targets. We also use [prime-field BGK](https://arxiv.org/pdf/2401.04756), [Bourgain's complete primitive-frequency bound](https://arxiv.org/pdf/1509.03768#page=3) (Kim, Theorem 2.3), [Bourgain–Chang's incomplete bound, Theorem 2.5 with hypotheses (1)–(2)](http://archive.numdam.org/item/10.1016/j.crma.2004.08.007.pdf), [the full paper, Corollary 4.5](https://math.ucr.edu/~mcc/paper/122%20NewExp.pdf), Brun–Titchmarsh and Mertens. For the head polynomial use the same two-sided Bazzi–Razborov sandwich as S′, with its parameter correction.

Choose $c=c_h/2$, $C'=2\max(C_h,1)$ and $a_0=a/2$. Use the standard beta-sieve with a sufficiently large fixed beta parameter for dimension one: at a tested child $p$ with prefix product $d$ the admission gate is $dp^{\beta+1}\le D$. Test odd child depths for the upper sieve and even child depths for the lower. The reconstructed expectation of these standard weights under the independent law with hits $1/p$ differs from the Euler product by $O(e^{-s})V$, $s=\log D/\log x$ for sifting cutoff $x$. This is [Tao, Notes 4, Proposition 14 and Lemma 17](https://readpipe.org/posts/4535137c-36df-429e-91bc-7edaaae2e770), including the explicit beta gate (20) used in the lemma's proof. The dimension hypothesis holds by Mertens with $g(p)=1/p$ on the selected subset and zero off it. We use the fundamental-lemma range of large fixed $s$, not a boundary estimate at $s=2$.

Choose $\eta$ so small that $a_0+2b\eta<a$ and the global fundamental-lemma error with $s=a_0/(b\eta)$ is much smaller than $\kappa/C'$. Choose $\omega>0$ sufficiently small after $\eta$, with $\omega<\eta/32$. Use $x=H^\omega$, main cutoff $D_0=H^{a_0}$, and extra cutoff $D_s=H^{\eta/8}$ for the small-prime product. The reference error from the extra cutoff will be $O((b\eta/\omega)^2\exp[-\eta/(8\omega)])$, which can also be made much smaller than $\kappa/C'$. The subsequent $K$ thresholds depend only on these fixed parameters and $r$, not on $H$, the prime sets, targets or tail sets. A large fixed log cutoff $Y=(\log H)^B$ used below may be chosen after $K$; for the displayed errors $B>10$ suffices.

## CHECKED — Remove smooth-heavy middle orders and build the graph

Write $R_q$ for the part of $d_q$ supported on primes $\ell>Y$ and $I(q)=\{\ell>Y:\ell\mid d_q\}$. Call $q$ good if $R_q\ge\sqrt{d_q}$. As in the refereed MS′ proof, bad middle primes have reciprocal mass $o((\log H)^{-D})$ for every fixed $D$. Indeed, $\sum_{p:d_p=d}1/p\le(1+\log d)/d$. A bad order has a $Y$-smooth divisor $s>\sqrt Z$; bounding the cofactor harmonically and applying Rankin at $1/\log Y$ gives

$$\sum_{q\text{ bad}}1/q\ll (1+\log H)^2Z^{-1/(2\log Y)}\prod_{\ell\le Y}(1-\ell^{-1+1/\log Y})^{-1},$$

with the product $(\log Y)^{O(1)}$. Bad middle primes are still dense at their full order, so their unconditional hit mass is at most a fixed multiple of their reciprocal mass by BGK. Write $Q_g$ for the good set. Join distinct vertices of $Q_g$ by an edge when their $I$ sets intersect.

For any $\ell>Y$, Brun–Titchmarsh and $p\equiv1\pmod\ell$ give

$$\sum_{p\le X,\ \ell\mid d_p}1/p\ll (1+\log\log(3X))/\ell.$$

Fix a head sparsity exponent $D_h>4b+4$ and use the atom lemma with exponent $D_h$. Head primes called dense in this proof satisfy $p<d_p^{D_h}\le Z^{D_h}<X$ for large $H$; all others are called sparse. Since at most $d$ primes have order $d$, for each $\ell>Y$ their weighted sparsity budget $\sum_{p\text{ sparse},\ \ell\mid d_p} d_p^{-4}$ is $O(\ell^{-3})$. Thus the summed head budget touching $I(q)$, with costs $1/p$ for dense and $d_p^{-4}$ for sparse, and the summed reciprocal neighbor weight of $q$ in the middle graph, are each at most

$$\Delta\ll (\log H)(1+\log\log H)/Y.\tag{1}$$

Here $|I(q)|\ll\log H$, and costs may be counted repeatedly. Thus $\sum_{\{p,q\}\text{ edge}}1/(pq)\ll\Delta(1+\log\log H)$. Also $\sum_{S\subseteq Q_g}p_S=\prod_{q\in Q_g}(1+1/q)\ll\log H$.

## CHECKED — The graph-pruned tree produces pointwise weights

For a Boolean assignment and a finite set $V$, write $F(V)=\prod_{q\in V}(1-x_{\{q\}})$. For each independent decreasing prefix $S$ take the available set $V_S$ of all smaller vertices having no edge to $S$ (at the root, all of $Q_g$). If $N(q)$ denotes the neighbor set of $q$, the least-hit identity gives the exact recursion on an available set $V$:

$$F(V)=1-\sum_{q\in V}x_{\{q\}}F(V_{<q}\setminus N(q))+R(V),\qquad 0\le R(V)\le\sum_{\{p,q\}\subset V\text{ edge}}x_{\{p,q\}}.\tag{2}$$

Indeed $R(V)=\sum_q x_{\{q\}}[F(V_{<q}\setminus N(q))-F(V_{<q})]$ and the bracket is bounded by the number of hit deleted neighbors in $V_{<q}$. A retained child therefore has an independent prefix and the recursion can continue.

Use the global beta gate $d p^{\beta+1}\le D_0$ at the usual testing parity. At the **same global parity**, if the candidate $p\le x$, impose a second gate $d_{\rm small}p^{\beta+1}\le D_s$, where $d_{\rm small}$ is the product of the previous primes at most $x$. At other depths retain every available child. Expand (2) until no child remains. The omitted subtrees in the lower tree have even child depth and hence positive sign in the exact expansion of $F(Q_g)$; upper-tree omissions have odd child depth and negative sign. At retained prefix $S$, the contribution $x_SR(V_S)$ has sign $(-1)^{|S|}$. Thus lower weights use the alternating retained-prefix sum and **subtract** $x_S\sum_{\{p,q\}\subset V_S\text{ edge}}x_{\{p,q\}}$ for odd prefixes; upper weights use their alternating sum and **add** that correction for even prefixes. Pointwise (2) proves the bracket. Use this bracket on $Q_g$ and subtract $\sum_{q\text{ bad}}x_{\{q\}}$ from the lower weight to restore the entire $Q$.

All independent-prefix monomials have total product at most $D_0$ and small product at most $D_s$: a tested prefix is within cutoff, and appending one untested prime after a tested one stays within cutoff by its monotone order and $\beta\ge1$. The first untested prime in either the full or small sequence is within that cutoff by $X<D_0$ or $x<D_s$. The extra pair may multiply the total by $X^2$ and the small product by at most $x^2$. So every support $S'$ of either weight satisfies

$$\prod_{q\in S'}q\le H^a,\qquad \prod_{\substack{q\in S'\\q\le x}}q\le H^{\eta/4}.\tag{3}$$

In a correction monomial the conflicting pair is its two smallest primes, and the remaining prefix is unique. Such a monomial cannot coincide with an independent-prefix monomial. Bad singletons are disjoint from both. Thus coefficients have modulus at most 1 and there are at most $H^a$ monomials in each weight. The pair plus the independent prefix may still have unbounded total degree; (3), not bounded degree, is the required constraint.

## CHECKED — Independent reference expectation and the two cutoff errors

In the independent reference law let the Boolean hit probabilities be $1/q$. First ignore the graph and the correction terms but keep both admission gates. The boundary identity for the truncated Buchstab tree is exact: the magnitude of the expectation deficit or surplus is the sum over its first omitted children of $p_S V((Q_g)_{<\min S})$, since all omissions have the same sign. Any omission due to the global gate is an omission of the ordinary beta sieve (paths were already globally admitted). Its sum is $O(e^{-a_0/(b\eta)})V(Q_g)$.

For an additional omission due to the small gate, fix the high prefix $S_h$ of primes $>x$. At a small child every remaining prime is low; the boundary weight factors into $p_{S_h}$ times the usual low-prime boundary weight. The testing parity for the low sequence is shifted by $|S_h|$, so for each $S_h$ its contribution is bounded by the larger of the ordinary upper/lower beta-sieve deficits at level $D_s$, on all low primes. Relaxing the global restrictions and summing over all high prefixes gives at most

$$\prod_{q>x}(1+1/q)\;O(e^{-\eta/(8\omega)})V((Q_g)_{\le x}).$$

Relative to $V(Q_g)$ this is $O((b\eta/\omega)^2e^{-\eta/(8\omega)})$ by Mertens. This proves the two reference error estimates in the parameter choice. Inserting the graph into the raw alternating sum just drops monomials containing an edge. Their total reference weight is at most $\prod_{q\in Q_g}(1+1/q)\sum_{\{p,q\}\text{ edge}}1/(pq)=o(\Pi)$ by (1). The bad-prime Euler factor differs from 1 by less than every log power. Also $\Pi\gg 1/\log H$: dense head and middle primes are all at most $X$, and the sparse-head reciprocal sum is uniformly bounded by $\sum_{d\ge2}d^{1-D_h}$.

## CHECKED — Actual complete moments for independent prefixes and pair corrections

For independent $S$, the $I(q)$, $q\in S$, are disjoint. Conditional on all blocks outside their union, the tests of $S$ are independent and each has mean $1/q+O_K(q^{-3})$ by BGK: the unfixed subgroup order is $R_q\ge\sqrt{d_q}>q^{1/(2b)}$. Choose $K$ sufficiently large for the exponent 3, also in the weaker-order applications below. The product is $p_S(1+O_K(1/Z))$ uniformly, including unbounded $|S|$, because $\sum_{q>Z}q^{-2}=O(1/Z)$.

Delete from $G$ every head test touching the union of these blocks and call the resulting event $G_S$. It depends only on the outside blocks. Its mean differs from $U(G)$ by $O_K(|S|\Delta)$, using (1) and the single-head atom bounds. To replace $G_S$ by $G$ **inside** a joint hit count we need a scaled bound for deleted events. For every head prime $p$, classify $q\in S$ as strong if $R_q/\gcd(R_q,d_p)<d_q^{1/4}$, and put $C_p$ for this subset. Each strong test consumes $\gcd(R_q,d_p)> d_q^{1/4}>Z^{1/4}$. Since the $I(q)$ are disjoint, the product of these gcds divides $d_p\le Z$. Thus there are at most four strong tests, and $\prod_{q\in C_p}q\le d_p^{4b}$.

Condition on every exponent modulo $d_p$ and on all other coordinates except the unfixed parts of the weak blocks. Weak tests then see independent cosets of orders at least $d_q^{1/4}>q^{1/(4b)}$. The head test and the strong tests are fixed on this conditioning: their coordinates are among the fixed residues or outside the weak blocks. BGK gives their joint weak-hit cost at most a uniform constant times $p_{S\setminus C_p}$. If $p$ is dense, apply the fixed-number joint Fourier bound to $p$ and $C_p$, obtaining $U(B_p x_{C_p})\ll p_{C_p}/p$. To check this input explicitly, at every primitive conductor the full subgroup has order at least the largest local order, hence a fixed positive power of the conductor for at most five primes with fixed density exponents. Sum the errors by conductor, as in the refereed fixed-factor rule. If $p$ is sparse, simply use $U(B_p x_{C_p})\le U(B_p)\ll d_p^{-D_h}\le p_{C_p}d_p^{-4}$. Thus

$$U(B_p x_S)\ll p_S\begin{cases}1/p & (p\text{ dense}),\\d_p^{-4}&(p\text{ sparse}).\end{cases}\tag{4}$$

Summing over touched tests costs $O_K(p_S|S|\Delta)$. Consequently

$$U(1_G x_S)=U(G)p_S+O_K\bigl(p_S(|S|\Delta+1/Z)\bigr).\tag{5}$$

The sum of these errors over the independent terms is $o(\Pi)$, since $\sum_S|S|p_S\le(\sum_q1/q)\prod_q(1+1/q)$.

For a correction monomial $S\cup\{p,q\}$, the pair is disjoint in exponent blocks from $S$ by availability. Condition outside the blocks of $S$; the pair is fixed and $S$ costs $O(p_S)$. Then the two-prime joint bound gives $U(x_Sx_{\{p,q\}})\ll p_S/(pq)$. Total correction expectation, even with $G$ removed, is at most $O(\prod_q(1+1/q)\sum_{\rm edges}1/(pq))=o(\Pi)$. Bad singletons likewise cost $o(\Pi)$.

It follows from (5) and the two reference gaps that both complete weighted means are $U(G)V(Q)$ up to at most $\delta U(G)V(Q)+o(\Pi)$, where $\delta$ is as small a fixed multiple of $\kappa/C'$ as specified above. This proves the complete lower floor, upper bound and aperture. The next step explicitly transports the required means and mixed counts rather than treating tail periods as at most $H^a$.

## CHECKED — Mixed tail Fourier lemma with an unbounded number of middle factors

For any support $S'$ satisfying (3), any bounded tail set $J$ as in the theorem, and any head-residue cell $a_j=b_j\pmod{M_j}$ with $M_j\le H^{o(1)}$, one has, in either law, uniformly on each nonempty cell,

$$L(x_{S'}1_{A_J}\mid\mathrm{cell})=L(x_{S'}\mid\mathrm{cell})/N_J+O(H^{-L_0}),\tag{6}$$

where $L_0$ is any prescribed fixed constant, by choosing $K$ large enough after the fixed scales and $r$. Here in the complete model the period is divisible by the cell moduli. In the box this conclusion is a short-sum estimate, not a total-variation comparison for the joint tail period.

Proof: expand the joint additive Fourier expression. The terms with no active tail frequency give precisely the marginal divided by $N_J$. For each other term restrict to its conductor. For one exponent already on a cell, enlarge its progression modulus $M_j$ by the orders of the active small middle primes $q\le x$. By (3) the resulting modulus $M$ is at most $H^{\eta/3}$ for large $H$. There are at most $B_1=\lceil a/\omega\rceil$ remaining large middle factors. Fix $\chi>0$ with $\chi B_1<\eta/12$. Repeatedly absorb into $M$ any remaining large middle factor $q$ whose relative order $d_q/\gcd(d_q,M)<H^\chi$, by replacing $M$ by $\operatorname{lcm}(M,d_q)$. Each step multiplies $M$ by less than $H^\chi$. At the end $M<H^{\eta/2}$, every unabsorbed middle factor has relative order at least $H^\chi$, and every active tail factor retains order at least $H^{\eta/2}$. Tail factors are never absorbed.

Now condition further on the residue modulo this $M$. The absorbed character phases are constants. The remaining conductor includes a tail prime and has at most $r+B_1$ factors; every prime factor is at least $H^{\min(\eta,\omega)}$, every local step order is at least $H^{\min(\chi,\eta/2)}$, and the conductor is at most $H^a(A'H)^r$. The step is $2^M$; the box progression has length $\gg H^{1-\eta/2}$. Thus the bounded-factor, large-prime, local-order and length hypotheses of Bourgain–Chang's Theorem 2.5 hold with fixed positive exponents independently of $|S'|$. The character is primitive on the remaining conductor: restriction removes components with frozen phase and leaves nonzero coefficients at all other active primes. A progression shift multiplies the coefficient by a unit only. In the complete case one can use the complete primitive-frequency bound for the same remaining subgroup. Hence this one-coordinate mixed Fourier average is $O(H^{-\delta_0})$ for fixed $\delta_0>0$, uniformly over the extra conditioning, and the bound survives averaging the cells. By independence of the $K$ coordinates within the original residue cell, its contribution is $O_K(H^{-K\delta_0})$. Fourier inversion averages this bound over the frequencies, proving (6) for large enough fixed $K$. The argument includes originally aliased tail orders, because only the **incremental** orders of absorbed middle factors are charged to $M$.

## CHECKED — Inserting the head and transporting the means

For an independent-prefix term $S$, use a two-sided head polynomial sandwich for $G_S$, not for $G$ itself. It uses only coordinates outside $\bigcup_{q\in S}I(q)$, because all remaining head tests do. The project construction, with fair-bit error $(\log H)^{-8}$, yields pointwise bounds $P_-\le1_{G_S}\le P_+$ on the exact residue variables after averaging the lift, with $U(P_+-P_-)\ll(\log H)^{-8}$. Each polynomial has total absolute coefficient mass $H^{o(1)}$; its bounded monomials depend on each $a_j$ modulo $H^{o(1)}$ because their degree in the encoded bits is $O_K((\log Z)^2)$ and $c'<1/3$. These parameters are uniform in the subset of head tests deleted and in the targets. Let $\Theta=P_+-P_-\ge0$. The outside-block conditional product bound implies

$$U(\Theta x_S)\ll p_S(\log H)^{-8}.\tag{7}$$

For a monomial times $x_{S'}$, in a **nonmixed** expectation the full exponent modulus at each coordinate is at most $H^{a+o(1)}$. Box residue counting therefore changes its mean from $U$ by $O(H^{a-1+o(1)})$. This also holds after summing the $H^{o(1)}$ coefficient mass of a head polynomial, with the $o(1)$ enlarged. In particular (7) transfers to the box with that additive error. To restore $G$ instead of $G_S$ in the means, sum over deleted head hits. A product $B_p x_S$ is periodic modulo at most $d_p\prod_{q\in S}q\le H^{a+o(1)}$. There are at most $O(Z^2)=H^{o(1)}$ head primes (at most $d$ per order). Hence the transport error after summing all these terms and the at most $H^a$ sieve supports is $H^{2a-1+o(1)}=o(\Pi)$. Their complete expectations are controlled by (4) and (1). This proves transfer of the independent-prefix weighted means to the box at total cost $o(\Pi)$; pair corrections and bad singletons transfer termwise and already have total unconditional expectation $o(\Pi)$ in $U$. Thus all claimed box floor and aperture bounds follow. No total-variation bound on the entire head, middle or tail period is used.

For the mixed count with $G_S$, apply (6) to each monomial of each sandwich polynomial, treating its residues as the cell and averaging. Then multiply the pointwise sandwiches by $x_S1_{A_J}\ge0$. The result for either law differs from $L(1_{G_S}x_S)/N_J$ by at most $L(\Theta x_S)/N_J+H^{-L_0+o(1)}$. Summed over supports this is $o(\Pi/N_J)$ by (7), its box transport, and $L_0>a+r+3$.

To restore $G$, the same (6) applied on cells modulo $d_p\le Z$ gives

$$L(B_p x_S1_{A_J})=L(B_p x_S)/N_J+O(H^{-L_0})$$

because the head hit is measurable on those cells, even when the head prime itself is huge. Sum (4) with (1), and in the box use the preceding nonmixed transport error divided by $N_J$. These deletion costs sum to $o(\Pi/N_J)$, so the claimed estimate holds with $G$ on every independent-prefix part after summing. Finally, for pair corrections and bad singletons drop $G$ to bound absolute contributions; applying (6) without a cell shows their total mixed expectation is $o(\Pi/N_J)$ from their nonmixed bound. This proves (MS♮-tail) for the entire weights, uniformly over all $J$ and with no dependency of the weights on $J$.

## CHECKED — Modular consequence if the new proof passes independent review

For a fixed bit budget $\prod P\le2^{AH}$ of odd primes, the box estimates above can be combined directly with the project's tail argument to give $\gg_{A,K}H^K/\log H$ surviving tuples for a fixed $K$ (possibly depending on fixed $A$). This is a modular noncovering result only, not the existence of a prime remainder. Here is the error bookkeeping so the application does not rely on transferring the true tail period.

Sparse middle primes $p\ge d_p^b$, $Z<d_p<H^\eta$, can be removed at absolute total cost $O_K(Z^{2-b})+O_K(Z^{2-D})$ from the one-order atom bound of exponent $D>b$ and the box marginal factor $(1+d_p/E)^K$. For tail primes $p\le A'H$, take odd fixed Bonferroni depth $r$ large enough that the independent remainder is at most $\eta/8$, using their reciprocal mass at most $\log(1/\eta)+o(1)$ and Euler product at least $(1-o(1))\eta$. The even/odd truncated sums $S_e,S_o$ satisfy $S_e-S_o\ge (7/8-o(1))\eta$ and $S_o\le(1+o(1))/(2\eta)$. Substitute the same $w^-$ at even depths and $w^+$ at odd depths, using the pointwise bracket multiplied by nonnegative head/tail indicators. Uniform mixed errors sum to $o(\Pi)$ because $\sum_{|J|\le r}1/N_J=O_\eta(1)$. The loss from the fixed aperture is at most $\kappa(C'+1)\Pi S_o$, which leaves a fixed positive multiple of $c\eta\Pi\gg1/\log H$.

For $A'H<p\le H^{L_1}$ with $d_p\ge H^\eta$, the single-prime Bourgain–Chang estimate on the box gives $\Pr(B_p)\le1/p+O(H^{-D_1})$ with $D_1>2$ at sufficiently large fixed $K$ depending on $L_1,\eta$. Since the budget allows $O(AH/\log H)$ such primes, their total loss is $O(A/(A'\log H))+o(1/\log H)$. For $p>H^{L_1}$ with $H^\eta\le d_p<H$, the project atom bound with exponent $D>2/\eta$ and the box marginal bound give $o(1/\log H)$. For $p>H^{L_1}$ with $d_p\ge H$, fixing all but one exponent forbids at most one value in an interval of length $E\le H$, so the budget gives loss $\le AH/(E L_1\log_2 H)$. Choose $E=H+O_K(1)$, $L_1$ sufficiently large in terms of $A$ and the fixed head floor, then use $K$ large enough for that $L_1$, and choose $A'$ sufficiently large. The lower constants do not shrink when $K$ is enlarged, by the uniform head bounds and the fixed reference gaps. Both large-tail absolute losses are then smaller than the survivor floor. This yields the claimed modular count if the fixed-gap proof is confirmed. It does not assert that any surviving remainder is prime.
