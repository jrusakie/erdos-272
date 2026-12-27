# Large minimum omitter on a finite board, O §9

Throughout this step *all rows have size at least four*. The site in question, translated to zero, must have an omitter. Set $N=n-1$ and let $\ell\le s_0\le r'\le N$ bracket the size of its smallest omitter. In the following checks on O'Keefe's argument, $C,y$ count crooked rows containing and missing zero, $P,G'$ count genuine unit and nonunit rows. $X$ counts pairs outside zero covered by rooted genuine rows and $Y$ counts non-AP triples covered by any genuine row.

## Four simultaneous inequalities

The first contact and double counts from §§5–6 give
\[
 C\le V(r')=r'(n-2)-\binom{r'}2,\qquad
 2C+X\le W=\binom N2+\lfloor3N/4\rfloor.
\]
Use $D_3(n)=\binom n3-\lfloor (n-1)^2/4\rfloor$ for the triple stock. Intrinsic triples are private even against the genuine rows, giving
\[
 ty+Y\le D_3(n)+D_0,\qquad 3C+ty+Y\le D_3(n)+D_0+2N.
\]
Indeed a crooked four-set with two AP triples shares a pair between them. The two outward extensions would give an AP four-set. A midpoint and an outward extension give precisely a signed translate and dilation of $\{0,1,2,4\}$, with two intrinsic triples. There are at most $8\lfloor N/4\rfloor$ of these through zero. Every other crooked rooted row contributes at least three, by inspection of four-sets and §7.

Here is my check of Geometry.price in bridge/base.rs. Set $m=\ell-1$. The price $t$ is at most $\binom m2$. For longest length $k$ requiring at least two deletions the two estimates at size $\max(\ell,k+2)$ are valid since they increase with size at fixed $k$. The coprime lower estimate uses the prime union bound with lengths rounded up and is checked nonnegative. At one deletion, with the extra point on the grid, a gap $g\ge2$ charges every pair among the nearest $m$ terms whose distances have gcd below $g$. Their hull would require a site strictly inside the gap. Since the gcd divides the distance difference, the shortfall $\lambda_g$ vanishes for $g\ge m$ and is at most one at $m-1$.

At one pitch and orientation the rows with a possible shortfall lie on one residue line. Group cores by containing the last edge of an earliest-ending remaining core. The chosen cores have pairwise disjoint edge sets, giving at most $\lfloor H/(m-1)\rfloor$ groups in width $H$. There is another partition into at most three such edge classes. With earliest end $E$, starts before $E$ share the edge ending at $E$ and other starts must be in $[E,E+b]$ by actual intersection, $b=\min(m-1,H+1-m)$. The first $m-1$ potential starts there share the edge starting at $E+m-2$ and the last possible start forms its own class. Restricting to gaps $\le m-2$ removes that last start. In each class the labels are distinct and beyond the latest end. Otherwise an intersection containing an edge would be forced to cross a missing point. Pay the flat $\lambda_b$ at $b=m-1$ with the three-group bound and the remaining positive excess with the two-group bound after regrouping. At position $j$ beyond the latest end use the maximum over $g\ge j$ through $b$. This is precisely the descending sum in the code.

Off the grid the only nonintrinsic case with two core sites has the extra point as midpoint. It costs at most $\lfloor k/2\rfloor$, absorbed already at $k>m$. For pitch $d$ even, rows with this loss lie on one $d/2$ residue line. At a shared midpoint the two flanking terms are common. A second common core step on either side would force a second off-grid point in the intersection. Hence there are at most two owners, each with a single loss if there are two. One allowance $\lfloor m/2\rfloor$ per interior point of the line suffices. Together these charges give the stated $D_0$.

## Displaced spans

Fix a nonnegative common pivot $w$ after reflection. At unit pitch measure arms about $w$. The extreme intervals cover the two entire one-sided stocks of non-AP triples. A present slot straddling $w$ adds triples with its distinct endpoints at separation $v$, numbering $v-2+(v\bmod 2)$. Deduct these from the reward $u$ per slot and keep the positive parts, then deduct the two stocks. This gives $K_u$, allowing zero for an empty class. Ordinary omitters have union arms $a<w,b\le N-w$ if present. The pairs in the union strictly enclosing one of them number at most $R(a,b;\ell)$ by their minimum separation $\ell+1$. Calling these pairs $\mathcal D$, write $X'$ for the pairs counted in $X$ outside $\mathcal D$. Then for $O$ ordinary omitters,
\[
 2(C+O)+X'\le W+\min(2O,R(a,b;\ell)+2(a+b+1)).
\]
The second alternative uses the enclosure injection of §6. The available pairs decrease by $|\mathcal D|$ while at most $|\mathcal D|+a+b+1$ rows receive two units outside that stock. Use zero adjustment if $O=0$.

For genuine rooted rows at pitch $d$, put $\rho=\lceil w/d\rceil$. Distinct primitive pairs on the different signed lines have distinct original gcds across pitches. For actual extreme arms $i,j$ the primitive count is the sum of the two halved square coprime counts rounded down and the mixed rectangle count. The only possible exclusions from positive pairs have left index below $\rho$ and right index at least $\rho$. The pair $(\rho-1,\rho)$ for $\rho\ge2$ cannot strictly enclose an ordinary omitter since it has no intervening term on this grid. Mixed uncovered pairs each force an absent interval in the rectangle through $0,\rho$. For $(-1,1)$ at $\rho=0$ absence forces no row across zero on this line. Both arms then reach at least three if the pair is to be counted. Use the missing slot $(-2,2)$ whose pair is nonprimitive. The slope table takes all splits of a span, all lower bounds on the right arm, and the previous span's maximum. Zero covers absence and impossible pivots. It follows that $2F-X'\le\Delta(w)$ for genuine rooted count $F$.

In distant the weights on the two alternatives above are $v/t,1-v/t$. After adding the rooted inequality the remaining $2vO-2Y$ is at most $2K_v$. Nonunit genuine omitters are bounded separately by the slot count at minimum length $\ell$. The five prices are minimized at fixed arms, then a prefix maximum with zero gives the worst arms at each pivot. The case $w=0$ has no ordinary omitter. The divisor $2t$ acts on a nonnegative numerator, so integer truncation is safe.

## Orders from 152 to 675

In bridge/middle.rs the contact cap is $v_0=\min(V(r'),\lfloor W/2\rfloor)$. The rooted ordinary rectangle of span $k$ may allow all lengths to pay for each missing pair from $\binom k2$ by a missing slot. At fixed span balance the dimensions subject to the board limits. Before $\binom k2$ exceeds $W-2v_0$ the product increases. After that switch the doubled expression before rounding has increment
\[
 2\min(\lfloor(k+3-w)/2\rfloor,a+1,b-w+1)-k .
\]
This is nonpositive when $w\ge3$. At smaller $w$ it is nonnegative until $2\min(a+1,b-w+1)$ and nonpositive thereafter. The projected switch, successor, bend and boundary suffice. The second bound uses the direct minimum length rectangle. Adding the omitting rectangle gives the bound $J$ on $P+C$.

The nonunit estimate $G_0$ allows a line avoiding zero or either orientation of a line through zero, maximizing separately over the pivot on that line for fixed board position. The interval upper estimate $K(u)$ takes the positive reward sum with all minimum lengths relaxed to one over every split on the board. The joint expression
\[
 tG_0+K(u)+D_3(n)+D_0+2N+(u-3)v_0+(t-u)J
\]
is valid by regrouping the four inequalities, since $3\le u\le t$. Both $v_0,J$ can increase by at most the increase of $V$ and the sum of their coefficients is at most $t$. This permits the size bin extension. Grouping by order embeds in the larger board at the smaller target $B(l)-l+1$. Subdivision retains the same threshold per group. I checked the inclusive endpoints of the five outer bands and the restart after a successful bin.

## Orders from 15 to 151

In bridge/fine.rs take $2h\le t-3$ and $J=t-3-2h$. The quantity to bound after the fixed terms $D_3+D_0+2N+hW+JV(r')$ is $t(P+G')-hX-Y$.

* In ordinary, rooted ordinary presence fixes the left extent $a$, right extent $b$ and total right extent $w+j$. The extreme intervals pay for the two triple stocks and the pairs on either side of zero or crossing zero up to $w$. Additional pairs have left endpoint negative and right endpoint beyond $w$. The root prefix accumulates only slots of size at least four. The omitting prefix starts at size $\ell$. A running maximum allows $b\le w+j$ unless $w=0$ when all ordinary intervals contain zero. In the other state the ordinary left extent from $w$ is strictly less than $w$ unless $w=0$. Empty union is explicitly possible.
* In contact, $\Gamma(g)$ counts ordered incomparable divisor pairs clipped at $g-1$. This bounds the supported correction by §4. If the chosen omitter hits $[1,w]$, its first contact gains at least $(a+b-1-\max\Gamma)_+$ against the $n-2$ allowance. Otherwise choose the nearest negative contact and nearest contact beyond $w$ in the rooted extent first, when they exist. Their initial allowances are at least $n-3$, and their supports have lengths at least $1+a+w$ and $1+b$. Earlier slots in the two lists $[-i,w]$ for $i>0$ and $[0,j']$ for $j'\ge w$ are absent since they miss the omitter. These are disjoint lists. A running minimum through the current contact uses the prefix of missing rewards *before* that contact. Absence of the entire side instead uses the full prefix. The savings can be clipped separately at zero. At $w=0$ only this second case is needed.
* In line, subtract all possible previous primitive payments on at most $q=\lfloor U/d\rfloor$ gaps of ordinary span $U$. The primitive pair bound uses a lower envelope on the full span and an upper envelope on the overlap, the latter zero without rooted ordinary presence. The triple weight for separation $v\ge3$ is $\min(\varphi(v),t-h)$ in total, since consecutive gaps are coprime exactly at the $\varphi(v)$ choices. The two running sums give the full weighted stock. Primitive triple gcds distinguish pitches. Uncovered triples must straddle both required sites by the extreme intervals. Their missing slot pays at most $t-h$ along with at most $h$ on its pair. The short exceptional pair used above transfers only $h$ to the nonprimitive slot and hence fits.
* In omitting the lower length shifts down by one precisely for a nonintegral pivot in pitch units since the slot contains both flanking terms. At a line missing zero use the omitter cap. A pitch-two row of opposite parity rules out lines through zero for every even pitch. In the complementary state pitch two is confined to the line of zero if present. Native.score allows independent positions and charges the new primitive objects. Its direct cap also follows by counting all slots at minimum size four. The on_board table uses one common root position for all pitches without these charges. Its reversed prefixes allow exactly the positions from the necessary left extent through $N-w-j$.
* For each fixed state the best admissible allowance on $V(r')$ is the maximum over the prices, with Euclidean floor division for negative residuals and explicit all-or-none at $J=0$. Only then is the minimum over states taken. The threshold check prevents any failed size bin from advancing. The short driver covers the two main thresholds and the four extra orders 24–27 with saving four. At coincident thresholds the saving $N$ implies the unsaved assertion.

These computations use ordinary signed integers with Rust overflow checks enabled in the local replay. They remain part of the computational proof. The Lean tail in this project follows a different route.
