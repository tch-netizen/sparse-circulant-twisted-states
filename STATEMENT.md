# Sparse circulants and stable twists

All names below are in namespace `Twist`. The ambient variables are `{n : ℕ} [NeZero n]` and `T : Finset (ZMod n)`. The instance means $n\ne0$, needed for finite residues. The requested theorem also explicitly assumes $2\le n$. All arithmetic on vertices and jump indices is in $\mathbb Z/n$. For $a$ in this ring, write $[a]$ for `a.val`, the representative in $\{0,\ldots,n-1\}$.

## Model

| Lean definition or expression | Mathematical reading |
|---|---|
| [`circulant T`](Twist/Model.lean#L17) = `SimpleGraph.fromRel (fun u v => u - v ∈ T)` | $u\ne v$ and at least one of $u-v,v-u$ belongs to $T$. Under $0\notin T$ the inequality is automatic. The decidability instance at line 20 tests this disjunction with the inequality. Repetitions of an edge give no extra weight. |
| `(circulant T).Connected` | Mathlib connectivity. Every pair is joined by a finite walk and the vertex type is inhabited. |
| `G.neighborFinset u` and `G.degree u` | The finite set of adjacent vertices and its cardinality. [`mem_jumps`](Twist/Main.lean#L8) identifies the neighbors at zero with $S=(T\cup(-T))\setminus\{0\}$. Translation proves `degree_eq_zero_vertex`, so $\delta=\deg(0)$ is the common degree. |
| [`angle a`](Twist/Model.lean#L23) | $2\pi[a]/n$ radians. |
| [`twist p u`](Twist/Model.lean#L25) = `angle (p * u)` | $\theta_u=2\pi[pu]/n$. `twist_lift` proves that $2\pi[p][u]/n$ differs from this value by exactly $2\pi\lfloor[p][u]/n\rfloor$. `nonzero_twist` proves $\theta_0=0$ and $0<\theta_1<2\pi$ for $p\ne0$. No coprimality requirement on $p$. |
| [`field G θ u`](Twist/Model.lean#L49) | $\sum_{v\sim u}\sin(\theta_v-\theta_u)$. This is the homogeneous attractive model in a co-rotating frame with coupling one. `equilibrium` proves `field (circulant T) (twist p) = 0` for every $p$, including zero. |
| [`energy G θ`](Twist/Energy.lean#L12) | $\frac12\sum_u\sum_{v\sim u}(1-\cos(\theta_u-\theta_v))$. |
| [`form G θ x`](Twist/Energy.lean#L16) | $\frac12\sum_u\sum_{v\sim u}\cos(\theta_u-\theta_v)(x_u-x_v)^2$. Each unordered edge occurs twice, including antipodal edges. This equals the single unordered-edge sum. |
| [`Stable T p`](Twist/Stability.lean#L8) | For every real function $x$ on the vertices with $x\ne0$ and $\sum_u x_u=0$, `form (circulant T) (twist p) x` is strictly positive. A second zero mode fails this definition. |

For any finite simple graph and any real $\theta,x$, [`hasDerivAt_energy`](Twist/Energy.lean#L29) gives the first derivative of $g(t)=E(\theta+tx)$ at every $t$. `hasDerivAt_deriv_energy` proves that $g'$ is differentiable at zero with derivative `form G θ x`. Thus `deriv_deriv_energy` gives the actual Hessian quadratic form, with the energy sign. The vector-field Jacobian has the opposite sign. The formal stability definition is the requested quadratic test. There is no formal claim about basins or long-time convergence.

## Theorems

The main declaration in [Main.lean](Twist/Main.lean#L68) has implicit parameters `{n : ℕ} [NeZero n] {T : Finset (ZMod n)}`.

```lean
theorem exists_stable_twist (_hn : 2 ≤ n) (_h0 : 0 ∉ T)
    (hc : (circulant T).Connected) (h : 4 ^ T.card < n) :
    ∃ p : ZMod n, p ≠ 0 ∧ Stable T p
```

The underscores mark redundant hypotheses kept to mirror the problem. The strict bound already forces $n\ge2$ and `fromRel` always discards loops. Equilibrium is a separate unconditional theorem, so the conclusion gives a genuine nonconstant equilibrium.

| Declaration | Sufficient condition in addition to connectivity |
|---|---|
| `exists_stable_of_degree` | $2^\delta<n$ |
| `exists_stable_log` | $\delta<\log_2 n$ with `Real.logb 2 n` |
| `degree_corollary` | $\delta<\log_2 n-1$ |

All three conclude the same existence statement. `positive_twist` requires only $2^\delta<n$ and produces strictly positive edge cosines without using connectivity.

## Auxiliary definitions and checks

* [`jumpBit j a`](Twist/Degree.lean#L19) is private. Set $b(j,a)=\lfloor4[ja]/n\rfloor$. When $[a]<[-a]$ the bit is $b(j,a)\bmod 2$. When $[a]>[-a]$ it is $\lfloor b(j,-a)/2\rfloor$. In the tie case it is zero for $ja=0$ and one otherwise. The local `code j` in `binary_collision` is this bit function on $S$. Both bits in a distinct opposite pair refer to the same representative.
* [`example17`](Twist/Checks.lean#L22) discharges the hypotheses for $T=\{1,2\}$ in $\mathbb Z/17$ and instantiates the theorem. [`triangle_unstable`](Twist/Checks.lean#L28) refutes strict stability of $p=1$ for $T=\{1\}$ in $\mathbb Z/3$ using $x=\mathbf1_{\{0\}}-\mathbf1_{\{1\}}$.
* [`dyadic m`](Twist/Checks.lean#L54) is the image of $i=0,\ldots,m-1$ under $i\mapsto 2^i\bmod 2^m$. `dyadic_card` gives cardinality $m$. `dyadic_excluded` proves $2^m\le4^{\#T}$ for $m\ge1$. This check addresses the hypothesis only.

## Round 2. The vector field and its Jacobian

All declarations below are in namespace `Twist`. For a finite simple graph with decidable adjacency, write $F$ for the Kuramoto field, $E$ for its energy, $Q_\theta$ for the energy form, and $\langle x,y\rangle=\sum_u x_u y_u$. The phase vector $\theta$ and perturbations $x,y$ are arbitrary real vertex functions. Write $F_x(t)=F(\theta+tx)$ and $E_x(t)=E(\theta+tx)$.

| Declaration | Mathematical meaning |
|---|---|
| [jacobianAction](Twist/Jacobian.lean#L20) | $(J_\theta x)_u=\sum_{v\sim u}\cos(\theta_v-\theta_u)(x_v-x_u)$. |
| [hasDerivAt_field](Twist/Jacobian.lean#L24) | $F_x$ has a vector-valued derivative at zero with value $J_\theta x$. |
| [deriv_field](Twist/Jacobian.lean#L36) | $F_x'(0)=J_\theta x$ using Lean’s derivative operator. |
| [differentiable_field](Twist/Jacobian.lean#L41) | $F$ is Fréchet differentiable on the whole real phase space. |
| [fderiv_field_apply](Twist/Jacobian.lean#L51) | $DF(\theta)[x]=J_\theta x$. |
| [jacobian_constant](Twist/Jacobian.lean#L58) | $J_\theta(c\mathbf1)=0$ for every real $c$. |
| [field_pairing](Twist/Jacobian.lean#L89) | $\langle x,F(\theta)\rangle=-E_x'(0)$, the negative gradient identity. |
| [jacobian_symmetric](Twist/Jacobian.lean#L103) | $\langle y,J_\theta x\rangle=\langle x,J_\theta y\rangle$. |
| [jacobian_form](Twist/Jacobian.lean#L116) | $\langle x,J_\theta x\rangle=-Q_\theta(x)$. |
| [deriv_field_pairing](Twist/Jacobian.lean#L127) | $\langle x,F_x'(0)\rangle=-E_x''(0)$, using actual derivatives on both sides. |
| [stable_iff_deriv_field_negative](Twist/Jacobian.lean#L134) | On any circulant of order $n>0$ at any $p$-twist, `Stable T p` holds iff $\langle x,F_x'(0)\rangle<0$ for every nonzero zero-sum $x$. |
| [stable_iff_fderiv_field_negative](Twist/Jacobian.lean#L141) | The same equivalence with $\langle x,DF(\theta)[x]\rangle<0$ at the $p$-twist. |

## Round 2. Cayley graphs and character counts

Write the group $H$ additively even when it is nonabelian. Thus $u-v$ means $uv^{-1}$ in multiplicative notation. Let $T$ be a finite jump set and $C(H,T)$ the graph below. For counting and stability take $H$ finite of order $N$ with decidable equality. Write $d=\deg(0)$, $b(L,d)=\lceil L/2^d\rceil-1$, and $[a]$ for the least nonnegative residue. For $m>0$, an exponent homomorphism $\chi:H\to\mathbb Z/m$ represents a circle character. Call it **positive** when every edge cosine is strictly positive. Counts distinguish labeled indices, including opposite indices when distinct.

| Declaration | Mathematical meaning |
|---|---|
| [cayley](Twist/GeneralCount.lean#L21) | In $C(H,T)$, distinct $u,v$ are adjacent iff $u-v$ or $v-u$ lies in $T$. The neighbors of zero are $(T\cup(-T))\setminus\{0\}$. |
| [instDecidableRelAdjCayley](Twist/GeneralCount.lean#L24) | Decides the adjacency test from equality on $H$ and membership in $T$. |
| [charAngle](Twist/GeneralCount.lean#L28) | The phase lift $\theta_u=2\pi[\chi(u)]/m$ in radians. |
| [torusChar](Twist/General.lean#L18) | The associated homomorphism $u\mapsto[\chi(u)]/m\bmod 1$ into $\mathbb R/\mathbb Z$. |
| [torusChar_ne_zero](Twist/General.lean#L21) | If $\chi\ne0$, its circle character is nontrivial. |
| [torusChar_angle](Twist/General.lean#L29) | The circle character at $u$ equals $\theta_u/(2\pi)$ modulo one. |
| [CharStable](Twist/General.lean#L38) | $Q_\theta(x)>0$ for every nonzero zero-sum $x$ on $H$, using the same energy form as for circulants. |
| [char_equilibrium](Twist/General.lean#L43) | Every such character satisfies $F(\theta)=0$, including on nonabelian groups. Reflection $v\mapsto u-v+u$ pairs opposite jumps and handles involutions. |
| [char_stable_of_positive](Twist/General.lean#L72) | On connected $C(H,T)$ every positive character satisfies `CharStable`. By the general Jacobian identity this is strict transverse negativity. |

For the next three results $P$ is a finite abelian parameter group. A family $f:P\to\operatorname{Hom}(H,\mathbb Z/m)$ is additive. A quarter bin of a residue $a$ has index $\lfloor4[a]/m\rfloor$. The pairing of opposite jumps uses two bits per distinct pair and one per involution.

| Declaration | Mathematical meaning |
|---|---|
| [count_antipodal](Twist/GeneralPacking.lean#L70) | Let a code on $P$ take values in $M>0$ boxes. Suppose finitely many homomorphisms to $\mathbb Z/m$ separate points and each coordinate stays in one quarter bin per box. Any set containing every nonzero same-box difference has size at least $2(\lceil\#P/M\rceil-1)$. |
| [count_positive_parameters](Twist/GeneralCount.lean#L145) | At least $b(\#P,d)$ nonzero $p$ give positive $f(p)$. Connectivity and injectivity are unnecessary. |
| [count_positive_parameters_double](Twist/GeneralCount.lean#L183) | If $C(H,T)$ is connected and $f$ injective, the lower bound becomes $2b(\#P,d)$. |

For the cyclic rows use $H=P=\mathbb Z/N$ and $f(p)(u)=pu$, so the graph, angles and stability test specialize to the original circulant definitions.

| Declaration | Mathematical meaning |
|---|---|
| [count_positive_twists](Twist/GeneralCount.lean#L237) | At least $b(N,d)$ nonzero $p$ have every edge cosine positive, even without connectivity. |
| [count_positive_twists_double](Twist/GeneralCount.lean#L246) | Connectivity improves the positive nonzero twist count to at least $2b(N,d)$. |
| [count_stable_twists](Twist/GeneralCount.lean#L258) | On a connected circulant at least $2b(N,d)$ nonzero indices satisfy `Stable T p`. |
| [exists_cyclic_from_count](Twist/General.lean#L150) | Connectivity and $2^d<N$ yield a nonzero stable twist by the cyclic count. |

For the following results $H$ is finite abelian and $m=N$. Mathlib’s finite Pontryagin duality gives $N$ complex characters.

| Declaration | Mathematical meaning |
|---|---|
| [charExponent](Twist/GeneralDual.lean#L44) | Sends a complex character $\psi$ additively to the exponent homomorphism whose value at $g$ is the cyclic character index of $t\mapsto\psi(t\cdot g)$ on $\mathbb Z/N$. |
| [charExponent_injective](Twist/GeneralDual.lean#L56) | The exponent map is injective, since evaluating each restriction at $t=1$ recovers $\psi(g)$. |
| [count_positive_characters](Twist/General.lean#L98) | At least $b(N,d)$ nonzero exponent homomorphisms are positive, even without connectivity. |
| [count_positive_characters_double](Twist/General.lean#L111) | Connectivity raises this lower bound to $2b(N,d)$. |
| [count_stable_characters](Twist/General.lean#L124) | With connectivity at least $2b(N,d)$ nonzero exponent homomorphisms satisfy `CharStable`. |
| [exists_stable_character](Twist/General.lean#L134) | Connectivity and $2^d<N$ give a nontrivial circle character whose phase lift is an equilibrium satisfying `CharStable`. |

## Round 2. Pullback through an abelian quotient

Let $\pi:H\to A$ be a group homomorphism with abelian target. Write $d'=\deg_{C(A,\pi(T))}(0)$. Projected jumps that coincide count once, and jumps mapping to zero disappear from the projected graph. For the last two rows both groups are finite and $Q=\#A$.

| Declaration | Mathematical meaning |
|---|---|
| [connected_projection](Twist/GeneralQuotient.lean#L18) | If $\pi$ is surjective and $C(H,T)$ connected, then $C(A,\pi(T))$ is connected. |
| [positive_on_pullback](Twist/GeneralQuotient.lean#L40) | For any $\pi$, positivity of $\chi:A\to\mathbb Z/m$ on the projected graph implies positivity of $\chi\circ\pi$ on the source. Collapsed edges have cosine one. |
| [count_stable_pullbacks](Twist/GeneralQuotient.lean#L67) | If $\pi$ is surjective and the source graph connected, there are at least $2b(Q,d')$ nonzero stable homomorphisms $H\to\mathbb Z/Q$. The proof counts distinct pullbacks inside this set. |
| [exists_stable_pullback](Twist/GeneralQuotient.lean#L82) | Under the same hypotheses and $2^{d'}<Q$, some $\chi:A\to\mathbb Z/Q$ pulls back to a nontrivial circle character giving a stable equilibrium on $H$. |

The last two results use the order and degree of the abelian quotient. They make no assertion that $2^d<N$ alone suffices for a nonabelian group. All stability statements concern the linearization transverse to common phase shifts.



## Negative directions and extremal degrees

**Proved in Lean.** All declarations below are in namespace `Twist`. For $n\ge1$, $T\subseteq\mathbb Z/n$ gives the graph $C_n(T)$ with signed jumps $S=(T\cup(-T))\setminus\{0\}$. Both $p$ and $k$ belong to $\mathbb Z/n$. Write $\theta_p$ for the twist and $Q_p$ for its energy Hessian form. A negative direction means a real vector $x\ne0$ with $\sum_u x_u=0$ and $Q_p(x)<0$. The exponent $m$ is a natural number.

### Test modes and the minimum degree

| Declaration | Mathematical meaning |
|---|---|
| [`modeSum`](Twist/Dyadic.lean#L19) | $M_T(p,k)=\sum_{a\in S}\cos(\theta_p(a))(1-\cos(\theta_k(a)))$ for any $T,p,k$. |
| [`form_cos_add_form_sin`](Twist/Dyadic.lean#L47) | For all $T,p,k$, $Q_p(\cos\theta_k)+Q_p(\sin\theta_k)=n M_T(p,k)$. |
| [`negative_direction_of_mode`](Twist/Dyadic.lean#L70) | If $M_T(p,k)<0$, then $Q_p$ has a negative direction. Connectivity is unnecessary. |
| [`noStableDegrees`](Twist/Dyadic.lean#L249) | $D_n$ is the set of degrees at zero of connected circulants on $n$ vertices with no stable nonzero twist. |
| [`minNoStableDegree`](Twist/Dyadic.lean#L255) | $f(n)=\inf D_n$ in the natural numbers. This equals the minimum when $D_n$ is nonempty and defaults to zero for the empty set. |
| [`lower_minNoStableDegree`](Twist/Dyadic.lean#L257) | If $D_n$ is nonempty, then $\lceil\log_2 n\rceil\le f(n)$. |

### Dyadic family, $n=2^m$ and $T=$ `dyadic m`

| Declaration | Mathematical meaning |
|---|---|
| [`dyadic_degree`](Twist/Dyadic.lean#L145) | For $m\ge1$, every vertex has degree $2m-1$. |
| [`dyadic_connected`](Twist/Dyadic.lean#L156) | For $m\ge1$, the graph is connected. |
| [`dyadic_mode_negative`](Twist/Dyadic.lean#L202) | For $m\ge1$ and $p\ne0$, $M_T(p,p)<0$. |
| [`dyadic_negative_direction`](Twist/Dyadic.lean#L229) | For $m\ge1$ and $p\ne0$, $Q_p$ has a negative direction. |
| [`dyadic_unstable`](Twist/Dyadic.lean#L235) | For $m\ge1$ and $p\ne0$, $\neg\mathrm{Stable}(T,p)$. |
| [`dyadic_family`](Twist/Dyadic.lean#L241) | For $m\ge1$, the graph is connected, every vertex has degree $2m-1$, and no nonzero twist is stable. |
| [`dyadic_min_bounds`](Twist/Dyadic.lean#L267) | For $m\ge1$, $\lceil\log_2(2^m)\rceil\le f(2^m)\le2m-1$. |
| [`dyadic_min_bounds_nat`](Twist/Dyadic.lean#L274) | For $m\ge1$, $m\le f(2^m)\le2m-1$. |

### Ternary family, $n=3^m$

| Declaration | Mathematical meaning |
|---|---|
| [`ternary`](Twist/Ternary.lean#L15) | $T=\{3^j\bmod 3^m:0\le j<m\}$. |
| [`ternary_degree`](Twist/Ternary.lean#L67) | Every vertex has degree $2m$, including when $m=0$. |
| [`ternary_connected`](Twist/Ternary.lean#L74) | For $m\ge1$, the graph is connected. |
| [`ternary_mode_negative`](Twist/Ternary.lean#L219) | For $p\ne0$, there exists $k\ne0$ with $M_T(p,k)<0$. |
| [`ternary_negative_direction`](Twist/Ternary.lean#L258) | For $p\ne0$, $Q_p$ has a negative direction. |
| [`ternary_unstable`](Twist/Ternary.lean#L264) | For $p\ne0$, $\neg\mathrm{Stable}(T,p)$. |
| [`ternary_family`](Twist/Ternary.lean#L269) | For $m\ge1$, the graph is connected, every vertex has degree $2m$, and no nonzero twist is stable. |
| [`ternary_min_bounds`](Twist/Ternary.lean#L275) | For $m\ge1$, $\lceil\log_2(3^m)\rceil\le f(3^m)\le2m$. |
| [`ternary_ratio`](Twist/Ternary.lean#L283) | For $m\ge1$, $f(3^m)/\log_2(3^m)\le2/\log_2 3<2$. |

### Decimal family, $n=10^m$

| Declaration | Mathematical meaning |
|---|---|
| [`decimal`](Twist/Decimal.lean#L14) | $T=\{10^j,3\cdot10^j:0\le j<m\}$ modulo $10^m$. |
| [`decimal_degree`](Twist/Decimal.lean#L89) | Every vertex has degree $4m$, including when $m=0$. |
| [`decimal_connected`](Twist/Decimal.lean#L100) | For $m\ge1$, the graph is connected. |
| [`decimal_mode_negative`](Twist/Decimal.lean#L270) | For $p\ne0$, there exists $k\ne0$ with $M_T(p,k)<0$. |
| [`decimal_negative_direction`](Twist/Decimal.lean#L330) | For $p\ne0$, $Q_p$ has a negative direction. |
| [`decimal_unstable`](Twist/Decimal.lean#L336) | For $p\ne0$, $\neg\mathrm{Stable}(T,p)$. |
| [`decimal_family`](Twist/Decimal.lean#L341) | For $m\ge1$, the graph is connected, every vertex has degree $4m$, and no nonzero twist is stable. |
| [`decimal_min_bounds`](Twist/Decimal.lean#L347) | For $m\ge1$, $\lceil\log_2(10^m)\rceil\le f(10^m)\le4m$. |
| [`decimal_ratio`](Twist/Decimal.lean#L355) | For $m\ge1$, $f(10^m)/\log_2(10^m)\le4/\log_2 10<2$. |

### Lower limit over all orders

| Declaration | Mathematical meaning |
|---|---|
| [`degreeLogRatio`](Twist/Ternary.lean#L302) | $R(n)=f(n)/\log_2 n$ for $n\ge2$. The definition gives $R(0)=R(1)=0$. |
| [`liminf_degreeLogRatio`](Twist/Ternary.lean#L310) | $\liminf_{n\to\infty}R(n)\le2/\log_2 3<2$. |
| [`liminf_degreeLogRatio_decimal`](Twist/Decimal.lean#L375) | $\liminf_{n\to\infty}R(n)\le4/\log_2 10<2/\log_2 3$. |



## Attainment and the original TSS condition

**Proved in Lean.** Use $n>0$, the notation above, and the original field $F$ and energy. Write $S$ for the actual neighbors of zero. The decidability instance [`instDecidableRelZModAdjCirculant`](Twist/Model.lean#L20) is also in this round's explicit audit.

| Declaration | Mathematical meaning |
|---|---|
| [`sum_cos_twist`](Twist/Minimum.lean#L9) | For $p\ne0$ the sum over vertices of $\cos(\theta^{(p)}_u)$ vanishes. |
| [`complete_mode_negative`](Twist/Minimum.lean#L39) | For $T=\mathbb Z/n$ and $p\ne0$, $M_T(p,p)<0$. The graph is complete because loops are dropped. |
| [`noStableDegrees_nonempty`](Twist/Minimum.lean#L54) | For every $n>0$ a connected graph without a stable nonzero twist exists, witnessed by the complete graph. |
| [`minNoStableDegree_spec`](Twist/Minimum.lean#L67) | For every $n>0$, $f(n)$ is attained and $f(n)\ge\lceil\log_2 n\rceil$. |
| [`sum_sin_twist`](Twist/Correspondence.lean#L9) | For every $k$ the sine sum over vertices vanishes. |
| [`jacobianMode`](Twist/Correspondence.lean#L20) | $J_T(p,k)=\sum_{a\in S}\cos(\theta^{(p)}_a)(-1+\cos(\theta^{(k)}_a))$, as in TSS Eq. (5). |
| [`jacobianMode_eq`](Twist/Correspondence.lean#L24) | $J_T(p,k)=-M_T(p,k)$ identically. |
| [`stable_jacobianMode_neg`](Twist/Correspondence.lean#L30) | If `Stable T p`, then $J_T(p,k)<0$ for all $k\ne0$. No connectivity assumption is needed here. |
| [`tss_finite`](Twist/Correspondence.lean#L47) | If the graph is connected and $\delta<\log_2 n$, there is $p\ne0$ with $F(\theta^{(p)})=0$, `Stable T p` and $J_T(p,k)<0$ for every $k\ne0$. |
| [`tss_asymptotic`](Twist/Correspondence.lean#L56) | For arbitrary positive orders $N_j\to\infty$ and jump sets $T_j$, eventual connectivity and $\delta_j=o(\log_2 N_j)$ imply that the preceding conclusion holds for every sufficiently large $j$. The witness may depend on $j$. |
| [`circulant_of_translation`](Twist/Original.lean#L10) | Every simple graph on $\mathbb Z/n$ with decidable adjacency invariant under all simultaneous translations equals `circulant` of its actual neighbors of zero. |
| [`stable_neg`](Twist/Original.lean#L20) | If $p$ is stable, then $-p$ is stable. |
| [`tss_half_range`](Twist/Original.lean#L31) | Under the same finite hypotheses as `tss_finite` choose the witness with $1\le[p]\le\lfloor n/2\rfloor$. It also satisfies $\langle x,DF(\theta^{(p)})x\rangle<0$ for every nonzero real $x$ of sum zero. |

The sign result and the derivative result are proved separately and appear together in the last statement. The proof does not require the converse Fourier criterion, a formal diagonalization of every circulant, or a nonlinear ODE theorem. The distinction between this linear conclusion and the separate conjecture on global synchronization is essential.

## Additional first-round lemmas used in the verification

**Proved in Lean.** These entries complete the named public inventory alongside the model guide.

| Declaration | Mathematical meaning |
|---|---|
| [periodic_sub](Twist/Model.lean#L53) | For any $2\pi$-periodic function, evaluating it on an angle difference gives the same value as evaluating on the angle of the residue difference. |
| [cos_diff](Twist/Model.lean#L73), [sin_diff](Twist/Model.lean#L78) | The cosine and sine of a twist phase difference at $u,v$ are those of the twist at $u-v$. |
| [cos_neg_jump](Twist/Model.lean#L83) | Reversing a jump preserves the cosine. |
| [edge_variation](Twist/Stability.lean#L11) | On a finite connected graph every nonzero real zero-sum vector varies across some edge. |
| [quarter_bound](Twist/Stability.lean#L44) | For naturals $a,b$, equality of $\lfloor4a/n\rfloor$ and $\lfloor4b/n\rfloor$ implies $4a<4b+n$. |
| [cos_pos_of_box](Twist/Stability.lean#L53) | If $[ja]$ and $[ka]$ have equal quarter indices, the $(j-k)$ twist has positive cosine on jump $a$. |
| [degree_bound](Twist/Main.lean#L30) | The degree is at most twice the cardinality of the input jump set. |
| [pow_two_lt_of_lt_logb](Twist/Degree.lean#L80), [pow_two_lt_of_lt_logb_sub_one](Twist/Degree.lean#L86) | For natural $d$, either $d<\log_2 n$ or the stronger $d<\log_2 n-1$ implies $2^d<n$. |
| [connected_of_one](Twist/Checks.lean#L6) | When $1\ne0$ in $\mathbb Z/n$, the presence of jump one ensures connectivity. |


# Round 3. Quantitative bounds and spectral characterization

**Proved in Lean.** All declarations below use the same graph, degree, energy and strict stability definitions as above. The new end results are `liminf_degreeLogRatio_block101`, `all_order_min_bounds`, `limsup_degreeLogRatio`, `additive_lower`, `additive_lower_explicit` and `degreeLogGap_tendsto`. In particular, the last theorem is unconditional. The intermediate interfaces `ModeData` and `GapEstimate` are both discharged in [Additive.lean](Twist/Additive.lean).

**Scope.** The certified lower estimate is asymptotic and ineffective for practical sizes. Its explicit threshold is $\ln d\ge20000$, with $d=\lceil\delta/2\rceil$. The exact limiting coefficients remain open.

## A binary progression at every order

**Proved in Lean.** All declarations below are in the `Twist` namespace. Put $L=\lceil\log_2 n\rceil$ and $T_n=\{2^i\bmod n:0\le i<L\}$. The simple graph uses both orientations of each jump and counts a repeated pair or a self-inverse jump only once. For the finite theorems take $n\ge2$ and, where a twist occurs, $p\in\mathbb Z/n$ with $p\ne0$.

| Declaration | Mathematical meaning |
|---|---|
| [`binaryPrefix`](Twist/Global.lean#L17) | For natural $n,m$, the finite image of $0\le i<m$ under $i\mapsto 2^i$ in `ZMod n`. |
| [`binaryJumps`](Twist/Global.lean#L240) | The prefix of length $L$, namely $T_n$. |
| [`binary_mode_negative`](Twist/Global.lean#L248) | The transverse energy mode is strictly negative at $k=p$, so $M_{T_n}(p,p)<0$. |
| [`binary_negative_direction`](Twist/Global.lean#L275) | There exists a nonzero real vector $x$ with $\sum_u x_u=0$ and negative Hessian quadratic form at the $p$-twist. |
| [`binary_family`](Twist/Global.lean#L282) | The graph is connected, has degree at most $2L$ at each vertex, and has no strictly stable nonzero twist. |
| [`all_order_min_bounds`](Twist/Global.lean#L303) | The minimum degree among connected simple circulants with no strictly stable nonzero twist satisfies $L\le f(n)\le 2L$. |
| [`limsup_degreeLogRatio`](Twist/Global.lean#L331) | Over all natural orders tending to infinity, $\limsup_{n\to\infty}f(n)/\log_2 n\le2$. |

The mode and direction statements are stronger than failure of strict stability. They concern the specified twists and make no claim about other equilibria or global convergence.

## The base-101 upper bound

**Proved in Lean.** In namespace `Twist` let $m\in\mathbb N$, $n=101^m$ and $C(r)=\cos(2\pi r/101)$. The mode sum and the Hessian sign are as in the dyadic family.

| Declaration | Mathematical meaning |
|---|---|
| [`level101`](Twist/Base101Graph.lean#L14) | $L_i=101^i3^{m-1-i}$ for $i<m$, using truncated natural subtraction in general. |
| [`digits101`](Twist/Base101Graph.lean#L16) | The set $A=\{1,3,10,30\}$. |
| [`block101`](Twist/Base101Graph.lean#L18) | $T=\{cL_i\bmod n:c\in A,\ 0\le i<m\}$. |
| [`block101_degree`](Twist/Base101Graph.lean#L123) | Every vertex has degree $8m$. |
| [`unit_three101`](Twist/Base101Graph.lean#L132) | Three is a unit modulo $n$. |
| [`block101_connected`](Twist/Base101Graph.lean#L136) | For $m\ge1$ the graph is connected. |
| [`block101_sum`](Twist/Base101Graph.lean#L163) | For even real-valued $F$ on $\mathbb Z/n$, the sum over signed jumps equals $2\sum_{i<m}\sum_{c\in A}F(cL_i)$. |
| [`digit101`](Twist/Base101Trig.lean#L12) | $s(t)=\min(r,101-r)$ for $r=3t\bmod101$. |
| [`leading101`](Twist/Base101Trig.lean#L14) | $g(r)=C(r)(1-C(r))$. |
| [`leading101_bound`](Twist/Base101Trig.lean#L656) | For $1\le t\le50$, $\sum_{c\in A}g(ct)<-2(s(t)/101)^2$. |
| [`block101_mode_negative`](Twist/Base101.lean#L240) | For $p\ne0$ some $k\ne0$ has $M_T(p,k)<0$. |
| [`block101_negative_direction`](Twist/Base101.lean#L285) | For $p\ne0$ there is a real $x\ne0$ with $\sum_u x_u=0$ and $Q_p(x)<0$. |
| [`block101_unstable`](Twist/Base101.lean#L291) | For $p\ne0$, $\neg\mathrm{Stable}(T,p)$. |
| [`block101_family`](Twist/Base101.lean#L296) | For $m\ge1$ the graph is connected of degree $8m$ with no stable nonzero twist. |
| [`block101_min_bounds`](Twist/Base101.lean#L302) | For $m\ge1$, $\lceil\log_2 n\rceil\le f(n)\le8m$. |
| [`block101_ratio`](Twist/Base101.lean#L310) | For $m\ge1$, $f(n)/\log_2 n\le8/\log_2 101<2$. |
| [`liminf_degreeLogRatio_block101`](Twist/Base101.lean#L330) | $\liminf_{N\to\infty} f(N)/\log_2 N\le8/\log_2 101<4/\log_2 10$. |

## Lower bound through weighted sampling

**Proved in Lean.** The ten modules from [LowerDefs.lean](Twist/LowerDefs.lean) to [LowerAsymptotic.lean](Twist/LowerAsymptotic.lean) give a finite theorem about homomorphisms and weighted mode constraints. The declarations lie in `Twist.Lower`. The theorem applies to arbitrary finite abelian sampling groups $P$, with $\phi_i:P\to\mathbb Z/n$ additive and $n>0$. Coordinate dependence is unrestricted. The mode family enters through explicit, separately checkable hypotheses.

Let $s$ be the finite coordinate set, $d=|s|$, $A$ the finite mode set, $J_k\subseteq s$ a nonempty set of size $j$ for mode $k$, and $w_{ki}\ge0$ its weights on $s$. The inputs in [ModeData](Twist/LowerUnion.lean#L10) require $w_{ki}\ge1/4$ on $J_k$. Modes are partitioned into low and high classes. For each $j\ge1$, the low class of that size contains at most $4\cdot25^j$ modes in total, the high class at most $2\cdot4^j\binom dj$. Each high mode has a coordinate outside $J_k$ with $w_{ki}\ge1/(8\cdot25^j)$.

Define
$$
C=\frac{\ln d}{10000},\quad\varepsilon=\frac Cd,\quad t=\frac14+\varepsilon,\quad
R=\frac{10240C^2}{d},\quad a_i(p)=\left(1-\frac{\|\phi_i(p)/n\|_{\mathbb R/\mathbb Z}}t\right)_+,\quad
W(p)=\prod_{i\in s}a_i(p).
$$
For $d>0$, $C\ge2$ and $|P|\ge4^d e^{-3C}$, [exists_good](Twist/LowerAsymptotic.lean#L62) gives a nonzero $p\in P$ with $W(p)>0$,
$$
|\{i\in s:a_i(p)\le40\varepsilon\}|\le640C
\quad\text{and}\quad
\sum_{i\in s} w_{ki} a_i(p)>R\ \ \text{for every }k\in A.
$$

### Finite proof

A translation kernel $f:P\to\mathbb R$ is positive here if $\sum_{x,y}f(x-y)c(x)c(y)\ge0$ for all real $c$. Its sum is nonnegative by taking $c\equiv1$. For any additive $\phi:P\to X$ and real function $u$ on a finite abelian group $X$, multiplication by $p\mapsto\sum_z u(z+\phi(p))u(z)$ preserves kernel positivity. Indeed the new form is the sum over $z$ of the original forms with coefficients $c(x)u(z+\phi(x))$.

For $X=\mathbb Z/n$ let $U_L$ be the indicator of the first $L$ residues, $D(z)=\min(z.\mathrm{val},n-z.\mathrm{val})$, and $K_L$ the autocorrelation of $U_L-L/n$. For $2L\le n+1$, the overlap formula gives $K_L(z)=(L-D(z))_+-L^2/n$. Set $b=nt$, $r=\lfloor b\rfloor$, $\alpha=b-r$. For $0<t<1/2$, interpolation is exact since $D(z)$ is an integer,
$$
b\big[(1-D(z)/b)_+-t\big]=(1-\alpha)K_r(z)+\alpha K_{r+1}(z)+\frac{\alpha(1-\alpha)}{n}.
$$
Thus both multiplication by $a_i-t$ and multiplication by $a_i$ preserve kernel positivity. Every added factor retains at least a fraction $t$ of total mass. Write $S=\sum_pW(p)$. Starting from the constant kernel gives $S\ge|P|t^d$. Deleting the factors of any $I\subseteq s$ gives, for $u\ge0$ and $t\ge1/4$,
$$
\sum_{p:\prod_{i\in I}a_i(p)\le u} W(p)
\ \le\ u\sum_p\prod_{i\in s\setminus I}a_i(p)
\ \le\ u4^{|I|}S.
$$
This finite argument handles arbitrary real radii and needs no limit over finer cyclic grids.

For singleton $I$, summing at $u=40\varepsilon$ bounds the weighted mean count by $160C$. The mass exceeding $640C$ is at most $S/4$. On a fixed budget failure $\sum_i w_{ki}a_i(p)\le R$, the arithmetic–geometric mean inequality gives $\prod_{i\in J_k} a_i(p)\le(4R/j)^j$. The extra factor for a high mode is at most $8R25^j$. Deletion and the count assumptions bound the total mass of failures divided by $S$ by
$$
\sum_{j=1}^{d}4(400R/j)^j+
\sum_{j=1}^{d}64R\binom dj(1600R/j)^j
\le 1600R e^X+64R e^{2X}
\le \frac14,\qquad X=4100C.
$$
Here $400R\le X$, $1600Rd\le X^2$, and the second sum uses $\binom dj\le d^j/j!$ and $j!\le j^j$. The last inequality follows from $d=e^{10000C}$ and $e^{1800C}\ge(1800C)^3/6$. Finally $\varepsilon\le1/10000$ gives $\ln(1+4\varepsilon)\ge15\varepsilon/4$, so $S\ge e^{3C/4}\ge3$. The origin has unit mass. Excluding it and both types of failure leaves positive mass.

### Public declarations

**LowerDefs.lean**

- [`rho`](Twist/LowerDefs.lean#L12) — Distance of a residue to zero in turns.
- [`tent`](Twist/LowerDefs.lean#L15) — Triangular factor of radius $t$.
- [`weight`](Twist/LowerDefs.lean#L18) — The product $W$ over selected coordinates.

**LowerKernel.lean**

- [`PosKernel`](Twist/LowerKernel.lean#L19) — Translation kernel with nonnegative quadratic form on all real vectors.
- [`corr`](Twist/LowerKernel.lean#L23) — Counting-measure autocorrelation on a finite abelian group.
- [`corr_neg`](Twist/LowerKernel.lean#L25) — Autocorrelation is even.
- [`posKernel_one`](Twist/LowerKernel.lean#L32) — The constant kernel 1 is positive.
- [`PosKernel.add`](Twist/LowerKernel.lean#L37) — A sum of two positive kernels is positive.
- [`PosKernel.scale`](Twist/LowerKernel.lean#L43) — Nonnegative scaling preserves positivity.
- [`PosKernel.mul_corr`](Twist/LowerKernel.lean#L49) — Multiplication by a homomorphic pullback of any autocorrelation preserves positivity.
- [`PosKernel.sum_nonneg`](Twist/LowerKernel.lean#L70) — A positive kernel has nonnegative sum.

**LowerInterval.lean**

- [`window`](Twist/LowerInterval.lean#L18) — Indicator of residues of value below $L$.
- [`window_sum`](Twist/LowerInterval.lean#L20) — Its sum is $L$ for $L\le n$.
- [`window_corr`](Twist/LowerInterval.lean#L49) — Overlap equals $(L-D(z))_+$ for $2L\le n+1$.
- [`centered_window_corr`](Twist/LowerInterval.lean#L57) — Centering at $L/n$ reduces the autocorrelation by $L^2/n$ for $L\le n$.
- [`tent_interp`](Twist/LowerInterval.lean#L92) — Exact interpolation of raw overlaps at adjacent integer lengths for $0<t<1/2$.

**LowerMass.lean**

- [`PosKernel.mul_tent_sub`](Twist/LowerMass.lean#L25) — For $0<t<1/2$, the multiplier $a_i-t$ preserves kernel positivity.
- [`PosKernel.mul_tent`](Twist/LowerMass.lean#L52) — Under the same radius condition $a_i$ preserves kernel positivity.
- [`PosKernel.mass_mul_tent`](Twist/LowerMass.lean#L60) — A positive kernel retains at least fraction $t$ of its mass after one multiplication.
- [`weight_kernel`](Twist/LowerMass.lean#L70) — For the same radii the product $W$ is a positive kernel.
- [`mass_extend`](Twist/LowerMass.lean#L83) — Adding a disjoint set $I$ retains at least fraction $t^{|I|}$ of the mass.
- [`mass_lower`](Twist/LowerMass.lean#L96) — For $0<t<1/2$ one has $S\ge |P|t^d$.

**LowerProbability.lean**

- [`weight_nonneg`](Twist/LowerProbability.lean#L16) — Every weight $W(p)$ is nonnegative.
- [`weight_zero`](Twist/LowerProbability.lean#L20) — The origin has weight 1.
- [`rho_lt_of_weight_pos`](Twist/LowerProbability.lean#L24) — For $t>0$ and $W(p)>0$ every selected distance is strictly below $t$.
- [`tent_on_support`](Twist/LowerProbability.lean#L32) — At such a point $t a_i(p)$ equals $t$ minus the distance.
- [`mass_pos`](Twist/LowerProbability.lean#L39) — Total mass is positive for $0<t<1/2$.
- [`mass_small`](Twist/LowerProbability.lean#L46) — For $1/4\le t<1/2$, $u\ge0$, and $I\subseteq s$, the product tail has mass at most $4^{|I|}uS$.
- [`smallCount`](Twist/LowerProbability.lean#L70) — Number of selected factors at most $u$.
- [`smallCount_sum`](Twist/LowerProbability.lean#L73) — Under these $t,u$ conditions the weighted count sum is at most $4duS$.
- [`smallCount_markov`](Twist/LowerProbability.lean#L91) — Any real cutoff times the mass above it is at most $4duS$.
- [`mass_many_small`](Twist/LowerProbability.lean#L104) — For $C=\varepsilon d>0$, $\varepsilon\ge0$, the count at $40\varepsilon$ exceeds $640C$ on mass at most $S/4$.

**LowerSupport.lean**

- [`budget`](Twist/LowerSupport.lean#L12) — Weighted sum of factors for a given mode.
- [`badMass`](Twist/LowerSupport.lean#L16) — Mass of points with budget at most $R$.
- [`lowCost`](Twist/LowerSupport.lean#L20) — Bound $4^j(4R/j)^j$ on failure probability using $J$.
- [`highCost`](Twist/LowerSupport.lean#L23) — Bound $4^{j+1}(8R25^j)(4R/j)^j$ using the extra coordinate.
- [`weight_le_of_budget`](Twist/LowerSupport.lean#L39) — On failure the product over nonempty $J\subseteq s$ is at most $(4R/j)^j$ for nonnegative weights at least $1/4$ there.
- [`extra_le_of_budget`](Twist/LowerSupport.lean#L56) — On failure, with nonnegative weights, an extra weight at least $1/(8\cdot25^j)$ forces its factor to be at most $8R25^j$.
- [`badMass_low`](Twist/LowerSupport.lean#L77) — For $1/4\le t<1/2$, $R\ge0$ and the lower bounds on $J$, failure mass is at most lowCost times $S$.
- [`badMass_high`](Twist/LowerSupport.lean#L84) — With the extra coordinate outside $J$ the analogous highCost bound holds.

**LowerSeries.lean**

- [`low_series`](Twist/LowerSeries.lean#L66) — For $R\ge0$ and $400R\le X$ the aggregate low costs up to $d$ are at most $1600R e^X$.
- [`high_series`](Twist/LowerSeries.lean#L74) — For $R,X\ge0$ and $1600Rd\le X^2$ the aggregate high costs are at most $64Re^{2X}$.

**LowerUnion.lean**

- [`ModeData`](Twist/LowerUnion.lean#L10) — The seven assumptions on supports, weights and multiplicities stated above.
- [`badMass_sum`](Twist/LowerUnion.lean#L56) — Under ModeData, the radius and series conditions, and $1664Re^{2X}\le1/4$, summed failure mass is at most $S/4$.

**LowerChoice.lean**

- [`exists_good_of_estimates`](Twist/LowerChoice.lean#L45) — The good sample follows with the preceding inputs, $|P|t^d\ge3$, $C=\varepsilon d>0$ and $\varepsilon\ge0$.

**LowerAsymptotic.lean**

- [`epsilon_le`](Twist/LowerAsymptotic.lean#L14) — For $d>0$ and the displayed $C,\varepsilon$, one has $\varepsilon\le1/10000$.
- [`scaled_failure_bound`](Twist/LowerAsymptotic.lean#L21) — For the displayed $d,C,R$ with $d>0$ and $C\ge2$, one has $1664R e^{8200C}\le1/4$.
- [`mass_estimate`](Twist/LowerAsymptotic.lean#L43) — If $C=\varepsilon d\ge2$, $0\le\varepsilon\le1/10000$, $t=1/4+\varepsilon$ and $N\ge4^d e^{-3C}$, then $Nt^d\ge3$.
- [`exists_good`](Twist/LowerAsymptotic.lean#L62) — Good sample theorem with the explicit parameters and group size condition stated above.

### Verification and scope

The [audit](Audit.lean) includes all public declarations and the seven fields of `ModeData`. The [full scan](ci/All.lean) also checks private helpers.

The sampling theorem assumes ModeData. Deriving that record for the chosen jump representatives, relating a budget bound to a nonpositive Hessian mode, using Fourier completeness, and translating the group size inequality to a statement about the minimum degree are separate tasks outside these ten modules, completed in the cyclic application below. The generality in $P$ does not by itself transfer a cyclic mode count to arbitrary abelian graphs. No multiplicative improvement to the degree lower bound follows from the sampling step alone.

The audited record projections are [`ModeData.subset`](Twist/LowerUnion.lean#L12), [`ModeData.nonempty`](Twist/LowerUnion.lean#L13), [`ModeData.nonneg`](Twist/LowerUnion.lean#L14), [`ModeData.big`](Twist/LowerUnion.lean#L15), [`ModeData.extra`](Twist/LowerUnion.lean#L16), [`ModeData.low_count`](Twist/LowerUnion.lean#L17), [`ModeData.high_count`](Twist/LowerUnion.lean#L19).

## From the finite estimate to divergence of the gap

**Proved in Lean as implications.** In [GapLimit.lean](Twist/GapLimit.lean), the four theorems take the finite estimate `h : GapEstimate` explicitly. The proof of the premise appears in `verified_gap_estimate` below. Write $\delta=\deg(0)$, $d=\lceil\delta/2\rceil$ and $C=\ln d/10000$.

| Declaration in namespace `Twist` | Mathematical meaning |
|---|---|
| [`GapEstimate`](Twist/GapLimit.lean#L9) | The proposition that for every connected circulant of order $n\ge1$ with no stable nonzero twist and $C\ge2$, one has $n<4^d\exp(-3C)$. |
| [`gap_bound`](Twist/GapLimit.lean#L17) | Under `h` and the same graph and size conditions, $n<2^\delta\exp(-2C)$. The exponent saving absorbs a possible odd-degree factor of two. |
| [`degreeLogGap`](Twist/GapLimit.lean#L39) | $G(n)=f(n)-\log_2 n$ for $n\ge1$, extended by $G(0)=0$. |
| [`gap_explicit`](Twist/GapLimit.lean#L46) | Under `h`, if $n\ge1$ and $\log_2 n\ge2\exp(20000)$, then $G(n)>\ln((\log_2 n)/2)/(5000\ln 2)$. |
| [`gap_bound_rpow`](Twist/GapLimit.lean#L84) | Under `h` and the conditions of `gap_bound`, $n<2^\delta d^{-2/10000}$. |
| [`gap_tendsto`](Twist/GapLimit.lean#L97) | Under `h`, $G(n)\to+\infty$ as $n\to\infty$ through the naturals. |

## Real Fourier coefficients and cyclic packing

**Proved in Lean.** All $n>0$ are allowed. Write $S$ for the signed neighbors, $Q_p$ for the energy Hessian, $M(p,k)$ for `modeSum` and $e_k(u)=\exp(2\pi iku/n)$. The first four declarations are in `Twist`.

| Declaration | Mathematical meaning |
|---|---|
| [`powerAt`](Twist/Fourier.lean#L9) | $P_x(k)=\lvert\sum_u x_u e_k(u)\rvert^2$, defined using real cosine and sine sums. |
| [`sum_powerAt`](Twist/Fourier.lean#L23) | $\sum_k P_x(k)=n\sum_u x_u^2$ for every real $x$. |
| [`form_spectral`](Twist/Fourier.lean#L91) | $nQ_p(x)=\sum_k M(p,k)P_x(k)$ for every real $x$. |
| [`stable_iff_modes`](Twist/Fourier.lean#L105) | Strict stability is equivalent to $M(p,k)>0$ for every nonzero $k$, with no connectivity hypothesis. |

### Circular distance and the spectral inequality

The following entries are in `Twist.Lower`. Write $\rho(y)$ for distance from $[y]/n$ to the nearest integer in turns and $a_t(y)=(1-\rho(y)/t)_+$. For the kernel comparison take $\epsilon>0,\ t=1/4+\epsilon$.

| Declaration | Mathematical meaning |
|---|---|
| [`rho_nn`](Twist/Budget.lean#L12), [`rho_half`](Twist/Budget.lean#L14) | The circular distance lies between zero and one half. |
| [`cos_rho`](Twist/Budget.lean#L20) | $\cos(2\pi\rho(y))=\cos(\mathrm{angle}(y))$. |
| [`tent_le_cos`](Twist/Budget.lean#L30) | Where $a_t(y)>0$, one has $a_t(y)\le \cos(\mathrm{angle}(y))+(32/5)\epsilon$. |
| [`chord_lower`](Twist/Budget.lean#L60) | $8\rho(y)^2\le1-\cos(\mathrm{angle}(y))$. |
| [`budget_of_mode`](Twist/Budget.lean#L71) | For $d$ coordinates $f_i$, $C=\epsilon d$, every kernel factor positive, at most $640C$ factors at most $40\epsilon$, and $0\le w_i\le2$, a nonpositive cosine sum $\sum_iw_i\cos(\mathrm{angle}(f_i))$ implies $\sum_iw_i a_t(f_i)\le10240C^2/d$. |

### Separated frequencies

| Declaration | Mathematical meaning |
|---|---|
| [`Separated`](Twist/ModePacking.lean#L8) | For every nonzero $k$ some $a\in s$ satisfies $\rho(ka)\ge1/4$. |
| [`bigSet`](Twist/ModePacking.lean#L11) | $J_k=\{a\in s:\rho(ka)\ge1/8\}$. |
| [`shortOrder`](Twist/ModePacking.lean#L14) | Some positive integer at most $5^{\#J_k}$ kills $k$. |
| [`rho_neg`](Twist/ModePacking.lean#L17) | Negation preserves the circular distance. |
| [`pack_support`](Twist/ModePacking.lean#L70) | Under separation, at most $4^{\#J}$ modes have prescribed support $J$. |
| [`count_support`](Twist/ModePacking.lean#L89) | Under separation any set of modes with support size $j$ has size at most $2\cdot4^j\binom{\#s}j$. |
| [`extra_coordinate`](Twist/ModePacking.lean#L126) | Under separation a mode failing `shortOrder` has some $a\in s\setminus J_k$ with $5^{\#J_k}\rho(ka)\ge1/4$. |
| [`count_short`](Twist/ModePacking.lean#L169) | Among all supports of size $j$, at most $4\cdot25^j$ indices satisfy `shortOrder`. |

### Involutions and assembly

| Declaration | Mathematical meaning |
|---|---|
| [`reps`](Twist/Paired.lean#L8) | Select $a\in S$ with $[a]\le[-a]$, including the antipode once when present. |
| [`modeWeight`](Twist/Paired.lean#L12) | $w_k(a)=1-\cos(2\pi ka/n)$, divided by two when $a=-a$. |
| [`reps_degree`](Twist/Paired.lean#L49) | $\delta\le2\#\mathrm{reps}\le\delta+1$. Thus $d=\lceil\delta/2\rceil$. |
| [`half_mode`](Twist/Paired.lean#L80) | $M(p,k)=2\sum_{a\in\mathrm{reps}}w_k(a)\cos(2\pi pa/n)$. |
| [`reps_separated`](Twist/Paired.lean#L87) | Connectivity and absence of stable nonzero twists imply separation of the representatives. |
| [`modeWeight_bounds`](Twist/Paired.lean#L110) | $0\le w_k(a)\le2$. |
| [`modeWeight_big`](Twist/Paired.lean#L116) | Distance at least $1/8$ implies $w_k(a)\ge1/4$. |
| [`modeWeight_extra`](Twist/Paired.lean#L139) | If $5^j\rho(ka)\ge1/4$ then $w_k(a)\ge1/(8\cdot25^j)$. |
| [`stable_of_large_mass`](Twist/Additive.lean#L33) | With separated representatives, $d>0$, $C=\ln d/10000\ge2$ and $n\ge4^d e^{-3C}$, a nonzero strictly stable twist exists. The private `cyclic_data` record discharges the mode hypotheses. |

### Unconditional conclusion in namespace Twist

| Declaration | Mathematical meaning |
|---|---|
| [`verified_gap_estimate`](Twist/Additive.lean#L66) | Proves `GapEstimate` without extra hypotheses. The finite result gives $n<4^d d^{-3/10000}$ for a connected circulant without stable nonzero twist and $\ln d\ge20000$. |
| [`additive_lower`](Twist/Additive.lean#L79) | Under the same graph and size conditions $n<2^\delta d^{-2/10000}$. |
| [`additive_lower_explicit`](Twist/Additive.lean#L86) | If $\log_2 n\ge2\exp(20000)$, then $f(n)-\log_2 n>\log_2((\log_2 n)/2)/5000$. |
| [`degreeLogGap_tendsto`](Twist/Additive.lean#L91) | $f(n)-\log_2 n\to+\infty$ as $n\to\infty$. No premise on `GapEstimate` or graph families remains. |

# Round 4. Finite certificates and exact character thresholds

**Proved in Lean.** Write $x=\log_2 n$. The main cyclic result is [`Twist.Cert.new_bound`](Twist/Certificate1019.lean) together with the cofinal finite reduction [`Twist.Gadget.tail_inf`](Twist/GadgetTail.lean). The upper bound is $12/\log_2 1019$. The exact limiting constants and equality between the certificate infimum and the lower limit are **not done**. On elementary abelian groups the sharp degrees at primes 2, 3, 5 are $k,2k,4k$.


## Compatible finite certificates and the limiting infimum

**Proved in Lean.** In `Twist.Gadget`, $c_*=\liminf f(n)/\log_2 n$. Write $g$ for the certificate cost here only. It can differ from the minimum under a strict negative-mode requirement alone. The certificates exclude self-inverse jumps. The dyadic construction has its separate theorem `Twist.dyadic_family`.

| Declaration | Meaning |
|---|---|
| [`wave`](Twist/Gadget.lean#L8) | $C_b(x)=\cos(2\pi x/b)$. |
| [`score`](Twist/Gadget.lean#L10) | One orientation per pair in $F_b(J;p,k)=\sum_{a\in J}C_b(ap)(1-C_b(ak))$. |
| [`moment`](Twist/Gadget.lean#L13) | $E(J)=\sum_{a\in J} a^2$. |
| [`Robust`](Twist/Gadget.lean#L17) | A finite certificate with multiplier $r\in J$, common budget $B$, room and test below. |
| [`Robust.base`](Twist/Gadget.lean#L18) | $b>1$. |
| [`Robust.budget`](Twist/Gadget.lean#L19) | $B>0$. |
| [`Robust.unit`](Twist/Gadget.lean#L20) | $\gcd(r,b)=1$. |
| [`Robust.pivot`](Twist/Gadget.lean#L21) | $r\in J$. |
| [`Robust.small`](Twist/Gadget.lean#L22) | $0<2a<b$ for every $a\in J$. |
| [`Robust.room`](Twist/Gadget.lean#L23) | $20E(J)+Br^2\le Bb^2$. |
| [`Robust.test`](Twist/Gadget.lean#L24) | For each natural $p$ with $b\nmid p$ choose natural $k,s$ with $rk\equiv s\bmod b$ and $F_b(J;p,k)+B(s/b)^2<0$. Periodicity and monotonicity in $s$ reduce the test to residues. |
| [`wave_cast`](Twist/Gadget.lean#L29) | Agreement with the cosine of `angle` on residues. |
| [`wave_congr`](Twist/Gadget.lean#L41) | The wave depends only on the residue modulo $b$. |
| [`score_congr`](Twist/Gadget.lean#L46) | The score depends only on the two residues. |
| [`score_le`](Twist/Gadget.lean#L52) | $F_b(J;p,k)\le20E(J)(k/b)^2$. |
| [`join`](Twist/Gadget.lean#L70) | For lower base $b$ and upper multiplier $u$, the new jumps are $uJ\cup bK$. |
| [`card_join`](Twist/Gadget.lean#L87) | The cardinalities add when $\gcd(u,b)=1$. |
| [`moment_join`](Twist/Gadget.lean#L93) | The moment becomes $u^2E(J)+b^2E(K)$ under the same hypothesis. |
| [`score_join`](Twist/Gadget.lean#L111) | The score at $bc$ splits into $F_{bc}(J;up,uk)+F_c(K;p,k)$. |
| [`compose`](Twist/Gadget.lean#L190) | Certificates at $(b,r,J)$ and $(c,u,K)$ with common $B$ and $\gcd(u,b)=\gcd(r,c)=1$ yield one for $(bc,ru,uJ\cup bK)$. |
| [`jumps`](Twist/GadgetGraph.lean#L8) | Image of $J$ modulo $b$. |
| [`degree`](Twist/GadgetGraph.lean#L51) | The resulting graph has degree $2\#J$ everywhere. |
| [`connected`](Twist/GadgetGraph.lean#L57) | The pivot is a unit and generates the graph. |
| [`mode_eq`](Twist/GadgetGraph.lean#L79) | The signed energy mode sum equals $2F_b(J;p,k)$. |
| [`negative`](Twist/GadgetGraph.lean#L88) | Each nonzero twist has a strictly negative nonzero mode. |
| [`minimum_le`](Twist/GadgetGraph.lean#L103) | $f(b)\le2\#J$. |
| [`repeat_block`](Twist/GadgetGraph.lean#L113) | For every $m\ge1$ a certificate at $b^m$ has multiplier $r^m$ and $m\#J$ pairs. |
| [`liminf_le`](Twist/GadgetGraph.lean#L127) | $c_*\le2\#J/\log_2 b$. |
| [`certificate101`](Twist/GadgetExamples.lean#L43) | $b=101,\ J=\{1,3,10,30\},\ r=3,\ B=2$. |
| [`certificate3`](Twist/GadgetExamples.lean#L59) | $b=3,\ J=\{1\},\ r=1,\ B=5/2$. |
| [`certificate10`](Twist/GadgetExamples.lean#L105) | $b=10,\ J=\{1,3\},\ r=1,\ B=200/99$. |
| [`costs`](Twist/GadgetLimit.lean#L8) | Attainable certificate degrees at $b$. |
| [`g`](Twist/GadgetLimit.lean#L10) | Least degree $g(b)$ on bases where `costs b` is nonempty. The totalized value on an empty set is excluded from every ratio. |
| [`ratios`](Twist/GadgetLimit.lean#L12) | All $g(b)/\log_2 b$ at admissible bases. |
| [`gamma`](Twist/GadgetLimit.lean#L14) | Infimum $\gamma$ of those ratios. |
| [`attained`](Twist/GadgetLimit.lean#L16) | Each nonempty set of integer costs contains its infimum. |
| [`subadditive`](Twist/GadgetLimit.lean#L18) | Compatible certificates produce their sum of degrees as a cost at the product base. |
| [`power_le`](Twist/GadgetLimit.lean#L24) | $g(b^m)\le m g(b)$ for admissible $b$ and $m\ge1$. |
| [`lower_one`](Twist/GadgetLimit.lean#L31) | $1\le c_*$. |
| [`cost101`](Twist/GadgetLimit.lean#L55) | 8 is an attainable cost at 101. |
| [`g101`](Twist/GadgetLimit.lean#L58) | $g(101)=8$. |
| [`reduction`](Twist/GadgetLimit.lean#L71) | $1\le c_*\le\gamma\le8/\log_2 101$. |
| [`tail`](Twist/GadgetTail.lean#L7) | Ratios with $b\ge N$ and nonempty costs. |
| [`cofinal`](Twist/GadgetTail.lean#L10) | For each certified ratio there is one no larger on each tail. |
| [`tail_inf`](Twist/GadgetTail.lean#L27) | Every tail has infimum $\gamma$. |

## Starting angle and lower bound at order 1019

- [`seed1019`](Twist/Seed1019.lean#L35) — $\cos(2\pi/1019)$ lies in the closed interval with endpoints $999980990092788/10^{15}$ and $999980990092789/10^{15}$. Use the cubic sine approximation at $\pi/8152$ with Mathlib's proven remainder, then $\cos(2x)=1-2\sin^2 x$ and three more doublings.
- [`packing_cyclic`](Twist/Exact1019.lean#L33) — For any positive order $n$ and any separated set of $d$ residues, $n\lceil n/4\rceil^d\le n^d$. Indeed, adding an independent offset in $[0,\lceil n/4\rceil)$ to each component of $(pa)_a$ cannot cause a collision, since all offset differences have circular distance strictly below a quarter turn.
- [`reps_degree_odd`](Twist/Exact1019.lean#L61) — For odd $n$ the degree at zero is exactly twice the number of representatives. The positive and negative lists are disjoint.
- [`lower1019`](Twist/Exact1019.lean#L90) — The degree of a connected circulant on $1019$ vertices with no strictly stable nonzero twist is at least 12. Separation of the representative set gives the packing inequality, ruling out $d\le5$ since $255^5-1019^4=10343054>0$.

## The 1019 certificate in `Twist.Cert`

**Proved in Lean.** All tests operate on natural numbers. The generator and the discovery search supply witnesses only. The kernel proves their implications for the real spectrum.

| Declaration | Meaning |
|---|---|
| [`D`](Twist/CertTable.lean#L5) | Integer scale $10^{15}$. |
| [`lo`](Twist/CertTable.lean#L7) | Lower endpoints of the shifted cosine table in 51-bit slots. |
| [`hi`](Twist/CertTable.lean#L10) | Upper endpoints in the same units. |
| [`choice`](Twist/CertTable.lean#L13) | A proposed Fourier index for each half-range twist. |
| [`test`](Twist/CertTable.lean#L17) | Checks the two propagation inequalities at index $i$ using integer arithmetic. |
| [`fold`](Twist/CertTable.lean#L24) | Reflects a residue to the interval from zero to 509. |
| [`top`](Twist/CertTable.lean#L26) | Positive terms of the upper estimate for a scaled score summand. |
| [`bot`](Twist/CertTable.lean#L28) | Terms to subtract in the same estimate. |
| [`total`](Twist/CertTable.lean#L30) | Adds the six prescribed summands. |
| [`wins`](Twist/CertTable.lean#L32) | Checks the strict score inequality including the pivot penalty. |
| [`check`](Twist/CertTable.lean#L36) | Finite Boolean conjunction on indices below the stated length. |
| [`extract`](Twist/CertTable.lean#L40) | A successful conjunction implies each individual test. |
| [`steps`](Twist/CertTable.lean#L52) | All 508 interval propagation tests pass in the kernel. |
| [`choices`](Twist/CertTable.lean#L56) | All 509 strict witness tests pass in the kernel. |
| [`Y`](Twist/CertBounds.lean#L8) | The nonnegative shifted cosine $1+\cos(2\pi i/1019)$. |
| [`shift_nn`](Twist/CertBounds.lean#L10) | The shifted cosine is nonnegative. |
| [`Seed`](Twist/CertBounds.lean#L52) | Interval required for the starting cosine. Proved above by `Twist.seed1019`. |
| [`enclosure`](Twist/CertBounds.lean#L55) | From the seed, all 510 shifted cosines belong to their certified intervals. |
| [`term`](Twist/CertBounds.lean#L93) | Contribution of one representative at a twist and a mode. |
| [`bound_term`](Twist/CertBounds.lean#L95) | From the seed, bounds the real term by the checked integer expression. |
| [`digits`](Twist/Certificate1019.lean#L9) | The representatives $\{3,9,10,30,100,303\}$. |
| [`certificate`](Twist/Certificate1019.lean#L56) | These representatives satisfy `Gadget.Robust` with base 1019, pivot 9 and budget 2. The seed has been discharged. |
| [`exact_order`](Twist/Certificate1019.lean#L69) | $f(1019)=g(1019)=12$ for the unrestricted minimum and the certificate minimum. |
| [`powers`](Twist/Certificate1019.lean#L79) | For every positive $m$, $f(1019^m)\le12m$ with a robust block of $6m$ ordinary pairs and pivot $9^m$. |
| [`new_bound`](Twist/Certificate1019.lean#L88) | $1\le c_*\le\gamma\le12/\log_2 1019<8/\log_2 101$. |

## H — Abelian equality and elementary abelian groups

**Proved in Lean.** The declarations below belong to `Twist.Sharp`. The Hamming graph statements use $G=(\mathbb Z/p)^k$, $p\ge1$, $k\ge0$. Nontrivial characters are nonzero additive exponent homomorphisms to $\mathbb Z/m$ with $m>0$, using the existing real lifts and `Twist.CharStable`. The group-order convention is $m=|G|$. In the binary case [hypercube](Twist/SharpBinary.lean#L92) gives sharpness of the strict abelian threshold, and [binary_eigenvalue](Twist/SharpBinary.lean#L58) verifies the energy eigenvalue $-2$. The exact least degrees in [SharpThreshold.lean](Twist/SharpThreshold.lean) are $k,2k,4k$ for $p=2,3,5$ respectively.

**SharpGraph.lean**

- [`Cube`](Twist/SharpGraph.lean#L13) — The group $(\mathbb Z/p)^k$ as $k$-tuples.
- [`axis`](Twist/SharpGraph.lean#L18) — Places a scalar in coordinate $i$, with all other entries zero.
- [`axis_same`](Twist/SharpGraph.lean#L20) — The selected entry is the specified scalar.
- [`axis_ne`](Twist/SharpGraph.lean#L23) — All other entries vanish.
- [`axis_zero`](Twist/SharpGraph.lean#L26) — A zero scalar gives the zero vector.
- [`axis_add`](Twist/SharpGraph.lean#L29) — Addition on one axis is scalar addition.
- [`axis_sub`](Twist/SharpGraph.lean#L36) — Subtraction on one axis is scalar subtraction.
- [`axis_neg`](Twist/SharpGraph.lean#L40) — Negating the scalar negates the axis vector.
- [`sum_axis`](Twist/SharpGraph.lean#L44) — Every vector is the sum of its coordinate vectors.
- [`jumps`](Twist/SharpGraph.lean#L54) — The Hamming graph uses all nonzero shifts on individual coordinates.
- [`mem_jumps`](Twist/SharpGraph.lean#L58) — Membership is equivalent to being a nonzero scalar on one axis.
- [`neg_mem`](Twist/SharpGraph.lean#L62) — The jump set is closed under taking negatives.
- [`ne_zero_of_mem`](Twist/SharpGraph.lean#L66) — Every listed jump is nonzero.
- [`axis_injOn`](Twist/SharpGraph.lean#L71) — Pairs of coordinate and nonzero scalar give distinct jumps.
- [`adj_iff`](Twist/SharpGraph.lean#L85) — Two vertices are adjacent exactly when their difference belongs to the jump set.
- [`neighbors`](Twist/SharpGraph.lean#L91) — The origin has the listed jumps as its full neighborhood.
- [`degree`](Twist/SharpGraph.lean#L96) — The Hamming graph has degree $k(p-1)$ at the origin.
- [`card`](Twist/SharpGraph.lean#L101) — The group has $p^k$ elements.
- [`connected`](Twist/SharpGraph.lean#L105) — The Hamming graph is connected.

**SharpModes.lean**

- [`sum_cos`](Twist/SharpModes.lean#L14) — A nontrivial character on a finite abelian group has zero cosine sum.
- [`line`](Twist/SharpModes.lean#L53) — Restricts a character to a single coordinate.
- [`exists_active`](Twist/SharpModes.lean#L59) — A nontrivial character is nontrivial on at least one coordinate.
- [`neighbor_sum`](Twist/SharpModes.lean#L70) — At any vertex, the sum over neighbors equals the sum over subtracted jumps.
- [`form_sum`](Twist/SharpModes.lean#L84) — Twice the energy form is the sum over jumps of cosine times the total squared difference.

**SharpHamming.lean**

- [`centered`](Twist/SharpHamming.lean#L10) — Subtracts the arithmetic mean of a real function on a finite type.
- [`sum_centered`](Twist/SharpHamming.lean#L13) — On a nonempty finite type this centered function has sum zero.
- [`centered_sub`](Twist/SharpHamming.lean#L18) — Centering preserves all differences.
- [`slice`](Twist/SharpHamming.lean#L24) — Indicator of the coordinate slice $u_i=0$.
- [`slice_pos`](Twist/SharpHamming.lean#L26) — The total mass of this slice is positive.
- [`form_slice`](Twist/SharpHamming.lean#L51) — If the restriction to $i$ is nontrivial, the centered slice has form equal to minus the slice size.
- [`negative_direction`](Twist/SharpHamming.lean#L75) — Every nontrivial character on this graph admits a nonzero mean-zero direction of strictly negative energy curvature.
- [`hamming_no_stable`](Twist/SharpHamming.lean#L87) — No nontrivial character on the Hamming graph satisfies CharStable.

**SharpBinary.lean**

- [`jumps_binary`](Twist/SharpBinary.lean#L8) — For $p=2$ the jumps are precisely the standard basis vectors.
- [`signMode`](Twist/SharpBinary.lean#L20) — The single-coordinate Walsh sign $(-1)^{u_i}$.
- [`signMode_ne_zero`](Twist/SharpBinary.lean#L22) — The Walsh sign is a nonzero real vector.
- [`signMode_flip`](Twist/SharpBinary.lean#L27) — Moving along coordinate $i$ reverses its sign.
- [`signMode_sum`](Twist/SharpBinary.lean#L32) — The sign has zero mean.
- [`binary_eigenvalue`](Twist/SharpBinary.lean#L58) — If $\chi(e_i)\ne0$, the $i$th sign is a pointwise eigenvector of the energy Hessian with eigenvalue $-2$.
- [`binary_active`](Twist/SharpBinary.lean#L79) — Every nontrivial character has some $\chi(e_i)\ne0$.
- [`hypercube`](Twist/SharpBinary.lean#L92) — For every $k$, the graph is connected with degree $k=\log_2|G|$ and order $2^k$. All nontrivial group-order characters are equilibria and fail CharStable.

The polynomial, prime and packing statements assume $p$ prime. In the packing bound $|T|$ counts defining jumps. For odd $p$ one can choose one jump per inverse pair so that $|T|=\delta/2$, where $\delta$ counts all neighbors. The polynomial lower bound instead uses the full signed neighborhood.

**SharpPolynomial.lean**

- [`dot`](Twist/SharpPolynomial.lean#L16) — The additive homomorphism $a\mapsto x\cdot a$ into the prime field.
- [`dot_axis`](Twist/SharpPolynomial.lean#L21) — Pairing with $e_i$ extracts the $i$th coordinate.
- [`dot_nonzero`](Twist/SharpPolynomial.lean#L28) — A nonzero vector induces a nonzero character exponent.
- [`avoids_residues`](Twist/SharpPolynomial.lean#L37) — Given $s$ and forbidden natural residues $B$ all nonzero modulo $p$, if $|s||B|<(p-1)k$ some nonzero $x$ avoids every forbidden value on $s$.

**SharpPrime.lean**

- [`inflate`](Twist/SharpPrime.lean#L11) — For positive $m=pd$, multiplies exponents by $d$ to embed $p$th roots into $m$th roots.
- [`inflate_val`](Twist/SharpPrime.lean#L21) — The inflated representative is $d$ times the original representative.
- [`inflate_injective`](Twist/SharpPrime.lean#L25) — This embedding is injective.
- [`angle_inflate`](Twist/SharpPrime.lean#L32) — It preserves the real angle exactly.
- [`forbidden`](Twist/SharpPrime.lean#L40) — The one-sided forbidden interval $B=\{\lceil p/4\rceil,\ldots,\lfloor p/2\rfloor\}$.
- [`forbidden_card`](Twist/SharpPrime.lean#L42) — Its size is $\lfloor p/2\rfloor+1-\lceil p/4\rceil$.
- [`exists_stable_prime`](Twist/SharpPrime.lean#L84) — For connected Cayley graphs of signed degree $\delta$ with $\delta|B|<(p-1)k$, there is a stable nontrivial character into every exponent target divisible by $p$.
- [`degree_lower`](Twist/SharpPrime.lean#L114) — For a connected graph with no nontrivial stable group-order character, $\delta|B|\ge(p-1)k$.

**SharpPacking.lean**

- [`packing_prime`](Twist/SharpPacking.lean#L21) — If a connected graph with defining jump set $T$ has no stable nontrivial group-order character, then $p^k\lceil p/4\rceil^{|T|}\le p^{|T|}$.

**SharpThreshold.lean**

- [`obstructionDegrees`](Twist/SharpThreshold.lean#L10) — Degrees of connected simple Cayley graphs on $(\mathbb Z/p)^k$ with no strictly stable nontrivial group-order character.
- [`degree_upper`](Twist/SharpThreshold.lean#L14) — The degree $k(p-1)$ belongs to this set for every positive $p$.
- [`prime_interval`](Twist/SharpThreshold.lean#L17) — Every attainable degree obeys the explicit polynomial lower bound for prime $p$.
- [`binary_exact`](Twist/SharpThreshold.lean#L23) — The least degree in this set for $p=2$ is $k$.
- [`ternary_exact`](Twist/SharpThreshold.lean#L28) — The least degree for $p=3$ is $2k$.
- [`quinary_exact`](Twist/SharpThreshold.lean#L35) — The least degree for $p=5$ is $4k$.

For finite abelian $G$, the equality hypotheses used below are that $B$ consists of self-inverse elements, $J\cup B$ generates a connected graph with no stable nontrivial group-order character, and $|G|=4^{|J|}2^{|B|}$. For an ordinary simple Cayley graph at the size threshold, choose $J$ as one representative per inverse pair and $B$ as the involutions. Only the necessary direction of the torsion criterion is formalized.

**SharpEquality.lean**

- [`stable_of_subgraph`](Twist/SharpEquality.lean#L13) — If all edge cosines are nonnegative and a subset of jumps generates a connected graph with strictly positive cosines, then the character satisfies CharStable.
- [`separate_bit`](Twist/SharpEquality.lean#L124) — Each $i\in B$ is detected by a character vanishing on all other members of $B$.
- [`pair_indispensable`](Twist/SharpEquality.lean#L146) — Removing any $i\in J$ from $J\cup B$ in the sense of replacing $J$ by $J\setminus\{i\}$ disconnects the graph.

**SharpGenerators.lean**

- [`independent_mod_two`](Twist/SharpGenerators.lean#L147) — For group order a power of two, connectivity and indispensability of every $i\in J$ imply that distinct subset sums of $J$ stay distinct modulo doubles and differences of subset sums of $B$.

**SharpTorsion.lean**

- [`killed`](Twist/SharpTorsion.lean#L11) — The number of group elements killed by multiplication by $n$.
- [`killed_two`](Twist/SharpTorsion.lean#L59) — For group order a power of two, connectivity and indispensability of the jumps in $J$ imply $|G[2]|\ge2^{|J|}$.
- [`killed_four`](Twist/SharpTorsion.lean#L88) — Under the equality hypotheses, $|G[4]|\ge2^{|J|+|B|}$.
- [`torsion_necessary`](Twist/SharpTorsion.lean#L127) — Under the equality hypotheses, $|G|\le |G[2]|\,|G[4]|$.

# Quantitative lower bound and extremal packings

Here $f(n)$ is the exact minimum in `Twist.minNoStableDegree`. The stability convention requires strict positivity on the mean-zero space. One extra zero mode suffices to reject a twist.

### Square-root lower bound · proved in Lean

Let $x=\log_2 n$ and set
$$
 c=\frac{1}{8192\cdot16\pi\exp(15001)},\qquad \kappa=c\exp(-2^{19}).
$$
In `Twist.RootGap`, `coeff_pos` and `uniformCoeff_pos` give strict positivity.

* `min_no_stable_sqrt` proves $f(n)\ge x+\kappa\sqrt{x}-\log_2 3$ for every integer $n\ge2$.
* `sqrt_lower_explicit` uses $c$ with the larger additive loss $\max(\log_2 3,c\sqrt{2}\exp(2^{19}))$. `sqrt_lower_large` gives loss $\log_2 3$ with $c$ when $x\ge2\exp(2^{20})$.
* `sqrt_gap_eventually` proves that $(f(n)-x)/\sqrt x\ge c/2$ eventually. The totalized function `degreeLogGap` agrees with the actual gap for $n>0$. Convergence of the quotient is not claimed.
* `mass_proved` applies to each connected obstruction on $n>0$ with $d$ representatives, including any antipode, and $\ln d\ge 2^{20}$. It gives $n(1/4+c/\sqrt d)^d\le3/2$. There are no unproved probabilistic or arithmetic hypotheses.

The coefficients are explicit and positive but ineffective at practical sizes. Whether the lower limiting ratio exceeds one remains open.

### Extremal cyclic packings · proved in Lean

Let $A_d=(2\cdot4^d+1)/3$. `Twist.Slice.Fits` requires every two distinct points of a finite set of residues to have distance **strictly greater** than $1/4$ in a jump coordinate. `strict_packing` bounds the size by $A_d$ for $d$ coordinates. `Twist.RootGap.packing_example` gives the matching orbit with powers of four. The bound, example and uniform slice argument are classical, see Polak and Schrijver in [Polak, Chapter 9](https://arxiv.org/pdf/2005.02945#page=127), Propositions 9.3.1–9.3.3 and 9.4.1.

* `Twist.Slice.fits_of_not_four` uses connectedness, no strictly stable nonzero twists and $4\nmid n$. `fits_of_negative` uses a strictly negative energy mode for every nonzero twist, with no restriction on $n$. Quarter equality can occur for an obstruction in general.
* `saturated_stable` at $n=A_d$ and $d\ge5$ gives, for every representative $a$, a nonzero stable twist $p$ with $4pa=1$ whenever the full orbit fits. `saturated_lower` gives $f(A_d)\ge 2d+2$ and `lower683` gives $f(683)\ge12$.
* `robust_strict_packing` gives $3b\le 2\cdot4^d+1$ for every robust gadget with $d$ jumps. `robust_strict_loss` makes this strict for $d\ge5$. This leaves open a uniform lower bound greater than one for the infimum of gadget ratios.
* `Twist.RootGap.Orbit.stable` treats the powers-of-four orbit for every $d\ge3$.

## Additional declarations, proved in Lean

### SqrtProb

- [`Twist.RootGap.modeWeight_quad`](Twist/SqrtProb.lean#L16)
- [`Twist.RootGap.step`](Twist/SqrtProb.lean#L22)
- [`Twist.RootGap.failure_mass`](Twist/SqrtProb.lean#L183)
- [`Twist.RootGap.mass_bound`](Twist/SqrtProb.lean#L231)

### SqrtEndpoint

- [`Twist.RootGap.MassEstimate`](Twist/SqrtEndpoint.lean#L15)
- [`Twist.RootGap.sqrt_large_of_mass`](Twist/SqrtEndpoint.lean#L87)
- [`Twist.RootGap.sqrt_lower_of_mass`](Twist/SqrtEndpoint.lean#L95)
- [`Twist.RootGap.sqrt_eventually_of_mass`](Twist/SqrtEndpoint.lean#L114)
- [`Twist.RootGap.sqrt_ratio_eventually_of_mass`](Twist/SqrtEndpoint.lean#L127)

### SqrtMixGrid

- [`Twist.RootGap.Mixer.bad`](Twist/SqrtMixGrid.lean#L18)
- [`Twist.RootGap.Mixer.bad_le`](Twist/SqrtMixGrid.lean#L21)
- [`Twist.RootGap.Mixer.bad_near`](Twist/SqrtMixGrid.lean#L25)
- [`Twist.RootGap.Mixer.block`](Twist/SqrtMixGrid.lean#L55)

### SqrtMixBlocks

- [`Twist.RootGap.Mixer.aggregate`](Twist/SqrtMixBlocks.lean#L8)
- [`Twist.RootGap.Mixer.radius`](Twist/SqrtMixBlocks.lean#L34)
- [`Twist.RootGap.Mixer.approx`](Twist/SqrtMixBlocks.lean#L37)
- [`Twist.RootGap.Mixer.regular`](Twist/SqrtMixBlocks.lean#L50)
- [`Twist.RootGap.Mixer.rescue`](Twist/SqrtMixBlocks.lean#L85)

### SqrtMixDraw

- [`Twist.RootGap.Mixer.height`](Twist/SqrtMixDraw.lean#L7)
- [`Twist.RootGap.Mixer.height_succ`](Twist/SqrtMixDraw.lean#L9)
- [`Twist.RootGap.Mixer.height_pos`](Twist/SqrtMixDraw.lean#L15)
- [`Twist.RootGap.Mixer.draw`](Twist/SqrtMixDraw.lean#L21)
- [`Twist.RootGap.Mixer.draw_const`](Twist/SqrtMixDraw.lean#L27)
- [`Twist.RootGap.Mixer.draw_mono`](Twist/SqrtMixDraw.lean#L39)
- [`Twist.RootGap.Mixer.draw_congr`](Twist/SqrtMixDraw.lean#L65)
- [`Twist.RootGap.Mixer.draw_sum`](Twist/SqrtMixDraw.lean#L71)
- [`Twist.RootGap.Mixer.mass`](Twist/SqrtMixDraw.lean#L83)
- [`Twist.RootGap.Mixer.mass_nonneg`](Twist/SqrtMixDraw.lean#L85)
- [`Twist.RootGap.Mixer.mass_sum`](Twist/SqrtMixDraw.lean#L89)
- [`Twist.RootGap.Mixer.mass_one`](Twist/SqrtMixDraw.lean#L103)

### SqrtMixBound

- [`Twist.RootGap.Mixer.mult_count`](Twist/SqrtMixBound.lean#L8)
- [`Twist.RootGap.Mixer.mult_mean`](Twist/SqrtMixBound.lean#L25)
- [`Twist.RootGap.Mixer.bound`](Twist/SqrtMixBound.lean#L66)

### SqrtMix

- [`Twist.RootGap.Mixer.rho_test`](Twist/SqrtMix.lean#L9)
- [`Twist.RootGap.Mixer.size`](Twist/SqrtMix.lean#L24)
- [`Twist.RootGap.Mixer.terminal`](Twist/SqrtMix.lean#L30)
- [`Twist.RootGap.mixer`](Twist/SqrtMix.lean#L37)

### SqrtCountDefs

- [`Twist.RootGap.support`](Twist/SqrtCountDefs.lean#L11)
- [`Twist.RootGap.missed`](Twist/SqrtCountDefs.lean#L15)

### SqrtCountSmall

- [`Twist.RootGap.rho_nat_mul_le`](Twist/SqrtCountSmall.lean#L12)
- [`Twist.RootGap.rho_mul_off`](Twist/SqrtCountSmall.lean#L36)
- [`Twist.RootGap.missed_support`](Twist/SqrtCountSmall.lean#L52)
- [`Twist.RootGap.box`](Twist/SqrtCountSmall.lean#L68)
- [`Twist.RootGap.rho_lt_quarter`](Twist/SqrtCountSmall.lean#L72)
- [`Twist.RootGap.close_box`](Twist/SqrtCountSmall.lean#L78)
- [`Twist.RootGap.fiberDigit`](Twist/SqrtCountSmall.lean#L92)
- [`Twist.RootGap.fiberDigit_injective`](Twist/SqrtCountSmall.lean#L96)
- [`Twist.RootGap.count_small`](Twist/SqrtCountSmall.lean#L146)

### SqrtCount

- [`Twist.RootGap.count_compressed`](Twist/SqrtCount.lean#L205)

### SqrtSum

- [`Twist.RootGap.sum_compressed`](Twist/SqrtSum.lean#L98)

### SqrtScale

- [`Twist.RootGap.cap`](Twist/SqrtScale.lean#L9)
- [`Twist.RootGap.depth`](Twist/SqrtScale.lean#L10)
- [`Twist.RootGap.qmax`](Twist/SqrtScale.lean#L11)
- [`Twist.RootGap.margin`](Twist/SqrtScale.lean#L12)
- [`Twist.RootGap.cutoff`](Twist/SqrtScale.lean#L13)
- [`Twist.RootGap.err`](Twist/SqrtScale.lean#L14)
- [`Twist.RootGap.qmax_pos`](Twist/SqrtScale.lean#L16)
- [`Twist.RootGap.margin_pos`](Twist/SqrtScale.lean#L17)
- [`Twist.RootGap.margin_small`](Twist/SqrtScale.lean#L18)
- [`Twist.RootGap.cutoff_pos`](Twist/SqrtScale.lean#L23)
- [`Twist.RootGap.cutoff_mul`](Twist/SqrtScale.lean#L25)
- [`Twist.RootGap.cutoff_le`](Twist/SqrtScale.lean#L27)
- [`Twist.RootGap.qmax_mono`](Twist/SqrtScale.lean#L29)
- [`Twist.RootGap.margin_anti`](Twist/SqrtScale.lean#L33)
- [`Twist.RootGap.loss_le`](Twist/SqrtScale.lean#L38)
- [`Twist.RootGap.cap_growth`](Twist/SqrtScale.lean#L65)
- [`Twist.RootGap.cap_large`](Twist/SqrtScale.lean#L70)
- [`Twist.RootGap.err_nonneg`](Twist/SqrtScale.lean#L80)
- [`Twist.RootGap.spare`](Twist/SqrtScale.lean#L82)
- [`Twist.RootGap.amortize`](Twist/SqrtScale.lean#L84)

### SqrtMin

- [`Twist.RootGap.Mixing`](Twist/SqrtMin.lean#L8)
- [`Twist.RootGap.dropCount`](Twist/SqrtMin.lean#L16)
- [`Twist.RootGap.best_exists`](Twist/SqrtMin.lean#L20)
- [`Twist.RootGap.best`](Twist/SqrtMin.lean#L27)
- [`Twist.RootGap.best_spec`](Twist/SqrtMin.lean#L30)
- [`Twist.RootGap.best_bound`](Twist/SqrtMin.lean#L41)
- [`Twist.RootGap.cutoff_anti`](Twist/SqrtMin.lean#L72)

### SqrtLoss

- [`Twist.RootGap.loss`](Twist/SqrtLoss.lean#L9)
- [`Twist.RootGap.support_nested`](Twist/SqrtLoss.lean#L13)
- [`Twist.RootGap.loss_step`](Twist/SqrtLoss.lean#L19)
- [`Twist.RootGap.loss_partial`](Twist/SqrtLoss.lean#L41)
- [`Twist.RootGap.loss_total`](Twist/SqrtLoss.lean#L74)

### SqrtGap

- [`Twist.RootGap.mixing_proved`](Twist/SqrtGap.lean#L12)
- [`Twist.RootGap.coeff`](Twist/SqrtGap.lean#L16)
- [`Twist.RootGap.coeff_pos`](Twist/SqrtGap.lean#L18)
- [`Twist.RootGap.coeff_small`](Twist/SqrtGap.lean#L20)
- [`Twist.RootGap.weight_pos`](Twist/SqrtGap.lean#L27)
- [`Twist.RootGap.combined_factor`](Twist/SqrtGap.lean#L32)
- [`Twist.RootGap.mass_proved`](Twist/SqrtGap.lean#L65)
- [`Twist.RootGap.sqrt_lower_explicit`](Twist/SqrtGap.lean#L102)
- [`Twist.RootGap.sqrt_lower_large`](Twist/SqrtGap.lean#L107)
- [`Twist.RootGap.sqrt_gap_eventually`](Twist/SqrtGap.lean#L111)

### SqrtUniform

- [`Twist.RootGap.uniformCoeff`](Twist/SqrtUniform.lean#L8)
- [`Twist.RootGap.uniformCoeff_pos`](Twist/SqrtUniform.lean#L10)
- [`Twist.RootGap.uniformCoeff_le`](Twist/SqrtUniform.lean#L12)
- [`Twist.RootGap.mass_mono`](Twist/SqrtUniform.lean#L15)
- [`Twist.RootGap.sqrt_lower_all`](Twist/SqrtUniform.lean#L21)
- [`Twist.RootGap.min_no_stable_sqrt`](Twist/SqrtUniform.lean#L37)

### SharpPackingExample

- [`Twist.RootGap.packing_example`](Twist/SharpPackingExample.lean#L44)

### SharpPackingPhase

- [`Twist.RootGap.Orbit.center`](Twist/SharpPackingPhase.lean#L10)
- [`Twist.RootGap.Orbit.param`](Twist/SharpPackingPhase.lean#L13)
- [`Twist.RootGap.Orbit.center_mul`](Twist/SharpPackingPhase.lean#L22)
- [`Twist.RootGap.Orbit.separated_tail`](Twist/SharpPackingPhase.lean#L44)
- [`Twist.RootGap.Orbit.center_loss`](Twist/SharpPackingPhase.lean#L77)
- [`Twist.RootGap.Orbit.tail_cos`](Twist/SharpPackingPhase.lean#L93)
- [`Twist.RootGap.Orbit.mode_drop`](Twist/SharpPackingPhase.lean#L115)

### SharpPackingStable

- [`Twist.RootGap.Orbit.generators`](Twist/SharpPackingStable.lean#L9)
- [`Twist.RootGap.Orbit.degree`](Twist/SharpPackingStable.lean#L64)
- [`Twist.RootGap.Orbit.connected`](Twist/SharpPackingStable.lean#L70)
- [`Twist.RootGap.Orbit.center_ne`](Twist/SharpPackingStable.lean#L86)
- [`Twist.RootGap.Orbit.stable`](Twist/SharpPackingStable.lean#L92)

### CubeSlice

- [`Twist.Slice.sliceAt`](Twist/CubeSlice.lean#L13)
- [`Twist.Slice.Fits`](Twist/CubeSlice.lean#L17)
- [`Twist.Slice.size_sum`](Twist/CubeSlice.lean#L20)
- [`Twist.Slice.inherited`](Twist/CubeSlice.lean#L50)
- [`Twist.Slice.strict_packing`](Twist/CubeSlice.lean#L70)
- [`Twist.Slice.strict_orbit`](Twist/CubeSlice.lean#L96)

### CubeGrid

- [`Twist.Slice.many_small`](Twist/CubeGrid.lean#L13)

### CubeUnit

- [`Twist.Slice.saturated_unit`](Twist/CubeUnit.lean#L9)

### CubeStrict

- [`Twist.Slice.fits_of_not_four`](Twist/CubeStrict.lean#L12)
- [`Twist.Slice.fits_of_negative`](Twist/CubeStrict.lean#L28)
- [`Twist.Slice.fits_of_robust`](Twist/CubeStrict.lean#L46)
- [`Twist.Slice.robust_strict_packing`](Twist/CubeStrict.lean#L62)

### CubeEndpoint

- [`Twist.Slice.norm_val_ge`](Twist/CubeEndpoint.lean#L11)
- [`Twist.Slice.close_residues`](Twist/CubeEndpoint.lean#L19)
- [`Twist.Slice.card_lift`](Twist/CubeEndpoint.lean#L32)
- [`Twist.Slice.point_outside`](Twist/CubeEndpoint.lean#L41)

### CubeDouble

- [`Twist.Slice.two_slices`](Twist/CubeDouble.lean#L9)
- [`Twist.Slice.four_h`](Twist/CubeDouble.lean#L54)
- [`Twist.Slice.safe_distance`](Twist/CubeDouble.lean#L60)

### CubeSpectral

- [`Twist.Slice.saturated_stable_of_bounds`](Twist/CubeSpectral.lean#L145)

### CubeEquality

- [`Twist.Slice.endpoint_size`](Twist/CubeEquality.lean#L15)
- [`Twist.Slice.saturated_stable`](Twist/CubeEquality.lean#L25)
- [`Twist.Slice.saturated_lower`](Twist/CubeEquality.lean#L46)
- [`Twist.Slice.lower683`](Twist/CubeEquality.lean#L65)
- [`Twist.Slice.robust_strict_loss`](Twist/CubeEquality.lean#L68)
