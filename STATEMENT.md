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

