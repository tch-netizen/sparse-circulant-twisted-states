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
