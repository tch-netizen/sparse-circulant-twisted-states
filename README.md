# Stable twisted states on sparse circulant graphs

[![Lean](https://github.com/tch-netizen/sparse-circulant-twisted-states/actions/workflows/lean.yml/badge.svg)](https://github.com/tch-netizen/sparse-circulant-twisted-states/actions/workflows/lean.yml)

Ting-Chun Huang (黃鼎鈞), Peking University · 2300017770@stu.pku.edu.cn  
Preprint in preparation

## The question

For identical Kuramoto oscillators with attractive coupling, how sparse can a circulant graph be if it has no stable nonconstant twist? [Townsend, Stillman and Strogatz, *Chaos* 30, 083142 (2020), §IV, Fig. 4](https://arxiv.org/pdf/1906.10627#page=5) conjectured that degree much smaller than $\log_2 n$ forces a stable twist. This repository gives a finite sufficient condition and a Lean proof.

## Sparse existence theorem (proved in Lean)

Let $G=C_n(T)$ be a connected simple graph on $\mathbb Z/n$, with distinct vertices adjacent when either difference belongs to $T$. Write $\delta=\deg_G(0)$, the common degree. **If $2^\delta<n$, there exists a nonzero $p\in\mathbb Z/n$ such that the $p$-twist is linearly stable.**

The phases are $\theta_u=2\pi pu/n$ modulo $2\pi$. Every twist is an equilibrium of $\dot\theta_u=\sum_{v\sim u}\sin(\theta_v-\theta_u)$. Stability here means that for each nonzero real vector $x$ with $\sum_u x_u=0$,

$$\sum_{\{u,v\}\in E(G)}\cos(\theta_u-\theta_v)(x_u-x_v)^2>0.$$

This is the second directional derivative of $E(\theta)=\sum_{\{u,v\}\in E(G)}(1-\cos(\theta_u-\theta_v))$. The zero-sum constraint removes the uniform rotation direction.

The precise Lean statements use `{n : ℕ} [NeZero n] {T : Finset (ZMod n)}`. The graph constructor discards loops, so adding zero to the input has no effect.

| Declaration | Hypotheses in addition to connectivity | Conclusion |
| --- | --- | --- |
| `Twist.exists_stable_of_degree` | $2^\delta<n$ | `∃ p : ZMod n, p ≠ 0 ∧ Stable T p` |
| `Twist.exists_stable_log` | $\delta<\log_2 n$ | Same |
| `Twist.exists_stable_twist` | $2\le n$, $0\notin T$, $4^{\#T}<n$ | Same |

See [Main.lean](Twist/Main.lean) and the [statement guide](STATEMENT.md). The equilibrium and derivative results are `Twist.equilibrium` and `Twist.deriv_deriv_energy`.

## Proof in brief (proved in Lean)

1. For every index $j$, encode one bit per neighbor of zero. For each opposite pair $a,-a$ of distinct jumps, choose the smaller representative $r$. Use its two bits to record $\lfloor 4[jr]/n\rfloor$, with brackets denoting least nonnegative residue. A self-inverse jump needs just one bit because its multiples take only two values.
2. When $n>2^\delta$ two distinct indices share a code. Their difference $p$ has phase increments strictly within a quarter turn of zero on every edge. Equality at a quarter turn is excluded by the half-open boxes. All edge cosines are positive.
3. Opposite jumps cancel in the sine sum at each vertex. The Hessian is a positively weighted Laplacian. If its quadratic form vanishes, the direction agrees across every edge. Connectivity makes it constant, and zero sum makes it zero.

This proves strict transverse linear stability. The project makes no claims about basins or global synchronization. The separate TSS conjecture about global synchronization of the dyadic family is outside its scope. `Twist.dyadic_excluded` only checks failure of the jump-count hypothesis.

## Further results (proved in Lean)

The graph degree counts actual neighbors. All stability claims concern strict linear stability transverse to rotations. The [statement guide](STATEMENT.md) includes the source locations and hypotheses.

* **Original equations.** `tss_half_range` finds an equilibrium with $1\le p\le\lfloor n/2\rfloor$, a strictly negative transverse quadratic form for the Fréchet derivative of the original field and negative values of the expression in TSS Eq. (5) at every nonzero mode. `tss_asymptotic` gives eventual existence for every sequence of orders tending to infinity with eventual connectivity and degree $o(\log_2 n)$.
* **Counting.** On a connected circulant at least $2(\lceil n/2^\delta\rceil-1)$ labeled nonzero twists are stable. Distinct opposite orientations are counted separately. See `count_stable_twists`.
* **Cayley graphs.** The same count holds for nontrivial exponent homomorphisms to $\mathbb Z/n$ on a connected Cayley graph of a finite abelian group of order $n$. See `count_stable_characters` and `exists_stable_character`. For a connected finite Cayley graph admitting an abelian quotient of order $Q$, the bound $2(\lceil Q/2^{\delta'}\rceil-1)$ uses the degree $\delta'$ after projection, removing loops and duplicate jumps. See `count_stable_pullbacks`.
* **Minimum degree.** Let $f(n)$ be the least degree of a connected simple circulant without a strictly stable nonzero twist. For $n\ge2$, the minimum is attained and $f(n)\ge\lceil\log_2 n\rceil$ by `minNoStableDegree_spec`.

The following connected families have a strictly negative energy direction at every nonzero twist. Take $m\ge1$, $0\le j<m$, and include the negatives of the listed jumps. The first row formalizes the construction of Townsend, Stillman and Strogatz.

| Order | Jumps | Degree | Lean theorem |
|---|---|---|---|
| $2^m$ | $2^j$ | $2m-1$ | `dyadic_family` |
| $3^m$ | $3^j$ | $2m$ | `ternary_family` |
| $10^m$ | $10^j,3\cdot10^j$ | $4m$ | `decimal_family` |
| $101^m$ | $a101^j3^{m-1-j}$ for $a\in\{1,3,10,30\}$ | $8m$ | `block101_family` |

**Proved in Lean.** The subsequence result `liminf_degreeLogRatio_block101` improves the decimal upper bound.

$$\liminf_{n\to\infty}\frac{f(n)}{\log_2 n}\le\frac8{\log_2 101}<\frac4{\log_2 10}.$$

**Proved in Lean for every order.** For $n\ge2$, put $L=\lceil\log_2 n\rceil$. The jumps $2^j$ for $0\le j<L$, reduced modulo $n$ with repeated pairs removed, give a connected graph. Each nonzero twist $p$ has a strictly negative energy mode at $k=p$. Consequently $L\le f(n)\le2L$ and $\limsup f(n)/\log_2 n\le2$. See [Global.lean](Twist/Global.lean).

## The additive gap (proved in Lean)

The spectral criterion `stable_iff_modes` characterizes strict stability by positivity of every nonconstant energy mode. A discrete sampling argument controls all these modes simultaneously.

**Proved in Lean.** Let $d=\lceil\delta/2\rceil$. A connected circulant without a strictly stable nonzero twist satisfies $n<2^\delta d^{-2/10000}$ whenever $\ln d\ge20000$. The estimate is asymptotic and ineffective for practical sizes. Its explicit consequence for $\log_2 n\ge2\exp(20000)$ is

$$f(n)-\log_2 n>\frac{1}{5000}\log_2\!\left(\frac{\log_2 n}{2}\right).$$

In particular $f(n)-\log_2 n\to+\infty$. The [final proofs](Twist/Additive.lean) establish the intermediate estimate `GapEstimate` and discharge it in `additive_lower`, `additive_lower_explicit` and `degreeLogGap_tendsto`.

**Open.** The exact lower and upper limiting ratios remain unknown here. No nonlinear convergence theorem or basin estimate is asserted.

### Square-root lower bound (proved in Lean)

For every integer $n\ge2$, put $x=\log_2 n$. Then [`RootGap.min_no_stable_sqrt`](Twist/SqrtUniform.lean) gives

$$f(n)\ge x+\kappa\sqrt{x}-\log_2 3,\qquad \kappa=\frac{1}{131072\,\pi\exp(539289)}.$$

The coefficient is explicit and positive, but ineffective at practical sizes. The [eventual bound](Twist/SqrtGap.lean) gives $(f(n)-x)/\sqrt x\ge 1/(262144\,\pi\exp(15001))$ for all sufficiently large $n$. A limit for this quotient is not asserted.

## Strict cyclic packings (proved in Lean)

Let $d$ count one representative per opposite pair of nonzero jumps, including an antipode once. Suppose any two distinct points in a set of residues have circular distance **strictly greater** than $1/4$ in some jump coordinate, in turns. The [size bound](Twist/CubeSlice.lean) is $A_d=(2\cdot4^d+1)/3$. The bound and [powers-of-four example](Twist/SharpPackingExample.lean) are classical, see Polak and Schrijver in [Polak, Chapter 9](https://arxiv.org/pdf/2005.02945#page=127). [Strict separation](Twist/CubeStrict.lean) follows for a connected obstruction when $4\nmid n$, or if every nonzero twist has a negative energy mode.

**Proved in Lean.** At $n=A_d$ with $d\ge5$, if all residues satisfy this separation condition, each representative $a$ admits a strictly stable nonzero twist $p$ with $4pa=1\bmod n$. Hence $f(A_d)\ge2d+2$, in particular $f(683)\ge12$. A robust certificate with $d\ge5$ representatives must have base strictly below $A_d$. See [`Slice.saturated_stable` and corollaries](Twist/CubeEquality.lean).

## Finite certificates and the order 1019 (proved in Lean)

For a base $b>1$, the predicate [`Gadget.Robust`](Twist/Gadget.lean) uses a set $J$ of representatives with $0<2a<b$, a pivot $r\in J$ coprime to $b$, and a positive budget $B$. It requires $20\sum_{a\in J}a^2+Br^2\le Bb^2$. At every nonzero twist $p$ modulo $b$ there must be nonnegative integers $k,s$ with $rk\equiv s\bmod b$ such that

$$\sum_{a\in J}\cos(2\pi ap/b)(1-\cos(2\pi ak/b))+B(s/b)^2<0.$$

**Proved in Lean.** Two such certificates at bases $b,c$ with the same budget and pivots $r,u$ satisfying $\gcd(r,c)=\gcd(u,b)=1$ compose at $bc$ using $uJ\cup bK$ and pivot $ru$. The degrees add. Let $g(b)$ be the minimum certificate cost $2|J|$ where certificates exist. Repeating a minimum certificate gives $g(b^m)\le m g(b)$. The [infimum](Twist/GadgetTail.lean) is unchanged on every tail. Only bases admitting certificates enter the infimum.

**Proved in Lean.** [`Cert.exact_order`, `Cert.powers` and `Cert.new_bound`](Twist/Certificate1019.lean) give

$$f(1019)=g(1019)=12,\qquad f(1019^m)\le 12m\quad(m\ge1),$$

$$1\le\liminf_{n\to\infty}\frac{f(n)}{\log_2 n}\le\gamma:=\inf_b\frac{g(b)}{\log_2 b}\le\frac{12}{\log_2 1019}<\frac8{\log_2 101}.$$

The representatives are $1019^i9^{m-1-i}\{3,9,10,30,100,303\}$ for $0\le i<m$. The Lean kernel checks the integer intervals and mode witnesses, and the real inequalities follow from [the angle bound](Twist/Seed1019.lean) and [interval proof](Twist/CertBounds.lean). The [lower bound](Twist/Exact1019.lean) uses $n\lceil n/4\rceil^d\le n^d$ for $d$ separated representatives and $255^5>1019^4$.

**Open.** The exact limiting ratios and the question of equality with $\gamma$ remain open.

## Sharpness on abelian groups (proved in Lean)

The [hypercube](Twist/SharpBinary.lean) on $2^k$ vertices has degree $k$ and no strictly stable nontrivial character. An active coordinate has energy eigenvalue $-2$. On $(\mathbb Z/p)^k$ the [exact least degrees](Twist/SharpThreshold.lean) excluding such characters are $k,2k,4k$ for $p=2,3,5$ respectively. The Hamming graph gives degree $(p-1)k$ for general primes. Under the [oriented equality hypotheses](Twist/SharpTorsion.lean) one necessarily has $|G|\le |G[2]|\cdot|G[4]|$, where $G[t]$ is the subgroup killed by $t$.

## Context

The sign criterion and simultaneous approximation argument are classical. Compare [Medvedev and Tang, Theorem 3.4](https://arxiv.org/pdf/1407.3990#page=11), [Sheikh, Proposition 6.1(ii)](https://github.com/sajadcosmos/Arithmeticdynamics/blob/main/paper/arithmetic_dynamics.pdf), and the Bohr-set estimate in [Green and Tao, Lemma 8.1](https://doi.org/10.1017/S0013091505000325). We did not find this statement in the literature. No priority claim is intended.

## Reproduction

Install [elan](https://github.com/leanprover/elan). The toolchain is Lean 4.19.0 and the manifest pins Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From the repository root run

```bash
python3 ci/check.py
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean ci/All.lean > all.txt
python3 ci/check.py all.txt
```

The human-readable audit covers 519 named declarations, including the two adjacency instances and fourteen record fields. One example is

```text
'Twist.exists_stable_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

CI also enumerates the constants of all imported `Twist` modules using Lean's environment and checks transitive dependencies with `Lean.collectAxioms`. It includes anonymous instances and private helpers. It skips internal unsafe compiler artifacts, which are not logical declarations. A separate check requires the module list to cover every library source file. An unexpected axiom, a missing module or a failed command fails the job. Logs are available as the `lean-axioms` artifact.

The source check rejects `sorry`, `admit`, `native_decide`, new axiom declarations, `unsafe` and `implemented_by`. It strips line comments, nested block comments, documentation comments and quoted string contents before token matching, allowing the `#print axioms` reporting command. This lexical check complements the dependency audit.

For optional **numerical evidence only**, install NumPy and run `python3 numerics/numerics.py`. The script tests small circulants and dyadic examples using floating-point Fourier eigenvalues. It is independent of the proof.

## Credits and license

OpenAI Codex wrote the proofs and code. Anthropic Claude provided research direction and review. Ting-Chun Huang supervised the work.

[Apache License 2.0](LICENSE) · [Citation metadata](CITATION.cff)
