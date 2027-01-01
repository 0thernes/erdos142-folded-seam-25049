# 7. Independent adversarial statement-fidelity review — GPT Dot

**Subject:** Alexander Stephen Donahue, folded-seam construction, `0thernes/erdos142-folded-seam-25049`, proposed v1.1.0  
**Under review:** OppenGrok's `STATEMENT-REVIEW.md`, `STATEMENT.md` and `SCOPE.md`  
**Review type:** Independent source-level mathematical and Lean statement audit, read-only  
**Recommendation:** **ACCEPT WITH CORRECTIONS**

## 7.1 Executive finding

I find no missing family hypothesis in the three root declarations, no off-by-one error in their length conditions, no reversal of the progression-free bound, and no unjustified transition from a construction to a lower bound on \(C_{4c}\).

The unconditional discrete endpoint is substantially as advertised.

I do find **two substantive mathematical errors in the review**, a separate incorrect attribution of an arithmetic inequality in `STATEMENT.md`, and several smaller documentation and verification caveats.

The two substantive errors are:

1. The review incorrectly identifies the power-of-two covering capacity with the strictly larger odd-grid capacity.
2. The review's assertion that the Lean endpoints yield \(C_{4c}\le 2.5049\) **“and no more”** is too strong. The already-formalized `everyLength` statement yields a slightly better asymptotic upper bound by an elementary written argument.

Neither error invalidates the claimed \(2.5049\) result. The second actually understates what follows from the formalized finite theorem.

### Summary of findings

| Question | Finding |
|---|---|
| Does `familyJ` discharge the family hypothesis at the stated budget? | **Yes.** |
| Does `everyLength` apply to every positive natural length? | **Yes.** |
| Is the selected scale minimal? | **Yes**, with respect to `cap`, specifically. |
| Is the support convention correct? | **Yes.** |
| Is the threshold for `eventual` correct and strict? | **Yes.** |
| Does `eventual` imply the advertised real upper bound? | **Yes**, by elementary written mathematics. |
| Is \(2.5049\) the strongest asymptotic consequence of the displayed Lean statements? | **No.** |
| Is the sharper varying-block coefficient separately established in the written argument? | **Yes**, subject to the written argument's mathematical obligations. |
| Is the numerical enclosure correct? | **Yes**, independently checked using rational bounds. |
| Is the `rfl` statement match sound for its stated purpose? | **Yes**, with important limitations. |
| Does the supplied evidence establish a separate successful `lake comparator` run? | **Not independently established by the supplied logs.** |
| Is the claim restricted to an upper bound on \(C_{4c}\)? | **Yes.** |
| Are the package documents ready unchanged? | **No.** Corrections are warranted before release. |

### Scope of this audit

I inspected the supplied Lean sources, challenge and matching files, positive and negative logs, and axiom audit. I also consulted the supporting Lean definitions and the merged manuscript sources available in the authorized parent workspace.

I independently checked the numerical enclosure using exact integer numerator-denominator arithmetic and a longer logarithmic series than the supplied checker uses.

I did not rebuild Lean, rerun an external comparator, replay nanoda, or independently reconstruct the entire folded-seam geometric proof. Findings about those executions are limited to the available evidence.

The SHA-256 of the supplied `lean/Envelope.lean` independently matches the value printed in the review:

```text
6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56
```

This confirms the hash of the reviewed file. Establishing historical byte identity with a particular release additionally requires the corresponding historical artifact or independently authenticated manifest.

---

## 7.2 Question 1 — Exact meaning of the three Lean declarations

### A. `familyJ`

The root declaration in `lean/FamilyJ.lean` is:

```lean
theorem familyJ : FoldEnvelope.Family FoldChart.J_budget :=
  FamilyJ.family_of_rows FoldFinish.rows
```

There is no explicit premise. In particular, there is no `Family J` hypothesis remaining in its type.

The relevant parameters are:

\[
s=10^6,\qquad J_0=10^{13},\qquad
A_*=4J_0^2+1,\qquad J_{\mathrm{bud}}=4A_*^s.
\]

The concrete predicate `FoldEnvelope.Family J` quantifies over every \(t,N\in\mathbb N\) satisfying

\[
t>0,\qquad N>0,\qquad N\le Q(t)^{s\cdot51t},
\]

where

\[
Q(t)=2^{20st}+1.
\]

It supplies:

- A positive family size \(S\in\mathbb N\).
- A family of natural-valued functions \(F_j\).
- A family of integer-valued score functions \(H_j\).
- A common positive integer width \(w\).

For every \(i<N\), the number of accepting indices satisfies

\[
\sum_{j<S}F_j(i)
\ge
S\left(\frac{(3629/6250)^s}{5000}\right)^{51t}.
\]

For every \(j<S\), the functions are indicators supported in \([0,N)\), and every selected nonconstant three-term arithmetic progression satisfies

\[
\left|H_j(a)+H_j(c)-2H_j(b)\right|\ge 2w.
\]

The selected scores obey

\[
0\le H_j(i)<J(51t)Q(t)^2w.
\]

The review correctly explains these conditions, including the distinction between the separation parameter \(J_0\) and the key budget \(J_{\mathrm{bud}}\).

Two precision points are worth recording:

- The indexed family may contain repeated subsets. No pairwise distinctness requirement is present.
- `Family` does not require each individual subset to be nonempty. It requires \(S>0\) and the aggregate pointwise coverage inequality.

The review's phrase “a nonempty finite list of S subsets” is acceptable so long as “nonempty” modifies the list.

**Assessment: Correct, apart from the capacity identification discussed below.**

### B. `everyLength`

The displayed statement in `STATEMENT-REVIEW.md` agrees with the root declaration.

For every \(N\in\mathbb N\) with \(N>0\), it supplies a positive integer \(t\) and an indicator \(G\) such that

\[
N\le \operatorname{cap}(t)
\]

and

\[
t=1\quad\text{or}\quad \operatorname{cap}(t-1)<N.
\]

Here

\[
\operatorname{cap}(t)=2^{1020s^2t^2}.
\]

Since this function is strictly increasing on the nonnegative integers, these conditions uniquely determine the least **positive** covering scale.

For \(t>1\), the precise interval is

\[
2^{1020s^2(t-1)^2}<N\le 2^{1020s^2t^2}.
\]

The left endpoint is strict and the right endpoint is inclusive.

For \(t=1\), the theorem includes every

\[
1\le N\le 2^{1020s^2}.
\]

The explicit \(t=1\) disjunction is necessary. At \(N=1\), for example, the alternative condition would require

\[
\operatorname{cap}(0)=1<1,
\]

which is false. The actual theorem handles this boundary correctly.

The extracted indicator satisfies

\[
N\le 204J_{\mathrm{bud}}t\,2^{80st}|G|.
\]

Equivalently,

\[
|G|\ge \frac{N}{204J_{\mathrm{bud}}t\,2^{80st}}.
\]

This is a finite theorem for every positive \(N\), with no eventual-length restriction.

The support and AP predicates also have the advertised interpretation:

- `IsIndicator G` implies \(G(i)\in\{0,1\}\), because its codomain is `Nat`.
- `Supported N G` forces \(G(i)=0\) whenever \(i\ge N\).
- `APFree G` excludes \(a<c\) with \(a+c=2b\) and all three entries selected.
- The conditions \(a<c\) and \(a+c=2b\) imply \(a<b<c\).
- `total G N` is the sum over exactly \(0,\ldots,N-1\).

Translation by one preserves cardinality and the arithmetic progression equation, so passage to \(\{1,\ldots,N\}\) is exact.

**Assessment: Correct. No support or minimal-scale off-by-one error.**

One minor wording correction is appropriate. For sufficiently small \(N\), the numerical lower bound may be less than one. Calling it “vacuous” is informal. Since \(N>0\) and the count is integral, the theorem still forces at least one selected point. It is more precise to say that the bound is then no stronger than the trivial singleton construction.

### C. `eventual`

The displayed declaration agrees with the actual source.

Define

\[
T=204J_{\mathrm{bud}}+80s+3.
\]

Then the hypothesis is exactly

\[
N>2^{1020s^2T^2}.
\]

The theorem does not include equality at this threshold.

For each such \(N\), it produces natural numbers \(E,U\) and an AP-free indicator \(G:\mathbb N\to\mathbb N\) supported in \([0,N)\), with

\[
2^E<N,
\]

\[
10000^2U^2<25049^2E,
\]

and

\[
N\le 2^U|G|.
\]

The general proof in `BinaryBound.lean` explicitly chooses

\[
E=1020s^2(t-1)^2,\qquad
U=(80s+3)(t-1).
\]

The threshold implies \(t>T\), hence \(t>1\), making the predecessor branch of the minimality condition available.

The review gets these boundary conditions right.

The word **eventual** has a precise interpretation here. It means that the finite witness statement holds for every natural \(N\) strictly exceeding one explicit finite threshold, with witnesses permitted to depend on \(N\).

It does not assert:

- A limiting equality.
- A single indicator working for all lengths.
- A uniform choice of \(E\) or \(U\) across lengths.
- A statement holding merely along an infinite subsequence.
- A statement at every positive length with the same \(2.5049\) exponent.

The universal quantification over all sufficiently large \(N\) is exactly what is needed for the limsup upper bound.

**Assessment: Correct, with a minor type-description correction.** Section 4 of the review says “there exist natural numbers E, U and G.” Only \(E,U\) are natural numbers. \(G\) is a natural-valued function.

---

## 7.3 First substantive error — The two capacities are different

`STATEMENT-REVIEW.md`, §2, states that

\[
\operatorname{cap}(t)=2^{1020s^2t^2}
\]

equals

\[
Q(t)^{s\cdot51t}.
\]

This is false for every positive \(t\).

By definition,

\[
Q(t)=2^{20st}+1.
\]

Consequently,

\[
\begin{aligned}
\operatorname{cap}(t)
&=2^{1020s^2t^2}\\
&=(2^{20st})^{51st}\\
&=(Q(t)-1)^{51st}\\
&<Q(t)^{51st}.
\end{aligned}
\]

The supporting Lean theorem `FoldScale.capacity` correctly states the required weak inequality:

```lean
theorem capacity (t : Nat) :
    2^(1020*s^2*t^2) ≤ Q t^(s*51*t)
```

`FoldEnvelope.everyLength` then correctly invokes:

```lean
family t N ht hn (Nat.le_trans hcap (FoldScale.capacity t))
```

This is a particularly useful source-level check. The code explicitly performs the comparison that the review mistakenly replaces with equality.

The distinction matters for the mathematical interpretation:

- `familyJ` covers the full odd-grid range \(N\le Q(t)^{51st}\).
- `everyLength` selects the least positive scale satisfying the more conservative power-of-two condition \(N\le\operatorname{cap}(t)\).
- The selected scale need not be the least scale that could accommodate \(N\) under the full odd-grid capacity.

For example, take

\[
N=\operatorname{cap}(1)+1.
\]

This is within the scale-one odd-grid capacity, while the covering scale selected by `everyLength` is two.

The proof remains sound. The error is in the prose explanation of the proof.

**Required replacement for the `cap` row:**

> `FoldEnvelope.cap t` is \(2^{1020s^2t^2}=(Q(t)-1)^{51st}\), the power-of-two covering capacity used to select the scale. For \(t\ge1\) it is strictly smaller than the full odd-grid capacity \(Q(t)^{51st}\). `FoldScale.capacity` proves the inequality needed to apply `Family`.

---

## 7.4 Question 2 — What upper bound follows from Lean?

### A. The advertised \(2.5049\) deduction is valid

Set \(L=\log_2 N\).

The first inequality in `eventual` gives

\[
E<L.
\]

The second, using nonnegativity of the natural witnesses, gives

\[
U<\frac{25049}{10000}\sqrt E
<2.5049\sqrt L.
\]

The third gives

\[
|G|\ge N2^{-U}>N2^{-2.5049\sqrt L}.
\]

Therefore,

\[
r_3(N)\ge |G|>N2^{-2.5049\sqrt{\log_2 N}}
\]

for every \(N\) above the stated threshold.

It follows that

\[
\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}
<2.5049
\]

eventually, which implies

\[
\boxed{C_{4c}\le 2.5049.}
\]

The strict inequality at each finite length yields a weak inequality after taking the limsup. The review correctly reports the weak inequality.

There is no need to claim a fixed positive gap between \(E\) and \(\log_2 N\). The review's expression \(E\le\log_2N-\varepsilon\) is valid with an \(N\)-dependent positive \(\varepsilon\). A uniform gap does not follow from the displayed inequality \(2^E<N\) alone.

For instance,

\[
\log_2(2^E+1)-E\longrightarrow0.
\]

The simplest correction is to retain the exact strict inequality \(E<\log_2 N\) throughout.

### B. Second substantive error — “And no more” is too strong

The statement

> They establish \(C_{4c}\le2.5049\) as an upper bound, and no more.

is accurate as a conservative description of the advertised decimal endpoint. It is inaccurate as a statement about the strongest mathematical consequence of the formalized theorems.

The `everyLength` theorem already yields

\[
\boxed{C_{4c}\le\frac{80}{\sqrt{1020}}}
\]

by a short written asymptotic argument.

Here is the complete deduction.

Let

\[
K=204J_{\mathrm{bud}},
\]

which is a fixed positive constant independent of \(N\). From `everyLength`,

\[
r_3(N)\ge\frac{N}{Kt\,2^{80st}}.
\]

Taking binary logarithms gives

\[
\log_2\frac{N}{r_3(N)}
\le 80st+\log_2(Kt).
\]

For the least positive covering scale \(t>1\),

\[
1020s^2(t-1)^2<\log_2 N.
\]

Hence

\[
\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}
\le
\frac{80st+\log_2(Kt)}
{\sqrt{1020}\,s(t-1)}.
\]

As \(N\to\infty\), the selected \(t\to\infty\). Therefore

\[
\frac{80st}{\sqrt{1020}\,s(t-1)}
\longrightarrow
\frac{80}{\sqrt{1020}},
\]

while

\[
\frac{\log_2(Kt)}{\sqrt{1020}\,s(t-1)}
\longrightarrow0.
\]

Taking the limsup establishes

\[
C_{4c}
\le
\frac{80}{\sqrt{1020}}
=
2.504897164340598\ldots
<
2.5049.
\]

The real asymptotic manipulation is outside the displayed Lean statements, exactly as the real manipulation of `eventual` is outside them.

This improvement requires no varying-block argument, no additional geometric proposition, and no new family construction. It follows from the already-displayed unconditional finite inequality.

The merged `Folded-Seam.tex`, §9, also explicitly records the coefficient \(80/\sqrt{1020}\) for its second-scale transfer. The root `everyLength` statement independently supports that same numerical asymptotic deduction.

There is an additional intermediate distinction. The explicit witnesses constructed in `FoldBinary.eventual` give the coefficient

\[
\frac{80s+3}{s\sqrt{1020}},
\]

which is itself strictly below \(2.5049\), as certified by `strictMargin`. That explicit witness formula is visible in the proof body. The exported existential statement exposes the rounded comparison with 25049.

The hierarchy is consequently:

| Source | Upper-bound coefficient | Status |
|---|---:|---|
| Displayed `eventual` integer comparison | \(2.5049\) | Elementary written consequence of the theorem's exposed inequalities |
| Explicit witnesses in `FoldBinary.eventual` | \((80s+3)/(s\sqrt{1020})\) | Available from the proof construction |
| `everyLength` and elementary asymptotics | \(80/\sqrt{1020}\approx2.5048971643406\) | Written consequence of the unconditional formalized finite theorem |
| Varying-block argument | \(\sqrt{8\log_2(6250/3629)}\approx2.50484990840965\) | Separate written mathematical argument |

The distinction does not damage the package. It improves the accuracy of its proof-boundary description.

**Required correction:**

> The exported `eventual` theorem supplies the integer comparison yielding \(C_{4c}\le2.5049\). The unconditional `everyLength` theorem additionally yields \(C_{4c}\le80/\sqrt{1020}<2.5049\) by an elementary written limsup argument. Neither displayed root statement formalizes the sharper varying-block coefficient \(\sqrt{8\log_2(6250/3629)}\).

### C. The sharper coefficient remains a separate written argument

The review is correct on the principal distinction between the formalized fixed-scale construction and the sharper varying-block result.

The merged `Folded-Seam.tex`, §8, uses the limiting rate

\[
\rho=\log_2(6250/3629).
\]

For fixed block length \(s\), its written estimate allows a rate parameter

\[
\rho_0>\rho+\frac{14}{s}.
\]

The optimized loss has the form

\[
\rho_0d+\frac{2n}{d}+O(\log n+1),
\qquad n=\log_2N,
\]

and yields the leading coefficient

\[
\sqrt{8\rho_0}.
\]

The order of limits is essential:

1. Fix the block length and the associated construction parameters.
2. Take the limsup as \(N\to\infty\).
3. Decrease \(\rho_0\) to its permitted threshold.
4. Let \(s\to\infty\).

This gives the written conclusion

\[
\boxed{C_{4c}\le\sqrt{8\log_2(6250/3629)}}.
\]

The formalized `FoldScale.s` is the particular natural number \(1{,}000{,}000\). The three root declarations do not quantify over arbitrarily large block lengths.

The fact that the rational rate \(3629/6250\) occurs in `Family` does not by itself establish the varying-block limit. The fixed per-block loss, the chosen dimensions, and the scale optimization must all be accounted for.

The review should make this order of limits explicit. The numerical enclosure certifies a number. The written construction establishes why that number bounds the extremal constant.

### D. Independent check of the numerical enclosure

I independently checked the enclosure using the expansion

\[
\log x
=
2\sum_{j=0}^{m-1}
\frac{z^{2j+1}}{2j+1}+R_m,
\qquad
z=\frac{x-1}{x+1},
\]

with the exact rational remainder bound

\[
0<R_m\le
\frac{2z^{2m+1}}{(2m+1)(1-z^2)}.
\]

I used \(m=30\), with exact rational arithmetic for \(x=6250/3629\) and \(x=2\).

For positive lower and upper rational logarithm bounds \(p,q\) and \(\ell,u\), respectively, the exact comparisons passed:

\[
(2.50484990840)^2
<
\frac{8p}{u}
<
\frac{8q}{\ell}
<
(2.50484990842)^2
<
\frac{6400}{1020}
<
(2.5049)^2.
\]

Thus the numerical hierarchy is rigorously ordered:

\[
\boxed{
2.50484990840
<
\sqrt{8\log_2(6250/3629)}
<
2.50484990842
<
\frac{80}{\sqrt{1020}}
<
2.5049.
}
\]

The numerical enclosure is correct.

This check is independent of the execution of `exact/compare.py`, although it uses the same elementary logarithmic-series identity. It verifies the arithmetic enclosure and does not independently verify the chart's geometric or integration arguments.

### E. Upper bound only

The review and the updated package correctly distinguish between a construction's coefficient and the extremal constant.

In particular,

\[
2.50484990840<C_{\mathrm{lim}}
\]

does **not** imply

\[
2.50484990840<C_{4c}.
\]

The proven or claimed implications run in the other direction:

\[
C_{4c}\le C_{\mathrm{lim}}<2.50484990842.
\]

There is no claim of equality, optimality, a matching lower bound on \(C_{4c}\), or a solution of Erdős Problem #142.

One additional caveat should be retained explicitly. A limsup upper bound at \(C_{\mathrm{lim}}\) guarantees the corresponding eventual estimate for every coefficient strictly greater than \(C_{\mathrm{lim}}\). It need not guarantee an eventual estimate at exactly \(C_{\mathrm{lim}}\).

The merged manuscript already states this correctly.

---

## 7.5 Question 3 — Soundness of the statement-matching check

### A. The positive check is mathematically legitimate

`StatementChallenge.lean` introduces the three intended propositions in a separate namespace, using `sorry` as the proof placeholder.

`StatementMatch.lean` imports the challenge and the actual solution and checks:

```lean
example : @StatementChallenge.familyJ = @familyJ := rfl
example : @StatementChallenge.everyLength = @everyLength := rfl
example : @StatementChallenge.eventual = @eventual := rfl
```

This is a legitimate way of checking definitional compatibility of the theorem types in the shared Lean environment.

The relevant Lean principle is proof irrelevance. Once the constant on each side inhabits the same proposition, Lean can regard the proofs as definitionally equal regardless of their proof bodies.

That is precisely why `rfl` can succeed even though one proof is supplied by `sorry` and the other is a substantial formal derivation.

The useful information supplied by this check is that the two sides can inhabit the same homogeneous equality type. A genuine mismatch of their propositions cannot ordinarily be repaired merely by proof irrelevance.

The procedure checks equality up to Lean's definitional equality, including ordinary reductions and implicit-argument elaboration. It does not require textual identity of the original source.

The three supplied challenge types also agree by direct source inspection with their corresponding root theorem types.

**Assessment: Sound for same-environment definitional statement matching.**

### B. Why the challenge's `sorry` does not contaminate the solution

The solution root module imports `FoldFinish`. It does not import `StatementChallenge`.

The challenge and the solution are brought together by the separate matching module.

The supplied axiom audit reports:

```text
'familyJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'everyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In particular, `sorryAx` does not appear among the root dependencies.

This is the relevant audit. The challenge declarations themselves contain placeholders by design. Their presence in the testing environment does not establish a dependency of the actual solution declarations on those placeholders.

The package should continue to distinguish:

- The three actual root declarations and their dependency closures.
- The challenge declarations, which intentionally use `sorry`.
- The comparison examples, which reference both sets of declarations.

Calling the entire challenge environment “sorry-free” would be incorrect. Calling the three audited root declarations free of `sorryAx`, on the supplied evidence, is justified.

### C. The negative control is useful and fails for the intended reason

`StatementMatchNegative.lean` changes the expected inequality to

\[
10000^2U^2<25048^2E.
\]

The supplied failure log explicitly shows that `eventual N large` has the 25049 type while the expected type has 25048.

The diagnostic is a type mismatch at the intended theorem application. This is stronger evidence than merely observing a nonzero process exit code.

It rules out several mundane errors, including accidentally accepting an obviously changed numerical statement or recording an unrelated build failure as a successful negative control.

There is a small methodological distinction. The negative source directly applies the solution theorem to a mutated expected proposition. It does not literally repeat the positive `@challenge = @solution := rfl` pattern with a mutated challenge declaration.

Both exercises test the relevant type compatibility. A stronger mirrored control would additionally mutate `StatementChallenge.eventual` in an isolated test challenge and run the original equality-form test unchanged.

### D. Limitations of equivalence to a full comparator

I would accept the phrase **“Lean-native definitional statement-match check”**.

I would qualify the phrase **“equivalent of Comparator”**.

The current check is equivalent for the narrow question of whether these specific elaborated theorem statements agree in the supplied Lean environment. It does not independently establish every property that a separately isolated comparator workflow might be intended to check.

Its principal weaknesses are:

| Weakness | Consequence | Recommended mitigation |
|---|---|---|
| Shared imported definitions | Both statements can agree on a mistaken or weakened definition of `Family`, `APFree`, `Supported`, or another predicate. | Independently review and pin the trusted definitions and their import closure. |
| Challenge closely follows solution text | A transcription error shared by both files can pass. | Maintain a separately reviewed mathematical specification and challenge artifact. |
| Proof irrelevance | `rfl` supplies no comparison of proof bodies or derivations. | Retain the separate kernel and solution dependency audit. |
| Challenge contains `sorry` | The matching environment includes an admitted proof. | Keep the solution independently buildable and audit its root dependency closure. |
| `#print axioms` is diagnostic | A newly added axiom may be printed without causing Lean itself to return failure. | Mechanically enforce the allowed axiom set in a replay script or dedicated checker. |
| Single numerical mutation | Demonstrates sensitivity to one coefficient mismatch. | Add controls for support, strictness, quantifier scope, and family hypotheses. |
| No separate-environment assurance from these examples | The examples alone do not establish isolated builds, environment equivalence, or external replay. | Preserve the distinct comparator configuration, commands, logs and pinned inputs. |

The challenge imports `Envelope`, `BinaryBound`, and `FoldChart`. These provide the desired vocabulary, but they also contain substantial definitions, theorem implementations, and existing conditional results. Describing them as the modules defining the vocabulary is accurate. Describing them as a minimal independently specified mathematical vocabulary would overstate the isolation.

An especially important point for this package is that the capacity mistake in the prose would not be caught by the current `rfl` checks. Both challenge and solution refer to the same correct `FoldEnvelope.cap` definition. The human interpretation of that definition requires separate scrutiny.

### E. Evidence for `lake comparator`

`STATEMENT-REVIEW.md` says that `lake comparator` accepted all three against `comparator/Challenge.lean` and rejected a mutated control.

The supplied review folder contains:

```text
comparator/StatementChallenge.lean
comparator/StatementMatch.lean
comparator/StatementMatchNegative.lean

checks/family-j/axiom-audit.log
checks/family-j/statement-match.log
checks/family-j/statement-match-negative.log
```

The supplied `axiom-audit.log` identifies its command as:

```text
lake env lean comparator/StatementMatch.lean
```

The negative log records a build of `StatementMatchNegative`, ending in the expected Lean type mismatch.

These are evidence for the Lean-native statement check. They do not independently document execution of the separate `lake comparator` command.

I did not locate the separately named `comparator/Challenge.lean` or a dedicated comparator-run log in the available authorized source tree.

This does not establish that the reported comparator run failed or never occurred. It means that the distinct execution claim is not verified by the supplied evidence.

`STATEMENT.md` does usefully disclose that the separate reported comparator execution had its sandbox disabled. That disclosure should be retained everywhere the separate run is cited.

**Required correction:** Either supply a separately attributable comparator challenge, configuration, command transcript and positive/negative receipts, or describe that run as separately reported supporting evidence. Attribute the presently inspectable statement checks to the actual `StatementChallenge.lean` and `StatementMatch.lean` files.

### F. Independent-kernel coverage

The reported count

\[
7181+126=7307
\]

is arithmetically consistent, and the reported proportion is approximately \(98.28\%\).

An out-of-memory result is inconclusive. It is neither a proof rejection nor a successful independent verification.

The correct description is:

> The reported nanoda replay accepted 7,181 of 7,307 declarations. The remaining 126 were unverified by that replay because of resource exhaustion.

The supplied statement-review logs do not independently establish those nanoda counts. They should be backed by separate receipts if retained as measured verification results.

A partial declaration percentage also does not establish that every dependency of every root theorem received an independent-kernel check. That requires mapping the unchecked declarations against the relevant dependency closures.

---

## 7.6 Question 4 — Accuracy of `STATEMENT.md` and `SCOPE.md`

### A. `STATEMENT.md`

The principal claim is correctly framed.

The updated document correctly states that:

- The general family hypothesis is discharged at the chart budget.
- The root finite theorems require only the stated length conditions.
- The real-logarithm conclusion is outside the Lean signature.
- The geometric manuscript is not formalized end to end.
- The result concerns an upper bound on \(C_{4c}\).
- The lower endpoint of the coefficient enclosure is not a lower bound on the extremal constant.

The following corrections are needed.

#### 1. Incorrect attribution of `FoldBinary.strictMargin`

The evidence table identifies

\[
8\cdot\frac{7843}{10000}
<
\left(\frac{25049}{10000}\right)^2
\]

as the exact integer margin proved by `FoldBinary.strictMargin`.

The actual theorem is:

```lean
theorem strictMargin :
    10000^2*(80*s+3)^2 < 25049^2*(1020*s^2) :=
  by decide +kernel
```

These are different inequalities.

The first numerical comparison is true:

\[
6.2744<6.27452401.
\]

The second comparison is the fixed-scale integer margin used by `FoldBinary.eventual`.

The displayed `strictMargin` theorem does not state the first comparison, and its name should not be cited as though it did.

**Correction:** Separate the arithmetic-checker margin from the exact Lean margin in the evidence table. Cite `FoldBinary.strictMargin` for its actual proposition.

#### 2. State the natural-number types exactly

The phrase “there exist integers \(E,U\)” is mathematically compatible with the existence of natural witnesses, but it is less precise than the Lean statement.

Use

\[
E,U\in\mathbb N,\qquad G:\mathbb N\to\mathbb N.
\]

State explicitly that \(G\) is a zero-one indicator.

For an exact standalone description of the integer endpoint, also define

\[
\operatorname{cap}(t)=2^{1020s^2t^2}
\]

where the threshold first appears.

#### 3. Distinguish the construction's certified coefficient from an optimal rate

The phrase “operates at the exact rational rate” could be read as an assertion of sharpness for the underlying construction.

A more precise description is:

> The construction uses the certified rational acceptance-rate parameter \(\lambda=3629/6250\).

Similarly, describe \(C_{\mathrm{lim}}\) as the upper-bound coefficient obtained by the written limiting optimization. The argument does not prove that no stronger analysis of the same construction is possible.

#### 4. Clarify the evidentiary role of the older geometric route

The proof-obligation table labels the signed, mixed-carry, discrepancy and transfer arguments largely as preprint work. That is appropriate for the manuscript's analytic route, but the new formalization also supplies discrete versions of relevant obligations.

The document should distinguish:

- The manuscript's analytic and compactness arguments.
- The separate formalized discrete construction proving the family at the chart budget.
- The elementary written extraction of the asymptotic claim from the integer endpoints.

Otherwise a reader may incorrectly conclude that the root discrete theorem still depends on an unformalized geometric premise.

#### 5. Correct the falsification protocol

Section 4.1 currently groups several different kinds of failure together.

A manifest failure, an unexpectedly accepted negative control, a failed replay, and a genuine mathematical counterexample have different consequences.

For example, a defect in a separate compactness proof does not automatically invalidate an independently proved unconditional finite inequality about ordinary AP-free indicators. Similarly, a mismatch between the prose chart and an internal chart definition can defeat a claim of faithful formalization of that particular chart while leaving the formal AP-free endpoint intact.

Suggested classification:

| Observation | What it directly undermines |
|---|---|
| Hash mismatch | Artifact integrity or provenance |
| Unexpected acceptance of a corrupted control | Reliability of the verification procedure |
| Replay failure | Reproducibility of the affected formal or computational claim |
| Unapproved axiom dependency | Claimed formal proof boundary |
| Error in the varying-block argument | Support for the sharper limiting coefficient |
| Error in the real comparison from `eventual` | Deduction of the advertised real-valued upper bound through that route |
| Counterexample to the asserted AP-free existence inequality | The corresponding mathematical assertion |

Failure of a proof or verifier can remove support for a claim without proving the mathematical claim false.

#### 6. Supply a complete Family J replay procedure

The existing replay instructions concentrate on the historical 116+5 endpoint audit. The new proof should have its own explicit positive, negative, and axiom-audit procedure.

The document should explain which commands build the full new root module, which run the statement match, which enforce the expected axiom set, and which negative run is expected to fail with the specific coefficient mismatch.

This is especially important because the historical 121-target replay and the new Family J proof have different verification scopes.

### B. `SCOPE.md`

The opening v1.1.0 notice is substantially accurate. It correctly distinguishes the discharged family construction from the remaining written mathematics.

The main problem is that the historical material below it still contains current-tense descriptions such as:

> The theorem does **not** construct the family from the chart.

and

> What is outside the formalization ... construction of that family and height for arbitrary lengths ...

Read as statements about the original conditional `FoldEnvelope.everyLength`, the first is correct. Read as statements about v1.1.0's whole development, they are misleading.

The notice explains that the material is historical, which mitigates the problem. However, the historical body itself now contains v1.1.0 updates, blurring that division.

I recommend marking separate headings explicitly:

```text
Current proof boundary — v1.1.0
Historical conditional development — v1.0.x
Remaining written arguments — v1.1.0
```

The current document should also replace the phrase “identification of the indicator count with \(r_3(N)\)” with the more precise statement

\[
\operatorname{total}(G,N)=|\{i<N:G(i)=1\}|
\le r_3(N).
\]

The witness need not attain the maximum.

Finally, `SCOPE.md` says 22 Lean files in its historical description, whereas `STATEMENT.md` refers to 23 unchanged v1.0.x Lean files. These counts may reflect different inclusion conventions, particularly the binary supplement. They should be reconciled or explicitly scoped.

**Assessment of the two documents:** The primary unconditional claim is accurate. The proof attribution, historical scope, and replay descriptions need editorial and evidentiary corrections.

---

## 7.7 Consolidated correction register

The following corrections are ordered by their importance to statement fidelity.

| ID | Severity | Location | Finding | Correction |
|---|---|---|---|---|
| SF-01 | **Major** | `STATEMENT-REVIEW.md` §2 | `cap(t)` incorrectly equated with \(Q(t)^{51st}\). | Use \((Q(t)-1)^{51st}<Q(t)^{51st}\) for \(t>0\). |
| SF-02 | **Major** | `STATEMENT-REVIEW.md` §§5–6 and verdict | “\(2.5049\) and no more” understates the consequence of `everyLength`. | Record \(C_{4c}\le80/\sqrt{1020}<2.5049\) as a written consequence of the formal finite theorem. |
| SF-03 | **Major documentation error** | `STATEMENT.md` §2 | Wrong inequality attributed to `FoldBinary.strictMargin`. | Print its actual proposition and separately attribute the \(7843/10000\) arithmetic check. |
| SF-04 | **Evidence qualification** | `STATEMENT-REVIEW.md` §§1, 6 | Separate `lake comparator` acceptance attributed to evidence that presently documents the native statement match. | Supply distinct comparator receipts or qualify the claim as separately reported. |
| SF-05 | **Evidence qualification** | `STATEMENT-REVIEW.md` §6 | Partial nanoda coverage could be read as complete independent verification. | Explicitly identify the 126 declarations as unchecked by that replay and provide separate evidence. |
| SF-06 | Moderate | `STATEMENT-REVIEW.md` §2 | Oddness of \(Q\) credited with shifted-grid equidistribution. | Distinguish odd shift-grid size \(B_g=10^{14}+1\) from odd radix \(Q\). The former supports shift permutation, while the latter supports first-differing-column separation. |
| SF-07 | Moderate | `STATEMENT-REVIEW.md` §2 | The key-budget explanation can obscure a factor of four. | State the full bound \(4A_*^s(51t)Q^2\) on width-one keys for the instantiated construction. |
| SF-08 | Moderate | `STATEMENT-REVIEW.md` §5 | Limiting derivation omits the explicit order of limits. | Record fixed \(s\), then \(N\to\infty\), then \(\rho_0\downarrow\rho+14/s\), then \(s\to\infty\). |
| SF-09 | Moderate | `STATEMENT.md` §§2, 4 | Analytic and discrete proof routes insufficiently separated in the evidence and falsification descriptions. | State the obligations and consequences of failure for each route separately. |
| SF-10 | Moderate | `STATEMENT.md` §4.2 | Historical replay commands do not fully specify the new root audit. | Add a dedicated reproducible Family J replay and enforce the axiom allowlist. |
| SF-11 | Moderate | `SCOPE.md` | Historical claims appear in present tense alongside v1.1.0 updates. | Separate historical and current proof boundaries under explicit headings. |
| SF-12 | Minor | `STATEMENT-REVIEW.md` §4 | \(G\) described as a natural number. | Specify \(E,U:\mathbb N\) and \(G:\mathbb N\to\mathbb N\). |
| SF-13 | Minor | `STATEMENT-REVIEW.md` §4 | An unspecified \(\varepsilon\) can suggest a uniform logarithmic gap. | Retain \(E<\log_2N\), or explicitly use \(\varepsilon_N>0\). |
| SF-14 | Minor | `STATEMENT-REVIEW.md` §3 | Small-length bound called vacuous. | Say it may be no stronger than the trivial singleton bound. |
| SF-15 | Minor | `SCOPE.md` | Indicator count described as being identified with \(r_3(N)\). | State that it is an admissible cardinality bounded above by \(r_3(N)\). |
| SF-16 | Minor | `STATEMENT.md`, `SCOPE.md` | Historical file counts differ. | Reconcile 22 versus 23, specifying inclusion of the binary supplement. |
| SF-17 | Minor | `STATEMENT-REVIEW.md` §2 | Literal Markdown pipes in the `total G N` table entry can break table rendering. | Use `\(\lvert G\rvert\)` or escaped Markdown pipes. |

---

## 7.8 Recommended release-facing statement

The following is a concise replacement for the central proof-boundary description:

> Lean 4.35.0 proves `familyJ : FoldEnvelope.Family FoldChart.J_budget` at the fixed chart budget \(J_{\mathrm{bud}}=4(4\cdot10^{26}+1)^{10^6}\). Consequently, the root theorem `everyLength` supplies an AP-free indicator on \([0,N)\) for every positive integer \(N\), at the least positive scale \(t\) with \(N\le2^{1020s^2t^2}\), satisfying \(N\le204J_{\mathrm{bud}}t\,2^{80st}|G|\). The root theorem `eventual` supplies, for every \(N>2^{1020s^2(204J_{\mathrm{bud}}+80s+3)^2}\), natural witnesses \(E,U\) and such an indicator satisfying \(2^E<N\), \(10000^2U^2<25049^2E\), and \(N\le2^U|G|\). The audited root declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Elementary written comparisons give \(C_{4c}\le2.5049\) from `eventual` and the slightly stronger \(C_{4c}\le80/\sqrt{1020}\) from `everyLength`. The separate varying-block argument in the manuscript gives \(C_{4c}\le\sqrt{8\log_2(6250/3629)}<2.50484990842\). The real logarithmic comparisons, limsup arguments and varying-block optimization remain outside the displayed Lean endpoints. All stated bounds on \(C_{4c}\) are upper bounds. No claim of optimality, matching lower bound or solution of Erdős Problem #142 is made.

## 7.9 Verdict

**ACCEPT WITH CORRECTIONS.** The reviewed Lean root declarations faithfully establish the unconditional discrete Family J result at the advertised chart budget, with the correct positive-length and strict eventual-length conditions, support convention, progression-free predicate and integer inequalities. The supplied statement-matching and axiom logs support the intended theorem-type correspondence and absence of an admitted family premise, subject to the shared-environment and independent-replay qualifications above. The advertised \(C_{4c}\le2.5049\) deduction is mathematically valid, and the sharper varying-block coefficient is correctly distinguished as separate written mathematics. Before release, correct the false capacity equality, remove the overly restrictive “and no more” claim by acknowledging the \(80/\sqrt{1020}\) consequence of `everyLength`, repair the incorrect attribution of `strictMargin`, and qualify the independent-verification claims according to their available receipts. I found no statement-level defect requiring rejection of Alex Donahue's unconditional discrete endpoint or withdrawal of the advertised upper bound.