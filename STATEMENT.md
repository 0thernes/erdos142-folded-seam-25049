# Formal Statement, Evidence Map, and Falsification Protocol

**Package:** `0thernes/erdos142-folded-seam-25049` · **Version:** `v1.1.0` (release `v1.1.0`, DOI [10.5281/zenodo.25855211](https://doi.org/10.5281/zenodo.25855211); previous release `v1.0.2`) · **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`) · **Date:** 1 January 2027

> **Scope notice.** Unrefereed, computer-assisted research package prepared with substantial AI assistance (Codex and ChatGPT Dot). No independent human peer review is claimed. In v1.1.0 the hypothesis `FoldEnvelope.Family J` is proved in Lean at the chart budget (`familyJ`), so the discrete integer endpoint is formalized with only its length conditions. The passage from that endpoint to $C_{4c} \le 2.5049$ is an elementary written comparison, and the preprint's geometric arguments are not formalized end to end. This is an **upper bound** on $C_{4c}$ only; it does not claim optimality and does not solve Erdős Problem #142.

---

## 1. Precise Mathematical Statement

Let $r_3(N)$ denote the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ containing no nonconstant three-term arithmetic progression $x + z = 2y$ ($x \neq z$). Define the binary Behrend constant ([Tao optimization constant 4c](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md)):

$$C_{4c} := \limsup_{N \to \infty} \frac{\log_2\!\bigl(N / r_3(N)\bigr)}{\sqrt{\log_2 N}}.$$

**Main Claim (Upper Bound on $C_{4c}$).** For every sufficiently large integer $N$, there exists a subset $G \subseteq [1, N]$ containing no nonconstant three-term arithmetic progression such that

$$|G| \ge N \cdot 2^{-2.5049\sqrt{\log_2 N}},$$

and therefore

$$C_{4c} \le 2.5049.$$

**Exact Rate and Limiting Enclosure.** The folded-seam construction uses the certified rational acceptance-rate parameter $\lambda = 3629/6250$, cut $253/360$, and activation $1016/2375$. The upper-bound coefficient obtained by its written limiting optimization is

$$C_{\mathrm{lim}} = \sqrt{8 \log_2\!\left(\frac{6250}{3629}\right)},$$

which satisfies the rigorously certified rational enclosure

$$2.50484990840 < \sqrt{8 \log_2\!\left(\frac{6250}{3629}\right)} < 2.50484990842 < 2.5049.$$

The lower endpoint $2.50484990840$ is an enclosure on the limiting coefficient of this specific construction; it is **not** a lower bound on $C_{4c}$.

**Exact Integer Form (Lean Endpoint).** For fixed $J > 0$ and $s = 1{,}000{,}000$, the general theorem assumes the hypothesis `FoldEnvelope.Family J`. At the chart budget $J = J_{\mathrm{bud}} = 4A_*^s$, with $A_* = 4J_0^2+1$ and $J_0 = 10^{13}$, that hypothesis is the theorem `familyJ`. So, with no family hypothesis, for every integer $N > \mathrm{cap}(204 J_{\mathrm{bud}} + (80 s + 3))$ there exist natural numbers $E, U$ and a 0/1 indicator $G$ with no nonconstant three-term arithmetic progression, supported on $[0, N)$, such that

$$2^E < N, \qquad 10000^2 U^2 < 25049^2 E, \qquad N \le 2^U \cdot |G|.$$

---

## 2. Explicit Hypotheses and Proof Boundary

| Obligation | Status | Where addressed |
| --- | --- | --- |
| Fixed-chart parameters, signed invariant, mixed-carry exclusion | Human/AI preprint argument | `Folded-Seam.pdf` §§1–4, `Odd-Grid.pdf` |
| Geometric, volume, discrepancy, and transfer arguments | Human/AI preprint argument | `Folded-Seam.pdf` §§5–8, `Odd-Grid.pdf` |
| Off-plateau ordinary residual $> 10^{-6}$ on 3,525 intervals | Exact rational Python (`Fraction`), dual paths | `exact/verify.py`, `exact/one.py`, `exact/compare.py` |
| Folded marked return $> 3629/6250 + 7/100000$ on 26 pieces | Exact rational Python (`Fraction`), dual paths (0 diff) | `exact/verify.py`, `exact/one.py`, `exact/compare.py` |
| Rational enclosure $2.50484990840 < \sqrt{8\log_2(6250/3629)} < 2.50484990842$ | Exact 18-term odd series + tail bound | `exact/compare.py`, `exact/controls.py` |
| Exact integer margin $10000^2(80s+3)^2 < 25049^2 \cdot 1020 s^2$ | Lean 4.35.0 kernel proof (`decide +kernel`) | `lean/BinaryBound.lean` (`FoldBinary.strictMargin`) |
| Exact comparison $8 \cdot 7843/10000 < (25049/10000)^2$ for the limiting coefficient | Exact rational Python | `exact/compare.py` |
| Every-length selection & integer eventual bound | Lean 4.35.0; general theorems assume `FoldEnvelope.Family J`, discharged at the chart budget by `familyJ` | `lean/FamilyJ.lean` (`everyLength`, `eventual`), from `lean/Envelope.lean` and `lean/BinaryBound.lean` |
| Discharge of `FoldEnvelope.Family J` from the chart & table | **Proved in Lean at $J = J_{\mathrm{bud}}$** (v1.1.0) | `lean/FamilyJ.lean` (`familyJ`), from `FoldFinish.rows` via `FamilyJ.family_of_rows` |
| Elementary real-log step from integer inequalities to $C_{4c} \le 2.5049$ | Preprint supplement | `Binary-Bound.pdf` |

---

## 3. Evidence Map

### 3.1 Exact Rational Verification
- **Shared certificate:** `exact/table.json`, SHA-256 `a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2`.
- **Path 1 (`exact/verify.py`):** Chord bound on 3,525 off-plateau ordinary cells (global lower residual $\approx 1.31839 \times 10^{-6} > 10^{-6}$) and polygon subdivision + divided differences on 26 folded pieces (marked return surplus $\approx 8.45649 \times 10^{-5} > 7 \times 10^{-5}$).
- **Path 2 (`exact/one.py`):** One-dimensional exact primitives and tangent ordinary lower bound ($\approx 1.39274 \times 10^{-6} > 10^{-6}$).
- **Cross-check (`exact/compare.py`):** Requires exact rational equality (`difference = 0`) across all four return terms, total residual, and low/high angular folds. Both paths read the same `exact/table.json` and chart, so they verify arithmetic consistency rather than independent geometric derivation.

### 3.2 Scoped Lean 4.35.0 Kernel Checks

**v1.1.0 Family J proof.** `lean/FamilyJ.lean` and 46 supporting modules, written by ChatGPT Dot, are added in v1.1.0. 45 are byte-identical to Dot's sources; `FoldShort.lean` and `FoldWitness.lean` differ only in line endings (CRLF changed to LF). The 22 Lean source files of v1.0.x are unchanged, and `lean/Envelope.lean` still has SHA-256 `6808661a850015843fd6bc32d58ed3eac37be7706b280f24d86e83f98fd70a56`.

- `familyJ : FoldEnvelope.Family FoldChart.J_budget` — axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `everyLength` — for every $N > 0$, at the least positive covering scale; axioms as above.
- `eventual` — for every $N > \mathrm{cap}(204\,J_{\mathrm{bud}} + 80s + 3)$; axioms as above.
- Statement matching: `comparator/StatementChallenge.lean` restates the three theorems with `sorry`, importing only the modules that define their vocabulary. `comparator/StatementMatch.lean` checks that each proved theorem equals the challenge theorem by `rfl`, which requires definitionally equal statements. All three succeed. The negative control with 25048 in place of 25049 fails with a type mismatch. See `checks/family-j/`.
- Lean 4.35.0 Comparator (`lake comparator`) also accepted the solution, run with its sandbox disabled, and rejected the same negative control. Supporting evidence only.
- A second kernel, nanoda, checked 7,181 of 7,307 declarations (about 98%); the other 126 ran out of memory, which is not a rejection.

**v1.0.x scoped checks, unchanged:**
- **Toolchain:** Official Lean `4.35.0` Linux x86-64 release (no Mathlib, no external Lake packages).
- **Audited target list:** 116 declarations in `endpoints.txt` (main group) and 5 declarations in `binary/endpoints.txt` (binary group) — 121 audited targets, not 121 separate theorems.
- **Key declarations:**
  - `FoldBinary.strictMargin` (`lean/BinaryBound.lean`) — axioms: none.
  - `FoldEnvelope.everyLength` (`lean/Envelope.lean`) — axioms: `propext`, `Classical.choice`, `Quot.sound`; assumes `FoldEnvelope.Family J`.
  - `FoldBinary.eventual` (`lean/BinaryBound.lean`) — axioms: `propext`, `Classical.choice`, `Quot.sound`; assumes `FoldEnvelope.Family J`.
- **Independent machine replay (31 December 2026, NOT human review):** Replayed on a separate Linux box against `v1.0.0` (`a152d44`). Both `leanchecker` and `nanoda_bin` accepted all 121 endpoints (116/116 main, 5/5 binary), all 121 axiom lines matched, and both negative controls (which intentionally omit `Classical.choice`) were rejected.

### 3.3 Preprint and LaTeX Sources

The revised preprint, version 1.1 (1 January 2027), agreed by OppenGrok and ChatGPT Dot, is in `docs/paper/`: `Folded-Seam.tex` (10 pages), `Odd-Grid.tex` (6 pages), `Binary-Bound.tex` (1 page), with PDFs and `PAPER-REVIEW.md`.

**v1.0.0 sources, as attached to the earlier GitHub releases:**
- `Folded-Seam.pdf` / `Folded-Seam.tex` (10-page main preprint; SHA-256 `41796c875a98bec2a34aed5cd3f5cf5989499f98c87fa896e7a3c454a745e881`)
- `Odd-Grid.pdf` / `Odd-Grid.tex` (6-page discrete appendix; SHA-256 `bf9cf8852e3a5462bf9ecf99819435dfd720ada9b68fa30c3cebda9229d48fb3`)
- `Binary-Bound.pdf` / `Binary-Bound.tex` (1-page binary supplement; SHA-256 `7c1d36cecdec83c92551dbedbcfd78754e5b61149e1bf6411b83460d579a5f82`)
- `Folded-Seam-Preprint-v1.0.0.zip` (all PDFs and LaTeX sources, CC BY 4.0; SHA-256 `28cadcdd68ed39fc13409fbd24024401320893bdbe5283652bcee421b368ceb5`)

---

## 4. Falsification Protocol

### 4.1 What Observation Would Refute This Package
Any of the following concrete observations refutes either the package integrity or the claimed upper bound:
1. **Manifest failure:** `sha256sum -c SHA256SUMS` fails on any tracked file, or `exact/table.json` does not hash to `a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2`.
2. **Rational discrepancy:** `exact/compare.py` reports any nonzero exact rational difference between `verify.py` and `one.py`, or fails either acceptance threshold (ordinary residual $\le 10^{-6}$ or marked residual $\le 7 \times 10^{-5}$).
3. **Negative control pass:** Any of the six deliberately corrupted controls in `exact/controls.py` is accepted instead of rejected.
4. **Lean kernel failure:** `replay-lean.sh` fails under official Lean 4.35.0 (`leanchecker` or `nanoda_bin`), introduces any unapproved axiom (`sorryAx`, custom axioms), or accepts a negative control omitting `Classical.choice`.
5. **Mathematical gap in steps outside Lean:** A counterexample or unrepairable flaw in the preprint's fixed-chart mixed-carry exclusion (§§1–4), discrepancy/volume transfer (§§5–8), or the written comparison from the integer endpoint to $C_{4c} \le 2.5049$. A mismatch between the Lean definitions of the chart and the paper's chart would also undermine the formal claim.
6. **Family J replay failure:** `lake build` fails, `comparator/StatementMatch.lean` fails or reports an axiom outside `propext`, `Classical.choice` and `Quot.sound`, or its negative control is accepted.

### 4.2 Concrete Replay Commands and Expected Outputs

**Exact arithmetic (Bash, GNU coreutils, Python 3.12 standard library only):**
```sh
sha256sum -c SHA256SUMS
bash replay-exact.sh
```
Expected key output lines:
```text
table.json: OK
table sha256 a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2
off-plateau intervals 3525 certified residual > 1/10^6, positive test function
PASS exact marked return > rate + 7/100000
one first exact rational difference = 0
two second exact rational difference = 0
three third exact rational difference = 0
four fourth exact rational difference = 0
res res exact rational difference = 0
low fold and high fold each matched exactly
2.50484990840 < limiting coefficient < 2.50484990842
PASS second scale gate
EXACT log2(6250/3629) < 7843/10000; 8*7843/10000 < (25049/10000)^2 < (2505/1000)^2
```
Exact fraction hashes printed by `exact/compare.py`:
- `255e08698cb956cea9477922ccb53d2ffec90012bc2906cede9b4a81385692cf`
- `248ae8b90076370aa854bedef759823ffb6dfcde42971931b43bd13dd69f0241`
- `6721a732971078412083ed7637a61cd4f9e7c3e3546cc6922c02320034531c64`
- `0489a099216107efa12f946b196ca641543510315873eec5215c5766b23e3218`
- `92754373b8552dc8f83755c06902b092766b3364cd635e2454894a1a2cc0cd22`

**Family J replay, v1.1.0 (Lean 4.35.0 with Lake):**
```sh
bash replay-family-j.sh
```
Expected: `lake build` succeeds; the three statement-match examples in `comparator/StatementMatch.lean` are accepted; each of `familyJ`, `everyLength` and `eventual` uses only `propext`, `Classical.choice` and `Quot.sound`, which the script enforces; the negative control `comparator/StatementMatchNegative.lean` is rejected with a type mismatch; last line `RESULT: PASS`. Recorded run: `checks/family-j/replay-family-j.log`.

**Scoped Lean 4.35.0 kernel replay of v1.0.x (Linux x86-64 with official Lean 4.35.0 extracted at `MESH_DIST`):**
```sh
MESH_DIST=/absolute/path/to/lean-4.35.0-linux bash replay-lean.sh
```
Expected result: exit code `0`, all 116 main endpoints and 5 binary endpoints accepted by both `leanchecker` and `nanoda_bin`, and both negative controls rejected.

### 4.3 The Six Negative Controls (`exact/controls.py`)
All six deliberately corrupted inputs must be rejected (see `checks/rejections.txt`):
1. `rejected: spike` — localized spike corruption injected into the certificate table.
2. `rejected: wrong jump` — altered activation jump at the seam.
3. `rejected: zero entry` — zeroed certificate entry.
4. `rejected: missing mesh cut` — removed required mesh cut.
5. `rejected: too much rate` — inflated target rate beyond certified return.
6. `rejected: missing seam` — removed seam fold contribution.

### 4.4 How to Report a Failure
Open an issue on [`0thernes/erdos142-folded-seam-25049/issues`](https://github.com/0thernes/erdos142-folded-seam-25049/issues) containing:
1. Release tag and commit SHA (e.g., `v1.0.1`).
2. Exact command run and environment (OS, Python / Lean versions).
3. Input SHA-256 digest (`sha256sum exact/table.json`).
4. Full actual output or error trace.
5. The first violated hypothesis, inequality, or preprint section.
