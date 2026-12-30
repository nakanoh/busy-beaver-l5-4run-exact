外部定理依存: SELF-CONTAINED / 定数明示性: EXPLICIT

# Exact binary Busy Beaver shift counts with at most four runs

Hirofumi Nakano · Lean 4.36.0 · Mathlib v4.36.0 · Apache-2.0

For a blank-start binary machine with at most three direction changes, the maximum number of moves is as follows.

| Active states | Maximum $S_2(n,4)$ |
|---|---:|
| 1 | 1 |
| 2 | 6 |
| 3 | 14 |
| 4 | 25 |
| Prime $n\ge 5$ | $6n$ |
| Composite $n\ge 6$ | $6n+3$ |

For every prime $p\ge5$ the **only optimal run lengths** are
$(p-1,p,2p,2p+1)$ and $(p-2,p+1,2p,2p+1)$.
Both tables work for every odd state count at least five. For example, seven states give 42 moves with lengths $(6,7,14,15)$ or $(5,8,14,15)$. At an odd composite state count the two tables fall three moves short. No uniqueness of transition tables is asserted.

## Semantics and proof

The tape extends in both directions. State and symbol zero are the start and blank. A missing entry stops immediately. An instruction writes one symbol, moves by one cell and enters an active state or halts. The latter move counts. A run is a maximal nonempty interval of constant direction. Both initial directions are allowed.

[Model.lean](Model.lean) defines `Tab`, `Sweep`, `Runs`, `Achieves`, `S` and `Composite` exactly as in [L4 at 4f5d0ba](https://github.com/nakanoh/busy-beaver-l4-reversal-bounds/tree/4f5d0ba54a83c2ca461a6c09865b8971a052ea25). The maximum here is `S n 2 4`. The run budget is an additional restriction. [Bridge.lean](Bridge.lean) converts tables to the pinned machine type and proves that the halting number is the sum of the run lengths. It also proves surjectivity for the finite types.

1. [Near.lean](Near.lean) uses tape widths and disjoint state capacities to classify every execution of at least $6n$ moves for $n\ge4$. Outside the two displayed lists, the first two runs must have lengths $n-1,n+1$, and the third has at least $2n$ moves.
2. [Complete.lean](Complete.lean) preserves executed moves when filling missing entries. Only the fourth run may gain one final move. [Obstruction.lean](Obstruction.lean) proves the reset-period obstruction. A third sweep reading only blanks would contradict the blank-chain bound. Its required right-going one-entry leaves at most $n-1$ states for the terminal left-going chain. This yields a divisor $2\le c\le D<n$ of $n$, where $D$ is the terminal chain length. The fourth length $j$ of the completed execution satisfies $(j-1)\bmod c=D\bmod c$.
3. [OddMachines.lean](OddMachines.lean) verifies both tables by repeated blocks. [Exact.lean](Exact.lean) combines the construction with the divisor obstruction, giving both directions of the list characterization.
4. [Tiny.lean](Tiny.lean) gives the small tables. For two and three states, capacity bounds reduce longer traces to finite direction words. [Small.lean](Small.lean) proves the search sound. The finite goals use kernel reduction.
5. [Four.lean](Four.lean) excludes 26 moves by the forced words, blank-chain ranks and incompatible one-entries. The 27-move case follows from the L4 equality obstruction. Neither step enumerates four-state tables. The table with lengths $(3,5,8,9)$ attains 25.
6. [Construct.lean](Construct.lean) and [Bounds.lean](Bounds.lean) supply the composite case with proofs included. The maximum is attained using exactly four runs whenever $n\ge2$. With one state a turn is impossible.

## Checked endpoints

The namespace is `Reversal.L5.Verified`. [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) separately prove the same statements over a shared checked development. The comparator checks statement agreement, permitted dependencies and kernel acceptance. The two entry files share the mathematical proof.

| Endpoint | Claim |
|---|---|
| `simulation` | Tape semantics and halting count |
| `prime_value`, `optimal_lengths` | Prime formula and complete list characterization |
| `odd_tables` | Both specific tables run as claimed |
| `one_state`, `two_states`, `three_states`, `four_states` | Four small exact values |
| `four_exclusion` | Neither 26 nor 27 moves can occur with four states |
| `composite_value` | Composite formula |
| `exact_four`, `all_positive` | Attainment at full budget and complete classification |

## Reproduction

Use Linux with Bubblewrap and user namespaces, Git, Lean 4.36.0, Python 3.11 or newer and PyYAML. The [workflow](.github/workflows/verify.yml) loads the dedicated Bubblewrap AppArmor profile on Ubuntu 24.04 and probes the sandbox before verification. From the repository root in Bash run

~~~bash
set -euo pipefail
ulimit -s 262144
sha256sum -c SHA256SUMS
python3 scripts/verify.py metadata
python3 scripts/verify.py imports > imports.log
mapfile -t modules < imports.log
lake exe cache get "${modules[@]}"
lake --wfail build
lake env lean Audit.lean | tee axioms.log
python3 scripts/verify.py axioms axioms.log
lake env python3 scripts/verify.py leanchecker
lake comparator 2>&1 | tee comparator.log
python3 scripts/verify.py comparator comparator.log
~~~

The allowlist is `propext`, `Classical.choice`, `Quot.sound`. Each local Lean module is replayed in a fresh process. To regenerate the source manifest after staging changes, use `python3 scripts/manifest.py > SHA256SUMS`. CI checks the tracked tree except the manifest itself.

## Provenance

The source manuscript is L5-Breakthrough-02, `proof.md`, SHA256 `2ac69d4c522db9145fa48a6e190c086f98208c4dc2936d5e38db45f39cfc5050`. The manuscript and its finite data are unnecessary for kernel verification. The earlier L4 modules are carried over under Apache-2.0. [Upstream.lean](Upstream.lean) retains the original attribution for the extracted definitions with narrowed imports.

| Pinned source | Git blob |
|---|---|
| [Candidate](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/BusyBeaver.lean) | `397ce06a3c7b0fcf182a49f40708cc1823803c3d` |
| [Machine](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Computability/TuringMachine/BusyBeavers.lean) | `5dba204a9e4aea5c064f665855a125e35e864e10` |

### Literature and priority

Priority is undetermined. All primary literature without independent full-text verification is **UNVERIFIED**, including alternate editions, the prior L4 bibliography and the following items from the manuscript. None supplies a proof assumption.

- **UNVERIFIED** Hernich and Schweikardt, *Reversal Complexity Revisited*.
- **UNVERIFIED** bbchallenge Collaboration, *Determination of the fifth Busy Beaver value*.
- **UNVERIFIED** Machlin and Stout, *The complex behavior of simple machines*.
- **UNVERIFIED** Michel, *The Busy Beaver Competition* and *Busy beaver competition and Collatz-like problems*.
- **UNVERIFIED** Aaronson, *The Busy Beaver Frontier*.
- **UNVERIFIED** Skelet, *Reversal Turing machine*.
- **UNVERIFIED** *Visits, crosses, and reversals for nondeterministic off-line machines*.
- **UNVERIFIED** *Reversal Complexity Classes for Alternating Turing Machines*.

Copyright 2026 Hirofumi Nakano. See [LICENSE](LICENSE).
