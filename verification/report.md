**Verification passed.** The proof at [9fcc415bd0b091db52978c1d2f6295caea45ed05](https://github.com/lluiseriksson/jsp-000397-lean/tree/9fcc415bd0b091db52978c1d2f6295caea45ed05)
fully solves the specified statement of Erdős problem 491, catalogued as JSP-000397.
This is a pre-submission self-check dated 2026-12-12 UTC.

| Question | Judgment | Evidence |
| --- | --- | --- |
| Does the proof address the specified problem? | Yes | Exact declaration match and a second Lean statement with explicit binders. |
| Did the specified commit pass? | Yes | Clean build, explicit target checks and kernel replay all exited 0. |
| Does it fully solve the problem? | Yes | All positive coprime pairs, all gaps and the requested asymptotic conclusion are covered. |
| Does it meet the Lean completeness requirements? | Meets | Both checked declarations use only the three standard axioms. |

## Scope and provenance

The [catalog entry](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0301-0400.md#JSP-000397)
asks whether bounded consecutive differences force an additive arithmetic
function to be close to a logarithm. P. Erdős posed the question in *Some
unsolved problems* (1961), p. 237. E. Wirsing solved it in *A characterization
of log n as an additive arithmetic function*, Symposia Mathematica IV (1970),
pp. 45-57. See [problem 491](https://www.erdosproblems.com/491) and
[Wirsing's announcement, abstract 681-A21](https://www.ams.org/journals/notices/197011/197011FullIssue.pdf#page=68).

The requested specification is the [Formal Conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/491.lean).
The supplied file matched that revision in full. Direct retrieval of the
problem website returned HTTP 403. The correspondence check relies on the
pinned specification and catalog, with the original mathematical result
credited to Wirsing. It covers the two-sided gap bound in the question.
No assertion is made about formalizing every variant or reproducing the
historical paper line by line.

The proof repository is [lluiseriksson/jsp-000397-lean](https://github.com/lluiseriksson/jsp-000397-lean).
The selected commit was the tip of `main` when cloned at 07:50 UTC. A
detached checkout of the full SHA passed `git merge-base --is-ancestor HEAD origin/main`.
The [CI run](https://github.com/lluiseriksson/jsp-000397-lean/actions/runs/48949044805)
passed, including the axiom comparison. This review concerns a pinned source submission.
No awards PR or PR base/head was involved.

## Statement and coverage

For every $f:\mathbb N\to\mathbb R$ additive on positive coprime inputs,
if one real $C$ bounds $|f(n+1)-f(n)|$ strictly for all natural $n$, there
exists a real $c$ with $f(n)-c\log n=O(1)$ as $n\to\infty$.

The [declaration and proof](https://github.com/lluiseriksson/jsp-000397-lean/blob/9fcc415bd0b091db52978c1d2f6295caea45ed05/JSP000397/Erdos491.lean#L14-L19)
match the reference from `theorem erdos_491` through `:= by` byte for byte.
[Static evidence](static.json) records the source hashes. The local namespace
is `JSP000397`. A separate theorem, `Audit491.intended`, imports the root and
applies the target to an independently written expansion using Mathlib
definitions. Its source is in [evidence.json](evidence.json).

| Obligation | Lean correspondence | Result |
| --- | --- | --- |
| Domain and additivity | `ℕ → ℝ`, then two positive binders and `Nat.Coprime`. Complete additivity enters only as a derived property of an auxiliary function. | Full |
| Uniform consecutive bound | One existential real bound precedes the universal natural index. The proof weakens strict comparison to a non-strict one. It includes the gap at 0 and leaves the value at 0 free subject to this bound. | Full |
| Bounded error | One real coefficient and Mathlib's `Asymptotics.IsBigO` at `Filter.atTop` against the real constant one. | Full |

The proof of `JSP000397.wirsing` uses limits of normalized powers to obtain
a completely additive approximation. It then proves equality with a logarithm
by raising any nonoptimal lower slope. The final coprime iteration yields the
bounded remainder. The prime argument uses
[`positive_prime_density`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos491/PrimeDensity.lean)
and [`not_dense_affine_avoidance`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos491/DensityContradiction.lean)
from the earlier formalization. Its final theorem is outside the import graph.

## Reproduction and trust

The fresh checkout used Ubuntu 24.04 on x86_64, Lean 4.34.1
(`5045d0056413266e57c625dcd7c365b10e377c52`) and Lake 5.0.0-src+5045d00.
The run used the installed elan release binaries and the prebuilt Mathlib
cache supplied in the workspace. All nine manifest checkouts and the proof
submodule matched their pins before and after the checks, with no tracked
modifications. See [dependencies.json](dependencies.json). Cached toolchain
and Mathlib binaries are trusted.

A fresh unprivileged process used Landlock to restrict file access, with
write access confined to the run directory and the null device. Seccomp
blocked networking. A clean environment supplied an empty home and three
Lean worker threads. Limits included 48 GiB of address space, 512 MiB per
output file, 1800 seconds of CPU per process, a 30 minute outer timeout per
invocation and 300 seconds per audit command. The project build directory
was initially absent. The only untracked Lean source was added after the clean
build for the explicit statement test.

| Check | Result |
| --- | --- |
| `lake --wfail build` | Exit 0 in 60.386 seconds, including the default root and target. The submodule alone disables deprecation notices for legacy `if_pos` and `if_neg` names. |
| [Preflight](preflight.json) | Exit 0, ready for target checks, no issues. |
| [Target checks](result.json) | Exit 0, two of two passed, stable inputs, `standard_axioms_only`. The tool leaves semantic judgment to the reviewer. |
| `lake env leanchecker -v JSP000397 ErdosProblems.Erdos491` | Exit 0. Kernel replay of eight project modules, thirteen dependency modules and the bridge against their imports. |

The [audit script](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/skills/lean-verify/scripts/audit.py)
ran `preflight` and `run` on [targets.json](targets.json). Each target had
an explicit module build, source check and generated file containing
`#check`, `#print` and `#print axioms`. The transitive lists were identical.

```text
'JSP000397.erdos_491' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit491.intended' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Source review and a scan of all 21 project and submodule files in the import
graph found no placeholders, native decision procedures or additional axioms.
Kernel replay uses Lean's own kernel. No external proof checker or independent
human certification was used. This report addresses proof completeness only.

## Evidence layout

The original run directory was `/tmp/lean-verify-491-GCjr43S2`. Absolute
paths in the tool outputs identify that run. [evidence.json](evidence.json)
preserves raw log and harness contents under their relative paths.
The target manifest is the script's normalized copy. Script and manifest
hashes, full arguments, exit codes, log hashes and durations appear in the
result files.

To repeat the check, follow the [build instructions](https://github.com/lluiseriksson/jsp-000397-lean/blob/9fcc415bd0b091db52978c1d2f6295caea45ed05/README.md#build-and-check)
at the checked commit in a fresh directory. After building, extract the
`AuditBridge.lean` entry to `JSP000397/AuditBridge.lean` in that checkout.
Set `project.root` in a copy of the manifest to the checkout's absolute
path. With the pinned script and manifest outside the checkout, run

```sh
python3 audit.py preflight targets.json --out preflight
python3 audit.py run targets.json --out check --lake "$LAKE" --timeout 300
```

Use the absolute Lake binary selected by `elan which lake` in the pinned
project for `LAKE`. Run the replay command above from the project root.
