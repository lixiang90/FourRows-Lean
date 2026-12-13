# Upstream sources and scope of verification

[OpenAI Math, Lean subtree](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` supplies the transcendence results. [LICENSE.openai](LICENSE.openai) is the Apache 2.0 license distributed with those sources. The archive holds the original Git blobs under `lean/`, with that prefix removed. It contains 4,054 Lean modules, `lean-toolchain`, `lake-manifest.json` and `LICENSE`. No compiled code is bundled. [upstream.sha256](upstream.sha256) lists the raw module digests. The archive SHA-256 is

```text
9a572dad33987b1d9f337a0b31faf5e99bd0ba57f648889a6fa3b269e63c8664
```

[prepare.py](../prepare.py) checks this digest, reads the source import graph, verifies the toolchain and package pins and checks the resulting raw source manifest. Alternatively, run `python prepare.py /path/to/math` to read the same version directly from a Git clone containing the commit. That option verifies the Git tree and the blob identifiers. In both modes the script writes under the project root and refuses to replace conflicting local sources. In a separate clean checkout `python prepare.py --original` expands the untouched sources. The verification record here covers the default memory-saving configuration. The unmodified configuration may require substantially more memory.

## Changes applied during preparation

The ZIP always contains the original source. The generated `OAI/` tree used for the audit retains 4,044 byte-identical files. The other ten are modified as follows. Paths below start at `OAI/NumberTheory/Transcendence/`. The patch files and templates are modifications to the corresponding OpenAI Lean sources under the same [Apache 2.0 license](LICENSE.openai).

| Module | Modification |
|---|---|
| `Deep/Absolute/PPOmegaAction` | Omit the complete declarations `trunc_preserves` and `snTruncate_zero`, neither used by the proof. |
| `Deep/Relative/ChartModel` | Omit the unused declaration `toBundle_apply`. |
| `Deep/Absolute/PPProjective` | Factor the comparison through [HyperView.lean.in](../adapt/HyperView.lean.in) before specialization. |
| [Geo/Katz/Fiber](../adapt/Fiber.patch) | Prove the compatibility of the maps on general charts before substitution. |
| [Geo/Deligne/MixedLog](../adapt/MixedLog.patch) | Factor the comparison with constant maps on sheaf coefficients. |
| [Deep/Frob/Evaluation](../adapt/Evaluation.patch) | Separate transport from evaluation in the reindexing step. |
| [MumfordTate/M/MarkMarkerSpread](../adapt/MarkMarkerSpread.patch) | Establish the marked and affine compatibilities separately. |
| [Deep/Absolute/UnitComparison](../adapt/UnitComparison.patch) | Move the log class to a general differential space. Replace the standalone `sn_matches` step with a private proof of the equality needed by `witness_single`. |
| [Deep/Frob/RelayEval](../adapt/RelayEval.patch) | Use a transparent identity `asCoeffs304` and prove compatibility with reindexing before specialization. |
| [Deep/Relative/Reflect](../adapt/Reflect.patch) | Use the corresponding identity for the restriction comparison. |

The three omitted declarations are outside this check. The source transformation adds no axiom to supply them. Hashes of the three direct transformations are in [prepare.py](../prepare.py), with the other seven input and output hashes in [proofs.json](../adapt/proofs.json). [verify.py](../verify.py) checks the entire generated tree and the axiom dependencies of the named results. These checks apply to the statements in [Audit.lean](../Audit.lean), independently of the scope of OpenAI's own [Comparator statements](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md).

[Lean 4.34.1](../lean-toolchain) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) are fixed by this project's toolchain and [manifest](../lake-manifest.json). Lake uses `.lake/pinned` for package sources. With `--mathlib-cache` the preparation script copies auxiliary package artifacts unpacked under the default cache path into the corresponding package build directories.
