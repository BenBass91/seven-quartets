# Reproduce the audit

Run these POSIX shell commands in a fresh clone with full history on the audit branch. Use Python 3.10 or later, Git, and Lean through elan. The runs here used Python 3.12 and Lean 4.26.0 on Linux. The [alternative argument](unverified/) is unverified and is excluded from every mathematical test.

```sh
git clone -b audit/proposition-3-3 https://github.com/BenBass91/seven-quartets.git
cd seven-quartets
git cat-file -e 94a0cdf5e35540c0782745e3646acb527342f244^{commit}
git cat-file -e f81908905fc185f77dd78cde8597858a9dbb9f5f^{commit}
(cd General/Audit && sha256sum -c SHA256SUMS)
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The checksum file covers file integrity only. All subsequent commands start at the root of this checkout. Use a new output directory for each run.

## 1. Exact finite examples

```sh
A=General/Audit
mkdir -p ../quartet-runs
python3 -B "$A/exact/printed.py" . > ../quartet-runs/printed.txt
python3 -B "$A/exact/controls.py" > ../quartet-runs/controls.txt
python3 -B "$A/exact/stress.py" 6 > ../quartet-runs/stress.csv
diff -u "$A/evidence/printed.txt" ../quartet-runs/printed.txt
diff -u "$A/evidence/controls.txt" ../quartet-runs/controls.txt
diff -u "$A/evidence/stress.csv" ../quartet-runs/stress.csv
```

The [printed examples](exact/printed.py) compare all 147 integer entries in the order-seven TeX source and its data file. The program checks a size bound to keep its integer-valued binary64 calculations exact. It verifies the Gram diagonals, 72 relabellings and 36 pairs meeting both complex examples. Universal sufficiency requires the full-group argument.

The [stress test](exact/stress.py) uses a second construction with rational orthogonal blocks. Two Householder transformations on each free side produce a real example. A rank-one phase change on each side then produces a complex example. With M = 2⁸⁰ the phase is (M+i)/(M−i). The program checks the nonzero Frobenius displacement is less than 4/M and the entire top-tail block is unchanged. Row and column unitarity, support, dependence by minors, the determinant rule and quartet signs are checked with integer arithmetic. Group indices in the CSV start at 1.

The [controls](exact/controls.py) compare a second product formula, test the effect of a tolerance and reject a damaged norm, a wrong index set and a mislabelled support. Each row of the stress CSV is a single pair of examples. Density allows realizations with extra hits.

## 2. Lean replay and statement checks

Follow the [project setup](../README.md) to install elan. Obtain the pinned library cache and run the audit.

```sh
(cd General && lake --no-cache exe cache get $(sed -n 's/^import //p' Quartets.lean))
python3 General/Audit/lean/reproduce.py . ../quartet-runs/lean
```

[reproduce.py](lean/reproduce.py) reads the release and the original Bridge.lean directly from the two Git commits above. It checks hashes, excludes the existing local project build directory and compiles in a fresh directory against the pinned libraries. It runs the release checker, builds Quartets, calls [Replay.lean](../Replay.lean), then builds Inspect, Bridge and RankAudit. Warnings are errors. Compare the [input hashes](evidence/formal/inputs.txt), [replay](evidence/formal/kernel.log) and [rank results](evidence/formal/RankAudit.log).

## 3. External check with Nanoda

This step also requires Rust with Cargo and a C toolchain. Rust 1.92.0 was used for the recorded run. The release sources of both external tools below were unmodified at the pinned commits.

```sh
git clone https://github.com/leanprover/lean4export.git ../quartet-runs/exporter
git -C ../quartet-runs/exporter checkout --detach 3e1cdfe206ec3f54bae4a548d814ce9b2c1bb43d
(cd ../quartet-runs/exporter && lake build lean4export)
git clone https://github.com/ammkrn/nanoda_lib.git ../quartet-runs/nanoda
git -C ../quartet-runs/nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd ../quartet-runs/nanoda && cargo build --release --locked)
python3 General/Audit/lean/reproduce.py . ../quartet-runs/checked \
  --exporter ../quartet-runs/exporter/.lake/build/bin/lean4export \
  --nanoda ../quartet-runs/nanoda/target/release/nanoda_bin
```

The [configuration](lean/checker.json) identifies the 16 exported theorems. Missing names or disallowed axioms cause an error. Nat and String extensions are enabled. The [statement listing](evidence/formal/checked-statements.txt) omits proof terms for readability. Nanoda checks the proof terms in the export. The run accepted only propext, Classical.choice and Quot.sound. Compare the [export digest](evidence/formal/export.txt) and [checker output](evidence/formal/nanoda.log).

The [negative control](lean/negative_control.py) replaces just the proof term of RankAudit.rank33 with Nat on a disposable copy. The [recorded rejection](evidence/formal/negative-control.log) is expected. The script requires a failed definitional equality check. Thread identifiers can vary. A valid export is checked first. Both exports are temporary files.

## 4. Optional supplementary replay

The [stock Lean4Lean run](evidence/stock-checker/status.txt) ended with a segmentation fault. The exact cause remains undetermined. The [patch](lean/cleanup.patch) omits two explicit memory-release calls after replay. It changes no type-checking rules. Use a disposable checkout and one process per module.

```sh
git clone https://github.com/digama0/lean4lean.git ../quartet-runs/lean4lean
git -C ../quartet-runs/lean4lean checkout --detach 0d6dfc0e13426ec9ec98ac2cd178b86edfe9bea9
git -C ../quartet-runs/lean4lean apply "$PWD/General/Audit/lean/cleanup.patch"
(cd ../quartet-runs/lean4lean && lake build lean4lean)
python3 General/Audit/lean/reproduce.py . ../quartet-runs/all \
  --exporter ../quartet-runs/exporter/.lake/build/bin/lean4export \
  --nanoda ../quartet-runs/nanoda/target/release/nanoda_bin \
  --lean4lean ../quartet-runs/lean4lean/.lake/build/bin/lean4lean
```

The patched run replays [Quartets](evidence/formal/lean4lean-Quartets.log), [Bridge](evidence/formal/lean4lean-Bridge.log) and [RankAudit](evidence/formal/lean4lean-RankAudit.log) with their imports trusted. Lean reports local constants. Lean4Lean counts declaration additions, including inductive groups. Nanoda counts the exported dependency closure. See the [run summary](evidence/run.log).

## Reproducibility limits

The recorded run reused pinned compiled imports. Some downloads used relaxed TLS validation after a proxy certificate error. The input files were compared against [GitHub blob IDs](evidence/github-blobs.tsv), and Rust crates were checked against their lockfile checksums and built offline. For a separate supply-chain check, use your own trusted downloads and toolchain. No change to TLS settings is required by the commands above.

A machine check does not evaluate whether the paper asks the right question, whether the result is new, or whether exact classifications are stable under measurement error.
