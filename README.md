# 3D Translative Packing Density of the Regular Tetrahedron (`δ_T(T) ≤ 0.367565074`) — Lean 4 (`v4.36.0`) Palomar Package (`v1.0.1`)

Self-contained **Lean `v4.36.0` / Mathlib `v4.36.0`** formalization by Anders Houlberg proving the upper bound
$$\delta_T(T) \le \frac{367565074}{1000000000} = 0.367565074$$
for the 3D translative packing density of the regular tetrahedron $T \subset \mathbb{R}^3$, strictly improving the master's-thesis bound of Alexander Pütz (University of Cologne, 2016, `0.368333384`, recorded in Maria Dostert's 2017 dissertation, Section 3.4.4, Table 3.3, printed p. 87 / PDF p. 97, Ref. 64) and the published bound of Dostert, Guzmán, de Oliveira Filho, and Vallentin (*Discrete Comput. Geom.* 58, 2017, `0.374568355`, `arXiv:1510.02331`), and closing `96.98%` of Dostert et al.'s gap to the conjectured optimal density `18/49 ≈ 0.367346939` (Talata 1999, Conjecture 4.2; Zong 2014, `arXiv:1208.0420`).

Repository: `https://github.com/joangorting/ainders-tetrahedron-translative-palomar` (release tag `v1.0.1`).

## Target Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| Theorem | Statement | Axioms |
|---|---|---|
| `Tet.upper_bound` | `deltaT ≤ (367565074 : ℝ≥0∞) / 1000000000` | `propext`, `Classical.choice`, `Quot.sound` |
| `Tet.tet_beats_prior_records` | `deltaT ≤ 367565074 / 1000000000 ∧ deltaT < 368333384 / 1000000000 ∧ deltaT < 374568355 / 1000000000` | `propext`, `Classical.choice`, `Quot.sound` |

- **Zero `sorry`** in `Solution.lean` and all imported `Tet.*` modules (only the two intended stubs in `Challenge.lean`).
- **Zero `native_decide`**, zero `ofReduceBool`, zero floating-point arithmetic (`Float`), zero `unsafe`/`partial`/`extern`.
- **100% `module` headers** across all 38 `.lean` files (`Challenge.lean` is 72 lines / 3,153 bytes and imports only Mathlib; `Solution.lean` does not import `Challenge.lean`; max file length is `1,295` lines in `Tet/BernsteinTree.lean`).
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`).
- **License:** `CC-BY-NC-SA-4.0` (see `LICENSE`).
- **Manifest integrity:** `SHA256SUMS.txt` covers the exact 45 payload files of this repository (46 files total including `SHA256SUMS.txt`, excluding `.lake` and `.git`). All `38/38` `.lean` files and `43/45` non-doc files are 100% SHA-256 byte-identical to the audited RC1 manifest (`90930f250c5d9bf9253d7a89021c0dc3eec4d976d49cd3bc04e568823f559e48`).

## Proof Architecture
- `Challenge.lean` / `Tet/Defs.lean`: Textbook definitions of `T` (regular tetrahedron), `Packing X` (arbitrary translative packings permitting boundary contact, with no periodicity, countability, or measurability assumption on `X`), `upperDensity X` (origin-centered Euclidean-ball upper density, which yields the same supremum `deltaT` over all packings as the moving-center convention of Dostert et al.), and `deltaT` (supremum over all packings).
- `Tet/HermiteFourier.lean`, `Tet/CohnElkies.lean`, `Tet/Geometry.lean`, `Tet/PackingBound.lean`: 3D Gaussian–Hermite Fourier transform, 3D Poisson summation, 3D Cohn–Elkies linear programming bound for arbitrary (non-periodic) packings, `volume T ≤ 8/3`, and `T - T` exterior characterization for physical displacement $d \in \mathbb{R}^3$ (`max(|d_i|) ≥ 2` or `|d_0|+|d_1|+|d_2| ≥ 4`), mapped to scaled sorted chart coordinates $y = \operatorname{sort}((21/20)|d|)$.
- `Tet/CholeskyNat.lean`, `Tet/CertW1..3.lean`, `Tet/GramCore.lean`, `Tet/GramW.lean`, `Tet/Kronecker.lean`, `Tet/CheckGram1..3.lean`, `Tet/PolyIdentities.lean`: Pure GMP-`Nat` PSD verification of all 10 `W_int` irrep blocks (`S = 2^40`, 342 rows total) via a scaled Cholesky approximation with an exact integer diagonal-dominance check on the symmetric residual ($E = 2^{80} W - 10^{14} R R^\top$) + 54 1D-Kronecker polynomial identities (27 Gram checks at `W = 2^115` and 27 Hermite-to-monomial checks at `W = 2^105`) proving $\widehat{f}(u) \ge 0$ everywhere on $\mathbb{R}^3$ and exact origin values $f(0), \widehat{f}(0)$.
- `Tet/BernsteinNat.lean`, `Tet/BernsteinTree.lean`, `Tet/BernBridge.lean`, `Tet/CertExt1*.lean`: Checkpointed degree-15 pure GMP-`Nat` Bernstein subdivision tree (143 splits: 52 radial + 91 zero-transpose angular, 144 strictly negative leaves) proving $P(y) < 0$ (hence $f(x) < 0$) on Chart 1 ($y_0 \ge 21/10$).
- `Tet/Chart2Core.lean`, `Tet/CertExt2*.lean`: Zero-split 5-pass 1D-binomial exact 3D-simplex negativity proof verifying all 5,456 degree-30 simplex coefficients of $20^{30} P(y(\lambda))$ are strictly negative (hence $P(y) < 0$ and $f(x) < 0$) on Chart 2 ($y_0 < 21/10$, $y_0 + y_1 + y_2 \ge 21/5$).
- `Tet/Main.lean` / `Solution.lean`: Final assembly proving `Tet.upper_bound` and `Tet.tet_beats_prior_records`.

## Build and Verification Commands

```bash
# 1. Verify repository manifest
shasum -a 256 -c SHA256SUMS.txt

# 2. Fetch Mathlib cache (optional, speeds up setup)
lake exe cache get

# 3. Strict zero-warning build of library and Solution (Challenge has 2 intended stubs)
lake --wfail build
lake build Challenge

# 4. Lean kernel fresh replay
lake env leanchecker --fresh -v Solution
```

Note on verification and review scope: No independent external human mathematical peer review was completed prior to submission. Pre-submission checks comprise Anders Houlberg's project oversight and local clean-build multi-kernel verification (`lake --wfail build`, `#print axioms`, `leanchecker --fresh`, single target-verified `Solution` `leanexport` replayed by `nanoda_bin` and `con-ron --verified --jobs=2`, local unsandboxed `comparator` diagnostic, standalone `rfl` definition-fidelity check, and 6/6 positive/negative controls) plus four rounds of isolated zero-prior-context automated blind auditing (`gpt-6.3-astra`, `xhigh`; final RC1 round passing with `0` blockers and `0` major findings). Palomar's own Linux `x86_64` `bwrap`-sandboxed `lake comparator` verification (with `enable_nanoda: true` and `con-ron --verified`) and automated editorial review take place prior to the registration decision and are separate from pre-submission review.
