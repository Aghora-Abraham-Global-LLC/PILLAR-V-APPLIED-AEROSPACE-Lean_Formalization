# Applied Relativistic Aerospace Systems: Plasma Communications, Autonomous Navigation, and Verified Numerics (Version 11.8, `v11.8-Quad-Final`) — Lean 4.36.0 Archive

- **Preprint DOI (Live, 2026-12-22):** `https://doi.org/10.5281/zenodo.25537794` (`v11.8-Quad-Final`, seal `SEAL_REG_TMD13_PILLAR_V_APPLIED_AEROSPACE_5C99641F97CB`, token `tmd13-ivc:2df2779af46efdf18fb157567c1c46c4798820804eb8aaed3df912deac886eb2`, manifest SHA-256 `81395fe7d961bf59a5e4ac7e1f54245ca3e47eedcd6d98c771fa392e8a8b1bc7`, artifact SHA-256 `63703b1635c37d06faa44865ef841c207c6df5cc45cc71a8cfcfde86f9fd7d9e`)
- **Software DOI (Live, 2026-12-23):** `https://doi.org/10.5281/zenodo.25570927` (`v11.8.0`) | **Lean DOI:** `null` (pending Zenodo deposit of this archive) | **TMD-Hash v13.0 Spec:** `https://doi.org/10.5281/zenodo.25446698` (preprint-only)
- **Kernel Audit:** **`137/137` `KERNEL_ONLY`** in `PillarV.lean` (82 `none`, 18 `propext`, 37 `propext+Quot.sound`; 0 `sorryAx`/`Classical.choice`/`ofReduceBool`/`trustCompiler`/`native_decide`/`bv_decide`; 0 warnings), **plus** standalone deterministic Pocklington certificate **`PillarVPocklington.lean`** proving `p_106 = 2^106 - 117` prime and `x^2 + 1` irreducible over `F_{p_106}` (`KERNEL_ONLY`, 0 warnings); both replayed via `lake env leanchecker`.
- **PillarV.lean SHA-256:** `d458f61e39834567f142a0d89b5f20f1f1b3fc3c7305367362afd202a9d8039f` (frozen to match live Preprint `25537794`)
- **Disjointness:** Flat prefixes `PillarV.pillar_v_*` and `PillarVPocklington.pillar_v_pock_*` (0 exact / 0 suffix overlap with Applied Purist Vol. V Lean `10.5281/zenodo.24526251` [137/137], `AutomataVol11.*`, `FiniteDimV11.*`, `SpdeV7.*`, `AppliedHodgeVol4.*`, `HodgeVol4.*`, `PuristSiliconCore.*`).

## Formalized Architecture (137/137 `PillarV` + `PillarVPocklington`, `KERNEL_ONLY`)

- **Family 1:** 7-Element Hexagonal CRPA Gram, MVDR, STAP, EWL & CRC-24Q (14, 7/2/5)
- **Family 2:** 4D Kustaanheimo-Stiefel, Gauge, Hopf `S^2` & `MBF20` (14, 2/2/10)
- **Family 3:** Artin Pure Braids `P_4`/`P_6`, Reduced Burau `B_3`/`B_4` & 5-State Anti-Zeno DFA (18, 12/4/2)
- **Family 4:** Dual-Solinas `p_106`, TMD-Hash v13.0 IVC-128, Universal `morton30` & 64B ABI (17, 11/2/4)
- **Family 5:** Chronometric SI `[L,M,T,I]`, Geodesy, `L_TCL`, Sagnac, Shapiro & Edgeworth (20, 18/1/1)
- **Family 6:** Universal Pythagorean `Sp(4,Q)` Tao `T_C^dbl` & Lasry-Lions `C^{1,1}` (14, 6/1/7)
- **Family 7:** Simplicial Hodge-DEC Tetrahedron/Torus, CSR Telescope & Pines Polar Gravity (12, 2/4/6)
- **Family 8:** WSB, Kozai-Lidov, Aft R-Wave (`0 <= f_R`), Photons, Chameleon, BMS, Blackout & LBVH (14, 13/0/1)
- **Family 9:** `v11.8-Quad-Final` Extensions (14, 11/2/1)
- **Companion Module (`PillarVPocklington.lean`):** Self-contained constructive Pocklington primality criterion (1- and 2-prime forms via Bezout witnesses, zero `Nat.gcd`, zero Mathlib), 7-step base-2 certificate proving `p_106 = 2^106 - 117` deterministically prime (`3433, 5399 -> 75527 -> 43223648939 -> 2939208127853 -> 387975472876597 -> 2132313198929777113 -> 5212866077423626108151101 -> p_106`), and proof that `x^2 + 1` has no root and no monic linear factor over `F_{p_106}`.

**Per-family highlights:**

- **Family 1 (CRPA/MVDR/CRC-24Q):** `7x7` Hermitian Gram symmetry, nonneg./real diagonal, PD `sigma_n^2 I + J J^H` over `Z[i]`, cleared distortionless MVDR, DoF `7 - 2 = 5`, STAP `56/55`, gain/EWL/`lambda_L1/2` brackets, and CRC-24Q `P_und`.
- **Family 2 (4D KS, Hopf & `MBF20`):** Full `L(u) L(u)^T = ||u||^2 I_4` & column Gram, `||L(u) u||^2 = ||u||^4`, `(L(u) u)_4 = 0`, bilinear gauge skew/additivity, Hopf `S^2`, scale covariance, and `MBF20` dimensions.
- **Family 3 (Braids `P_4`/`P_6` & Anti-Zeno DFA):** Artin `B_3`/`B_4` relations & order-3 over `Z[omega]`, `Z[i]`, exact `W_4` free reduction, trivial `S_4`/`S_6` permutations, `P_4` `L_k = 0` (6 pairs), `P_6` pairwise `L_k = +1` (15 pairs), Burau traces/dets/`||M - I||_F^2`, 5-state DFA guard & `switches * N_dwell + dwell <= ticks`.
- **Family 4 (Solinas `p_106` & Morton-30):** `p_106 = 2^106 - 117 == 3 (mod 4)`, universal Solinas fold, strong PRP bases `2, 3, 5, 7` (0 axioms), IVC `75,250/256`, Schwartz-Zippel `2^980 < 897^100 < 2^981`, universal 1024-key roundtrip, `morton30 < 2^30`, and 64B ABI layout (deterministic primality + `x^2 + 1` irreducibility closed in `PillarVPocklington.lean`).
- **Family 5 (SI, Geodesy & Edgeworth):** 4D SI lattice `[L,M,T,I]`, `L_TCL = 1,750,653/31,250` (`+0.83 sigma`), daily light distance, exact unrounded SI geoid 2-/3-term `< 3.50^2` & `N_ep = 100` bracket, Sagnac gap, abstract-log Shapiro trichotomy, VMF3 guard, Edgeworth 3/3, and `u_106`.
- **Family 6 (`Sp(4,Q)` Tao & `C^{1,1}`):** Universal Pythagorean `T_C^dbl` symplecticity, reversibility, orthogonality, angle-add group law, trace, row-norm, and determinant factor; 4 triples & `763,140,625`; Lasry-Lions `L = 50/9` & `2 mu <= lambda <-> mu <= lambda - mu`.
- **Family 7 (Hodge-DEC, CSR & Pines):** Triangle & tetrahedron `d_1 d_0 = 0`, `d_2 d_1 = 0`, Euler `chi`, torus `chi = 0` (`forall n`), `n = 10/24` scaling, universal CSR telescope, Laplacian row-sum `= 0`, Pines polar norm & `P_{2,0}`, and discrete Hodge orthogonality.
- **Family 8 (Aerospace Certificates):** WSB `33.90%/45.68%`, Kozai-Lidov `180.42289 d`, Ka R-wave passband & universal `f > f_R >= 0` theorem, Mach-18 `gamma_eff`, 4-pulsar photons, light-time offset, GDOP, chameleon, BMS, CSAC/`^{87}Sr`, LBVH, and Table 1 5-group subtotal `991`.
- **Family 9 (`v11.8-Quad-Final` Extensions):** Unified 9-key Morton-30 & upper transitions, 32/64 pair pruning brackets, `C^(7x7)` MVDR `C/N_0` recovery, Ka `n_R^2` & 3-way `26.5 GHz` relay margins, flagship `302`, universal `P_23` `Sp(4,Q)` conjugation, transpose-Burau Artin `B_3`/`B_4`, 5-state DFA bijection, Squier `3x` cut, KL `0.005%`, Floquet, BMS `15.488 fs`, and Shapiro `ln 2`.

## Scope Matrix: What IS vs. Is NOT Kernel-Proved (`LEAN-SCOPE-01`)

- **Kernel-Proved Here (`137/137` `PillarV.*` + `PillarVPocklington.*`):** All strictly finite `Int`/`Nat`/rational, matrix, dimensional, modular, combinatorial, bitwise identities above **and** deterministic Pocklington primality of `p_106 = 2^106 - 117` + irreducibility of `x^2 + 1` over `F_{p_106}` (excluding auto-generated `._proof_*` / `mk.injEq` boilerplate).
- **Disjoint Companion Lean (0 exact / 0 suffix overlap):** Applied Purist Vol. V Lean (`10.5281/zenodo.24526251`, 137/137); Applied Purist Vol. IV Lean (`10.5281/zenodo.24535077`); `AutomataVol11.*` (72/72, `10.5281/zenodo.25494586`); `FiniteDimV11.*` (100/100, `10.5281/zenodo.25523357`); `SpdeV7.*` (130/130, `10.5281/zenodo.25537226`); `AppliedHodgeVol4.*` (`10.5281/zenodo.25377586`); `HodgeVol4.*` (`10.5281/zenodo.25158601`); `PuristSiliconCore.*` (`10.5281/zenodo.24496435`).
- **NOT Kernel-Proved (Out of Lean Scope by Design — Runtime-Only):**
  - **F1:** Complex `C^{7x7}` RF antenna patterns, dynamic clutter simulation, and multi-UAV kinematics.
  - **F2:** Continuous `MBF20` `e = 0.99999999` propagation, Belbruno WSB shooting, and 16-body ephemeris integration.
  - **F3:** Continuous CR3BP+1PN+`J_2`/`C_22` arcs, `D_106` spectral radius checks, and numerical Squier sweeps.
  - **F4:** Full FIPS-204/203 (ML-DSA/ML-KEM) sampling, R1CS prover runtime, and RFC 8785 JCS serialization.
  - **F5:** Real-gas Saha/Boltzmann shock profiles, VMF3 raytracing, and WebGPU 64B WGSL dispatch.
  - **F6:** Floating-point / `D_106` Yoshida-4 symplectic runs and adaptive step controllers.
  - **F7:** Large-mesh CSR CG iterative solves, stochastic fluid forcing, and GPU sparse kernels.
  - **F8:** Full orbit propagation, stochastic EW tracking, and live GPU LBVH dispatch timing.
  - **F9:** Full Web Worker Floquet loops, `C^{7x7}` Gauss-Jordan runtime, and Akkalkot continuum advection.
  - **Cryptographic hardness:** TMD-Hash v13.0 security reductions (permanently preprint-only, `10.5281/zenodo.25446698`).

**Integrity & Policy:** `SHA256SUMS` (FIPS 180-4, Unix LF) authoritative; `pillar-v-v11.8-registry-seal.json` holds the live TMD-13 registry seal `SEAL_REG_TMD13_PILLAR_V_APPLIED_AEROSPACE_5C99641F97CB` (zero 2027/unreleased DOIs). `BDS-POLICY-NO-LEAN-OR-RAW-PYTHON-IN-PAPERS-2026-12-15 | ZERO_PRIZE_OR_CLAY_INSTITUTE_AFFILIATION | ZERO_2027_DOIS`.

## Build & Verify

```bash
sha256sum -c SHA256SUMS
lake build && lake exe pillar_v_audit && lake env leanchecker -v PillarV && lake env leanchecker -v PillarVPocklington && python3 verify_pillar_v.py
```
