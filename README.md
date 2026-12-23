# Applied Relativistic Aerospace Systems (Version 11.8, `v11.8-Quad-Final`) — Lean 4.36.0 Archive

- **Preprint DOI (LIVE, 2026-12-22):** `https://doi.org/10.5281/zenodo.25537794` (`v11.8-Quad-Final`, `.tex` SHA-256 `63703b1635c37d06faa44865ef841c207c6df5cc45cc71a8cfcfde86f9fd7d9e`)
- **Software DOI (LIVE, 2026-12-23):** `https://doi.org/10.5281/zenodo.25570927` (`v11.8.0`) | **Lean DOI:** `null` (pending deposit) | **TMD-Hash v13.0 Spec:** `https://doi.org/10.5281/zenodo.25446698`
- **Registry Seal (`BDS-TMD13-REGISTRY-SEAL-V13.5`):** `SEAL_REG_TMD13_PILLAR_V_APPLIED_AEROSPACE_5C99641F97CB` (`sealDigestSha256`: `5c99641f97cb5a6a954a0bd62d2bde98daea1c47ee5135fa1d96674ee72f1fc6`, `manifestSha256`: `81395fe7d961bf59a5e4ac7e1f54245ca3e47eedcd6d98c771fa392e8a8b1bc7`, `token`: `tmd13-ivc:2df2779af46efdf18fb157567c1c46c4798820804eb8aaed3df912deac886eb2`; sidecar: `pillar-v-v11.8-registry-seal.json`)
- **Kernel Audit:** **`137/137` `KERNEL_ONLY`** (82 `none`, 18 `propext`, 37 `propext+Quot.sound`; 0 warnings, 0 forbidden tokens), replayed via `lake env leanchecker -v PillarV`.
- **PillarV.lean SHA-256:** `d458f61e39834567f142a0d89b5f20f1f1b3fc3c7305367362afd202a9d8039f`
- **Disjointness:** Prefix `PillarV.pillar_v_*` (0 overlap with Applied Purist Vol. V Lean `10.5281/zenodo.24526251` [137/137], `SpdeV7.*`, `AutomataVol11.*`, `FiniteDimV11.*`, `AppliedHodgeVol4.*`, `HodgeVol4.*`, `PuristSiliconCore.*`).

## Formalized Architecture (137/137 `KERNEL_ONLY`, 9 Families — total, none/propext/propext+Quot.sound)

- **Family 1:** 7-Element Hexagonal CRPA Gram, MVDR, STAP, EWL & CRC-24Q (14, 7/2/5)
- **Family 2:** 4D Kustaanheimo-Stiefel, Gauge, Hopf `S^2` & `MBF20` (14, 2/2/10)
- **Family 3:** Artin Pure Braids `P_4`/`P_6`, Reduced Burau `B_3`/`B_4` & 5-State Anti-Zeno DFA (18, 12/4/2)
- **Family 4:** Dual-Solinas `p_106`, TMD-Hash v13.0 IVC-128, Universal `morton30` & 64B ABI (17, 11/2/4)
- **Family 5:** Chronometric SI `[L,M,T,I]`, Geodesy, `L_TCL`, Sagnac, Shapiro & Edgeworth (20, 18/1/1)
- **Family 6:** Universal Pythagorean `Sp(4,Q)` Tao `T_C^dbl` & Lasry-Lions `C^{1,1}` (14, 6/1/7)
- **Family 7:** Simplicial Hodge-DEC Tetrahedron/Torus, CSR Telescope & Pines Polar Gravity (12, 2/4/6)
- **Family 8:** WSB, Kozai-Lidov, Aft R-Wave (`0 <= f_R`), Photons, Chameleon, BMS, Blackout & LBVH (14, 13/0/1)
- **Family 9:** `v11.8-Quad-Final` Extensions: 9-Key Morton-30, 32/64 Pruning, `C^(7x7)` MVDR, Ka `n_R^2` & 3-Way Relay, Flagship `302`, `P_23` `Sp(4,Q)` Conjugation, Transpose-Burau, DFA Bijection, Squier `3x`, KL `0.005%`, Floquet, BMS `15.488 fs`, Shapiro `ln 2` (14, 11/2/1)

**Primality caveat (`p_106`):** Strong PRP bases `2, 3, 5, 7` kernel-proved (`0` axioms) + Python BPSW/MR-25; full Pratt/Pocklington certificate pending inside `PillarV.lean` for in-Lean irreducibility of `x^2 + 1`.

## Build & Verify

```bash
sha256sum -c SHA256SUMS
python3 verify_pillar_v.py
lake build && lake exe pillar_v_audit && lake env leanchecker -v PillarV
```
# PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization
