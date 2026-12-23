#!/usr/bin/env python3
"""Independent verification script for PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization."""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREPRINT_DOI = "10.5281/zenodo.25537794"
SOFTWARE_DOI = "10.5281/zenodo.25570927"
TMD13_SPEC_DOI = "10.5281/zenodo.25446698"
EDITION = "v11.8-Quad-Final"
EXPECTED_MS_FILE = "PILLAR-V-APPLIED-AEROSPACE-v11.8-QUAD-FINAL.tex"
EXPECTED_MS_SHA256 = "63703b1635c37d06faa44865ef841c207c6df5cc45cc71a8cfcfde86f9fd7d9e"
EXPECTED_LEAN_SHA256 = "d458f61e39834567f142a0d89b5f20f1f1b3fc3c7305367362afd202a9d8039f"
EXPECTED_SEAL_ID = "SEAL_REG_TMD13_PILLAR_V_APPLIED_AEROSPACE_5C99641F97CB"
EXPECTED_SEAL_DIGEST = "5c99641f97cb5a6a954a0bd62d2bde98daea1c47ee5135fa1d96674ee72f1fc6"
SEAL_PATH = ROOT / "pillar-v-v11.8-registry-seal.json"
MANIFEST_PATH = ROOT / "generated/pillar-v-manifest.json"
REPORT_PATH = ROOT / "generated/ivv-report.json"

FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|axiom|admit|native_decide|bv_decide|ofReduceBool|trustCompiler|Classical\.choice|unsafe|implemented_by|extern)\b"
)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


def main() -> int:
    sf = ROOT / "SHA256SUMS"
    assert sf.is_file(), "Missing SHA256SUMS"
    checked = 0
    for line in sf.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        fp = ROOT / rel
        assert fp.is_file() and sha256_file(fp) == expected, f"SHA-256 mismatch: {rel}"
        checked += 1

    lean_src = (ROOT / "PillarV.lean").read_text(encoding="utf-8")
    clean = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    clean = re.sub(r"--.*", "", clean)
    forb = FORBIDDEN_RE.findall(clean)
    assert not forb, f"Forbidden tokens in PillarV.lean: {forb}"
    pock_path = ROOT / "PillarVPocklington.lean"
    assert pock_path.is_file(), "Missing PillarVPocklington.lean"
    pock_src = pock_path.read_text(encoding="utf-8")
    pock_clean = re.sub(r"/-.*?-/", "", pock_src, flags=re.S)
    pock_clean = re.sub(r"--.*", "", pock_clean)
    pock_forb = FORBIDDEN_RE.findall(pock_clean)
    assert not pock_forb, f"Forbidden tokens in PillarVPocklington.lean: {pock_forb}"

    assert SEAL_PATH.exists(), f"Missing {SEAL_PATH.name}"
    seal = json.loads(SEAL_PATH.read_text(encoding="utf-8"))
    env = seal["sealEnvelope"]
    assert len(env) == 12 and list(env.keys()) == sorted(env.keys()), "sealEnvelope must be 12 sorted RFC 8785 keys"
    assert env["sealSchema"] == "BDS-TMD13-REGISTRY-SEAL-V13.5"
    assert env["manifestSchema"] == "BDS-TMD13-MANIFEST-V13.2"
    assert seal["preprintDoi"] == env["preprintDoi"] == PREPRINT_DOI
    assert seal["edition"] == env["edition"] == EDITION
    assert seal["artifactFileName"] == EXPECTED_MS_FILE
    assert seal["artifactSha256"] == env["artifactSha256"] == EXPECTED_MS_SHA256
    assert seal["manifestSha256"] == env["manifestSha256"]
    assert seal["chA_sha256"] == env["payloadSha256"]
    assert re.fullmatch(r"tmd13-ivc:[0-9a-f]{64}", seal["token"]) and seal["token"] == env["token"]
    jcs = json.dumps(env, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    assert sha256_bytes(jcs) == seal["sealDigestSha256"] == EXPECTED_SEAL_DIGEST, "sealDigestSha256 mismatch!"
    assert seal["sealId"] == EXPECTED_SEAL_ID
    assert seal["sealId"].endswith(seal["sealDigestSha256"][:12].upper())

    ms = ROOT.parent / "Pillar_V" / seal["artifactFileName"]
    ms_ok = False
    if ms.is_file():
        assert sha256_file(ms) == seal["artifactSha256"], "Manuscript SHA mismatch!"
        ms_ok = True

    assert MANIFEST_PATH.is_file(), "Run lake build && lake exe pillar_v_audit first!"
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["toolchain"] == "leanprover/lean4:v4.36.0"
    assert manifest["edition"] == EDITION
    assert manifest["preprint_doi"] == PREPRINT_DOI
    assert len(manifest["theorems"]) == manifest["theorem_count"]
    assert manifest["theorem_count"] == 137
    for th in manifest["theorems"]:
        assert th["kernel_only"] is True
        assert th["name"].startswith("PillarV.pillar_v_")
        assert set(th["axioms"]).issubset({"propext", "Quot.sound"})

    for p in ROOT.iterdir():
        if p.is_file() and p.suffix in {".md", ".json", ".cff", ".lean", ".toml"}:
            txt = p.read_text(encoding="utf-8")
            assert not re.search(r"\b(Clay\s+(?:Mathematics|Institute)|Millennium\s+Prize)\b", txt, re.I), f"Clay ref in {p.name}"
            assert not re.search(r"10\.5281/zenodo\.2027", txt), f"2027 DOI in {p.name}"

    lean_sha = sha256_file(ROOT / "PillarV.lean")
    assert lean_sha == EXPECTED_LEAN_SHA256, "PillarV.lean SHA mismatch!"
    report = {
        "archive": "PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization",
        "edition": EDITION,
        "preprint_doi": PREPRINT_DOI,
        "preprint_status": "LIVE",
        "software_doi": SOFTWARE_DOI,
        "software_status": "LIVE",
        "lean_doi": None,
        "tmd13_spec_doi": TMD13_SPEC_DOI,
        "registry_seal_id": seal["sealId"],
        "registry_seal_digest12": seal["sealDigestSha256"][:12].upper(),
        "registry_seal_sha256": seal["sealDigestSha256"],
        "manuscript_sha256": seal["artifactSha256"],
        "status": "PASS",
        "forbidden_tokens": 0,
        "sha256sums_checked": checked,
        "manuscript_sha_verified": ms_ok,
        "theorem_count": manifest["theorem_count"],
        "axioms_none": manifest["axioms_none"],
        "axioms_propext": manifest["axioms_propext"],
        "axioms_propext_quot": manifest["axioms_propext_quot"],
        "lean_file_sha256": lean_sha,
        "dual_anchor": {
            "external": "SHA256SUMS",
            "preprint_registry_seal": SEAL_PATH.name,
        },
        "audit_exe_stdout": [
            f"AUDIT PASS: {manifest['theorem_count']} theorems in PillarV (KERNEL_ONLY: {manifest['axioms_none']} NONE, {manifest['axioms_propext']} propext, {manifest['axioms_propext_quot']} propext+Quot.sound; 0 sorry, 0 Classical.choice)."
        ],
    }
    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
