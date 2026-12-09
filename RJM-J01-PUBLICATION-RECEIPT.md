# RJM–J01 Revision 1.1 — source recovery and publication

Base commit: 560f0a54011f058778d4e0d277cd3ca17152a5f9 (upstream dependencies, not the original package).

RJM-J01.md is recovered from the original file library. The original archive and its original SHA-256 manifest were not recoverable in the current session. The three Lean files and verification scripts are reconstructed from the previous generation transcript, with documentation and verification-script adjustments; byte identity with the lost archive is not asserted. SHA256SUMS is a newly generated manifest of these exact publication files, not a historical manifest. The reference-receipt.json preserves the previous reported count, not a newly executed Python result. The new script asserts the expected total of 328805; run it before formal verification.

The station sign characters in the Lean implementation take units of ZMod 12, not arbitrary residues. The original specification's sign maps are understood on that domain. chi4 can separately be defined on residues prime to 4, and chi3 on residues prime to 3; the simultaneous signed CRT formula holds only on units modulo 12. The raw-residue CRT formula holds for all residues.

The publication is a source handoff, not a Lean proof acceptance receipt. No Lean compiler is installed in the publishing environment. The receiving agent is authorized to make proof/elaboration corrections, preserve the specified mathematical results and both inverse laws, record changed source hashes, run the Python reference, build and audit the Lean modules, and report the implementation commit. Do not substitute an unverified claim or a weakened theorem for an accepted proof.

Run from the repository root: sha256sum -c SHA256SUMS; then bash verification/verify-lean.sh. Preserve the publication commit as an immutable predecessor. No existing dependency files are replaced.
