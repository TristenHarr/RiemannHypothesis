# `certificates/`

External numerical/certificate artifacts used by the Lean development.

This directory is for data and generated certificates, not hand-written core Lean proofs.

## Owns

- finite-band zero-count tables
- SOS/SDP certificates
- generated JSON or table inputs
- scripts outputs that are consumed by Lean certificate modules

## Rules

- Keep raw generated artifacts separate from Lean wrappers.
- Record provenance for each artifact.
- Do not silently overwrite certificate files.
- Any generated artifact used by Lean should have a corresponding README explaining source, script, parameters, and verification status.

## Lean relationship

Lean wrappers for certificate formats live under:

```text
RiemannHypothesis/ZeroCounting/Certificates.lean
```

or more specific files, not here.
