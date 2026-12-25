# Vendored from MR1682065

These files are copied verbatim, unmodified, from the companion formalization of
J. Ortega-Cerdà and K. Seip, *Multipliers for entire functions and an interpolation problem of
Beurling*, J. Funct. Anal. 162 (1999), 400–415 ([OS99] in the paper),
<https://github.com/joaquimortega/MR1682065>, commit `05e3ac2ca83f8862636e1dd002467ad9add83396`.

They are the import closure of `OrtegaCerdaSeip.Lemma3.Main` (Lemma 3 of [OS99], the multiplier
lemma `OCS.lemma3`, used in the proof of Corollary 2 and of Theorem 2 (ii)) and of the
`OrtegaCerdaSeip.Bernstein.*` files (Bernstein space, Phragmén–Lindelöf, normal families, sinc).
All of them are free of `sorry`. Do not edit them; put adaptations in `FourierFrames/`.

| File | Lines |
|---|---|
| `Defs.lean` | 183 |
| `Bernstein/Basic.lean` | 233 |
| `Bernstein/Estimate.lean` | 282 |
| `Bernstein/NormalFamily.lean` | 203 |
| `Bernstein/PhragmenLindelof.lean` | 335 |
| `Bernstein/Sinc.lean` | 260 |
| `Lemma3/Partition.lean` | 777 |
| `Lemma3/Potential.lean` | 930 |
| `Lemma3/Main.lean` | 576 |
| `Products/Canonical.lean` | 488 |

## Compatibility update for Lean/Mathlib v4.36.0 (2026-11-25)

The files were brought to Lean/Mathlib v4.36.0 by copying their ported versions from the upstream
project (MR1682065, commit `9b7af15`, the port commit, before that project's final quality pass);
all vendored files were identical to `05e3ac2` before. The changes are mechanical (deprecation
renames, elaboration-order and timeout fixes); no statement changed.

## Port to Lean v4.37.0-rc2 (25 December 2026)

The files compile without changes with Lean v4.37.0-rc2 / Mathlib `a7bad5a`.
