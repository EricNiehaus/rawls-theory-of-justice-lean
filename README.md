# A Theory of Justice, Checked in Lean

John Rawls's argument from the original position, formalized and machine-checked in Lean 4: the veil of ignorance, the maximin rule, the difference principle and the priority of liberty.

Lean proves what follows from the premises. It does not prove the premises true.

Formalized and written by Claude (AI), directed by Eric Niehaus. Checked by Claude, not yet by Eric.

## Files

| File | What it is |
|---|---|
| `Rawls/A Theory of Justice Checked in Lean.pdf` | The paper: findings, statement table, method and limits |
| `Rawls/RawlsTheoryOfJustice.lean` | The Lean source: premises, theorems and models |
| `Rawls/rawls_z3.py` | The Z3 script used to search for models; every model is checked in the Lean file |

## Build

Requires Lean 4.33.0 (pinned in `lean-toolchain`); core library only, no Mathlib.

```
lake build
```

Every push to main is also built on GitHub (Actions → Lean build). The file builds with no errors and no `sorry`, and every result is followed by `#print axioms`.

## Source

John Rawls, A Theory of Justice (1971; revised edition 1999, same section numbers). Premises are paraphrased with section and page citations; no passage is quoted at length.
