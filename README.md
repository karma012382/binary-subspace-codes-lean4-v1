# Binary subspace bounds in Lean 4

KΛRMA Research · Release v1.0.2 · MIT License

This package proves 24 upper bounds for binary constant-dimension codes, listed in `bounds.tsv`. For example, every list of distinct four-dimensional subspaces of the ten-dimensional binary vector space with minimum subspace distance six has at most 4974 entries. The bounds lower 24 entries of Table 7.1 in S. Kurz, arXiv:2112.11766v4 (posted 21 December 2026, checked 26 December 2026). Seven starting rows go below the improved Johnson bound of Kiermaier and Kurz, and seventeen more follow by applying the same bound to the new values. All 24 theorems are proved in Lean 4.35.0 with empty axiom lists.

`MANUSCRIPT.md` gives the argument, `MANUSCRIPT.pdf` is its typeset version and `SUMMARY_KO.md` is an overview in Korean.

## Reproduce the finite checks

From a fresh extraction, use Python 3.10 or later with the standard library.

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Expect exit codes 0 and 1 respectively. The second command changes the first mass test in memory. The program checks the file digests, declaration and import patterns, table links, integer combinations and section recursion. `SHA256SUMS.txt` lists the source and data files. The SHA-256 of `MANUSCRIPT.pdf` is

```text
c5e3a20348cb52c470f58cb57f1213cac621ab0769f643c1c687bfb7f0dff6f9
```

## Check the proofs

The four modules were built twice in dependency order with Lean 4.35.0, and both builds passed leanchecker. nanoda accepted an export of the 24 theorems with their dependencies, 1,828 declarations in total, with no axioms permitted. To repeat the build, use a fresh directory and an installed Lean 4.35.0 toolchain with its bundled library. No external package is imported. These POSIX shell commands compile in dependency order.

```sh
set -e
export LEAN_PATH="$PWD"
for m in Arithmetic Linear Certificates Binary
do
  lean -o "SubspaceBounds/$m.olean" "SubspaceBounds/$m.lean" > "$m.log"
done
grep 'SubspaceBounds.Binary.binary_c' Binary.log
```

Check all compiler diagnostics and require exactly 24 final axiom reports, one per table row, each ending in `does not depend on any axioms`. The first is `SubspaceBounds.Binary.binary_c10d6k4`. Each row uses the pattern `binary_c{n}d{d}k{k}`. The row's cap is the point degree bound. The signed deficit is evaluated one above the claimed bound.

| Module | Contents |
|---|---|
| Arithmetic | Integer identities, order and normalization |
| Linear | Nonnegative linear combinations, infeasibility and the list prefix lemma |
| Certificates | Four row templates and the finite tables |
| Binary | Boolean cube, nonzero point indicators, pairwise distance, sections, moments and final theorems |

The entry point `BinaryBound` states each bound directly in Boolean coordinates. For typesetting, run `pdflatex -no-shell-escape MANUSCRIPT.tex` twice with the standard AMS, booktabs, xcolor and geometry packages available.
