# A Normalized Ingleton Violation Above One Ninth

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Finite witness theorem](Ninth.lean) · [Supremum theorem](ShannonAudit.lean)

The theorem `IX.ninth` proves that there are four finite random variables
with rational probabilities and positive joint entropy satisfying

$$
\frac{I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D)}{H(A,B,C,D)}>\frac19.
$$

A table of 23 positive integer weights specifies a two-variable source.
The proof selects a finite block length, two linear maps and a conditioning
event, then adds a uniform translation to obtain the four variables.
The proof is existential.

## Reproduce the proof

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake env sh check.sh
```

The manifest pins the dependencies for Lean and Mathlib 4.12.0.
If macOS cannot launch the native cache binary, run
`lake build Cache.Main` followed by
`lake env lean --run .lake/packages/mathlib/Cache/Main.lean get`
instead of `lake exe cache get`.

The [verification workflow](.github/workflows/verify.yml) runs on pushes
and pull requests. The script compiles all seven proof modules from source
in a temporary directory. It checks five axiom reports for exactly
`propext`, `Classical.choice` and `Quot.sound`. It then replays the safe,
nonpartial declarations in a fresh Lean kernel environment with only
the required library imports.

The supplementary theorem `ShannonAudit.strict` states the strict bound
for the supremum over finite probability spaces with real probabilities.
`ShannonAudit.bridge` checks that grouping outcomes and summing
$-p\log p$ gives exactly the project's integer-weight entropy.
Zero weights and repeated labels are allowed.

## Proof guide

| File | Contents |
| --- | --- |
| [Ingleton.lean](Ingleton.lean) | Integer-weighted laws, Shannon entropy and the normalized violation |
| [Uniform.lean](Uniform.lean) | Entropy inequalities for uniform finite sample spaces |
| [Realize.lean](Realize.lean) | Conditioning on one fibre and constructing the translated parallelogram |
| [Loss.lean](Loss.lean) | Entropy loss under random linear maps and simultaneous selection |
| [Reduce.lean](Reduce.lean) | Independent blocks and the sufficient criterion for a finite source |
| [Ninth.lean](Ninth.lean) | The table, two exact integer comparisons and the final theorem |
| [ShannonAudit.lean](ShannonAudit.lean) | Normalized probabilities, marginal entropy and the supremum |
| [Recheck.lean](Recheck.lean) | Kernel replay of the seven modules |

## Build the paper

Run `pdflatex main.tex` twice in `paper/` with IEEEtran, amsmath,
amssymb, cite, TikZ and hyperref installed. The figure is drawn in LaTeX.
