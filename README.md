# A Normalized Ingleton Violation Above One Ninth

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem](Ninth.lean)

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
lake update
lake exe cache get
lake env sh check.sh
```

Lean and Mathlib are pinned to 4.12.0. The script rebuilds all six modules
in a temporary directory and checks the axiom reports for `IX.chooseMaps`,
`IX.finiteSource` and `IX.ninth`. The expected dependencies are
`propext`, `Classical.choice` and `Quot.sound`.

## Proof guide

| File | Contents |
| --- | --- |
| [Ingleton.lean](Ingleton.lean) | Integer-weighted laws, Shannon entropy and the normalized violation |
| [Uniform.lean](Uniform.lean) | Entropy inequalities for uniform finite sample spaces |
| [Realize.lean](Realize.lean) | Conditioning on one fibre and constructing the translated parallelogram |
| [Loss.lean](Loss.lean) | Entropy loss under random linear maps and simultaneous selection |
| [Reduce.lean](Reduce.lean) | Independent blocks and the sufficient criterion for a finite source |
| [Ninth.lean](Ninth.lean) | The table, two exact integer comparisons and the final theorem |

## Build the paper

Run `pdflatex main.tex` twice in `paper/` with IEEEtran, amsmath,
amssymb, cite, TikZ and hyperref installed. The figure is drawn in LaTeX.
