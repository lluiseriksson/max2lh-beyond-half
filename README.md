# Breaking the Half Barrier for General Strictly Quadratic Positive-Term 2-Local Quantum Hamiltonians (Max-2-LH)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(42%2F42%20Init--only)-blue)]()
[![Zero-Float Exact-Q](https://img.shields.io/badge/Exact--Q%20Certs-10%2F10%20(AST%200%2C0%2C0)-brightgreen)]()
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Machine-checked exact-$\mathbb{Q}/\mathbb{Q}[i]$ certificates, pure `Init`-only Lean 4.36.0 formalization, and manuscript breaking Parekh and Thompson's standing $\frac{1}{2} = 0.5000$ (*Quantum* 2023, `arXiv:2206.08342`) approximation barrier for general strictly quadratic positive-term 2-local qubit Hamiltonians (`Max-2-LH`).

## Main Certified Guarantees

| Class / Algorithm | Matching $d$ | Parameters | Certified Ratio | Gain over $\frac{1}{2}$ |
| :--- | :---: | :---: | :---: | :---: |
| Parekh–Thompson (2023, product-optimal) | $0$ | — | $\frac{1}{2} = 0.5000$ | — |
| **Rank-1 Arbitrary-Twist: Pure Lasserre-2, general** | $\frac{2}{3}$ | $(8,15,17)$, $w_0 = \frac{13}{125}$ | **$\frac{5993}{10000} = 0.5993$** | **`+0.0993`** |
| **Rank-1 Arbitrary-Twist: Pure Lasserre-2, $\triangle$-free** | $\frac{4}{5}$ | $(5,12,13)$, $w_0 = \frac{59}{500}$ | **$\frac{6067}{10000} = 0.6067$** | **`+0.1067`** |
| **Rank-1 Arbitrary-Twist: Blossom (all) / L2 (bipartite)** | $1$ | $(7,24,25)$, $w_0 = \frac{119}{1000}$ | **$\frac{3071}{5000} = 0.6142$** | **`+0.1142`** |
| **Full Arbitrary-Rank (1–4): Pure Lasserre-2, all graphs** | $\frac{2}{3}$ | $q = \frac{2}{5}$ | **$\frac{2923}{5000} = 0.5846$** | **`+0.0846`** |
| **Full Arbitrary-Rank (1–4): Blossom (all) / L2 (bipartite)** | $1$ | $q = \frac{1}{4}$ | **$\frac{1211}{2000} = 0.6055$** | **`+0.1055`** |

## Reproducing All Verifications

```bash
# 1. AST-pure zero-float exact-Q/Q[i] verifier (C00-C09, 11,538 exact intervals/boxes)
python3 src/python/verify_zero_float.py certificates

# 2. Adversarial test suite (14/14 checks including tamper rejection)
pytest -v tests/test_adversarial.py

# 3. Pure Init-only Lean 4.36.0 build & axiom audit (42/42 theorems, 0 sorryAx, 0 Classical.choice)
cd lean && lake build Max2LhBeyondHalf && lake env lean AuditAxioms.lean

# 4. Regenerate vector PDF figures & manuscript
python3 src/python/make_figures.py figures
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```

## Author & License

Lluis Eriksson (`editor@airr.science`). Code and Lean proofs released under the MIT License; manuscript under CC-BY-4.0.
