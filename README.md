# Modular Crossed-Product Dressing, Horizon Shear Recurrence, and Polarized Krylov Probes of Discrete Black-Hole Horizons

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24970465.svg)](https://doi.org/10.5281/zenodo.24970465)

Standalone 11-page preprint, vector figures, 275-check verification suite (`verify_paper.py`), and zero-Mathlib Lean 4.36.0 companion (`CrossedProductKrylovHorizons.lean`, 12 theorems, zero `sorry`, standard core axioms only).

- **Preprint PDF:** [`main.pdf`](main.pdf)
- **Zenodo Archive (v1.1.0):** [10.5281/zenodo.24970465](https://zenodo.org/records/24970465) (Concept DOI: `10.5281/zenodo.24970464`)

## Reproducibility

Run the standalone verification checks:

```bash
python3 -B -W error verify_paper.py
lean -DwarningAsError=true CrossedProductKrylovHorizons.lean
```

To rebuild the PDF from LaTeX source:

```bash
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

## License

Code and scripts are released under the [MIT License](LICENSE). The manuscript (`main.tex`, `main.pdf`) and figures are distributed under CC-BY-4.0 (matching the Zenodo record).
