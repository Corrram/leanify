import GapPolynomialTensors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPolynomialTensors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPolynomialTensors "article.tex" using GapPolynomialTensors.Proofs
