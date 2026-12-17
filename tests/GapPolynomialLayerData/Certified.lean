import GapPolynomialLayerData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPolynomialLayerData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPolynomialLayerData "article.tex" using GapPolynomialLayerData.Proofs
