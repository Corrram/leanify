import GapCoefficientReconstructions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoefficientReconstructions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoefficientReconstructions "article.tex" using GapCoefficientReconstructions.Proofs
