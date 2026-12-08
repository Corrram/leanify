import GapCoveredTypesComplex1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypesComplex1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypesComplex1 "article.tex" using GapCoveredTypesComplex1.Proofs
