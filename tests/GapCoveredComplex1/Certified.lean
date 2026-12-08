import GapCoveredComplex1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredComplex1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredComplex1 "article.tex" using GapCoveredComplex1.Proofs
