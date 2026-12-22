import GapScalarOneUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapScalarOneUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapScalarOneUnits "article.tex" using GapScalarOneUnits.Proofs
