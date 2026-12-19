import GapInternalGroupMultiplicationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalGroupMultiplicationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalGroupMultiplicationValues "article.tex" using GapInternalGroupMultiplicationValues.Proofs
