import GapStackPrestackConditions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStackPrestackConditions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStackPrestackConditions "article.tex" using GapStackPrestackConditions.Proofs
