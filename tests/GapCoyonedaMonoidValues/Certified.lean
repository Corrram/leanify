import GapCoyonedaMonoidValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoyonedaMonoidValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoyonedaMonoidValues "article.tex" using GapCoyonedaMonoidValues.Proofs
