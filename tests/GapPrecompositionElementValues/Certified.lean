import GapPrecompositionElementValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrecompositionElementValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrecompositionElementValues "article.tex" using GapPrecompositionElementValues.Proofs
