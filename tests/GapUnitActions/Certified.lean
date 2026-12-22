import GapUnitActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnitActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnitActions "article.tex" using GapUnitActions.Proofs
