import GapDayFunctorComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDayFunctorComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDayFunctorComparison "article.tex" using GapDayFunctorComparison.Proofs
