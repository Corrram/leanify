import GapCategoryCellSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryCellSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryCellSquare "article.tex" using GapCategoryCellSquare.Proofs
