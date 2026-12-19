import GapAddModArrowReconstructions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddModArrowReconstructions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddModArrowReconstructions "article.tex" using GapAddModArrowReconstructions.Proofs
