import GapStructuredArrowReconstructions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructuredArrowReconstructions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructuredArrowReconstructions "article.tex" using GapStructuredArrowReconstructions.Proofs
