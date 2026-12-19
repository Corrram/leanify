import GapReducedCostructuredArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReducedCostructuredArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReducedCostructuredArrows "article.tex" using GapReducedCostructuredArrows.Proofs
