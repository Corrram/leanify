import GapCartesianMonoidArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCartesianMonoidArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCartesianMonoidArrows "article.tex" using GapCartesianMonoidArrows.Proofs
