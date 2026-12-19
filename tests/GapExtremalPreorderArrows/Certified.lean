import GapExtremalPreorderArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExtremalPreorderArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExtremalPreorderArrows "article.tex" using GapExtremalPreorderArrows.Proofs
