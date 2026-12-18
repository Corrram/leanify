import GapComponentArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapComponentArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapComponentArrows "article.tex" using GapComponentArrows.Proofs
