import GapPresentationArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresentationArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresentationArrows "article.tex" using GapPresentationArrows.Proofs
