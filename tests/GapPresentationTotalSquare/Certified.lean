import GapPresentationTotalSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresentationTotalSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresentationTotalSquare "article.tex" using GapPresentationTotalSquare.Proofs
