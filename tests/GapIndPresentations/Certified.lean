import GapIndPresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIndPresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIndPresentations "article.tex" using GapIndPresentations.Proofs
