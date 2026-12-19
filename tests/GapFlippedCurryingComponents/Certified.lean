import GapFlippedCurryingComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFlippedCurryingComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFlippedCurryingComponents "article.tex" using GapFlippedCurryingComponents.Proofs
