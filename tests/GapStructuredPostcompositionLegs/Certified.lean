import GapStructuredPostcompositionLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructuredPostcompositionLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructuredPostcompositionLegs "article.tex" using GapStructuredPostcompositionLegs.Proofs
