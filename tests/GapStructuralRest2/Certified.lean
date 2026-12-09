import GapStructuralRest2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructuralRest2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructuralRest2 "article.tex" using GapStructuralRest2.Proofs
