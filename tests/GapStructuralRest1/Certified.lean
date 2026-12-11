import GapStructuralRest1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructuralRest1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructuralRest1 "article.tex" using GapStructuralRest1.Proofs
