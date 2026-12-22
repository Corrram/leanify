import GapTripleProductCurryingComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTripleProductCurryingComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTripleProductCurryingComponents "article.tex" using GapTripleProductCurryingComponents.Proofs
