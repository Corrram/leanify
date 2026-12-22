import GapHypercoverFamilies.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHypercoverFamilies.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHypercoverFamilies "article.tex" using GapHypercoverFamilies.Proofs
