import GapDiscriminantProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDiscriminantProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDiscriminantProducts "article.tex" using GapDiscriminantProducts.Proofs
