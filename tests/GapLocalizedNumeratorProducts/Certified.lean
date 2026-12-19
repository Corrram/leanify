import GapLocalizedNumeratorProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizedNumeratorProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizedNumeratorProducts "article.tex" using GapLocalizedNumeratorProducts.Proofs
