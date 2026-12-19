import GapRestrictionActionProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictionActionProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictionActionProducts "article.tex" using GapRestrictionActionProducts.Proofs
