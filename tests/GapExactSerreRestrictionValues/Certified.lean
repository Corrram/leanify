import GapExactSerreRestrictionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExactSerreRestrictionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExactSerreRestrictionValues "article.tex" using GapExactSerreRestrictionValues.Proofs
