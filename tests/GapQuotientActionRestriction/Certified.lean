import GapQuotientActionRestriction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuotientActionRestriction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuotientActionRestriction "article.tex" using GapQuotientActionRestriction.Proofs
