import GapInitialRestrictionValue.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInitialRestrictionValue.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInitialRestrictionValue "article.tex" using GapInitialRestrictionValue.Proofs
