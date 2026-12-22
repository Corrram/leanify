import GapUnderlyingRestrictedCommaArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnderlyingRestrictedCommaArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnderlyingRestrictedCommaArrows "article.tex" using GapUnderlyingRestrictedCommaArrows.Proofs
