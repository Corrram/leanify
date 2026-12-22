import GapSupportRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSupportRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSupportRestrictions "article.tex" using GapSupportRestrictions.Proofs
