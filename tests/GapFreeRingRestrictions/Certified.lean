import GapFreeRingRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeRingRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeRingRestrictions "article.tex" using GapFreeRingRestrictions.Proofs
