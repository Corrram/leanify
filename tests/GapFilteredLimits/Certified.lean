import GapFilteredLimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilteredLimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilteredLimits "article.tex" using GapFilteredLimits.Proofs
