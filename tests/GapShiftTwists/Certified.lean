import GapShiftTwists.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShiftTwists.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShiftTwists "article.tex" using GapShiftTwists.Proofs
