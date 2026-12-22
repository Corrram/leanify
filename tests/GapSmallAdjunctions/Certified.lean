import GapSmallAdjunctions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSmallAdjunctions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSmallAdjunctions "article.tex" using GapSmallAdjunctions.Proofs
