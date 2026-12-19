import GapPushoutRightBoundaryValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutRightBoundaryValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutRightBoundaryValues "article.tex" using GapPushoutRightBoundaryValues.Proofs
