import GapPullbackRightBoundaryValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPullbackRightBoundaryValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPullbackRightBoundaryValues "article.tex" using GapPullbackRightBoundaryValues.Proofs
