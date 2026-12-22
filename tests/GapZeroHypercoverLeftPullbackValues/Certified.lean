import GapZeroHypercoverLeftPullbackValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapZeroHypercoverLeftPullbackValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapZeroHypercoverLeftPullbackValues "article.tex" using GapZeroHypercoverLeftPullbackValues.Proofs
