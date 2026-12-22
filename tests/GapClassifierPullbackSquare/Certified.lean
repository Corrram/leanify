import GapClassifierPullbackSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapClassifierPullbackSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapClassifierPullbackSquare "article.tex" using GapClassifierPullbackSquare.Proofs
