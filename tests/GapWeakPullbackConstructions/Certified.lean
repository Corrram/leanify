import GapWeakPullbackConstructions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWeakPullbackConstructions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWeakPullbackConstructions "article.tex" using GapWeakPullbackConstructions.Proofs
