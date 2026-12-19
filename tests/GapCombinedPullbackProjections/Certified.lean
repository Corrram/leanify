import GapCombinedPullbackProjections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCombinedPullbackProjections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCombinedPullbackProjections "article.tex" using GapCombinedPullbackProjections.Proofs
