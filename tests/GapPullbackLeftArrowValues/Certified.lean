import GapPullbackLeftArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPullbackLeftArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPullbackLeftArrowValues "article.tex" using GapPullbackLeftArrowValues.Proofs
