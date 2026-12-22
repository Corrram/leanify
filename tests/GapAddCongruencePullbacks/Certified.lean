import GapAddCongruencePullbacks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddCongruencePullbacks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddCongruencePullbacks "article.tex" using GapAddCongruencePullbacks.Proofs
