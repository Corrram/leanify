import GapExponentiablePullbackValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExponentiablePullbackValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExponentiablePullbackValues "article.tex" using GapExponentiablePullbackValues.Proofs
