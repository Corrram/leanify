import GapRightFunctorSumComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightFunctorSumComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightFunctorSumComponents "article.tex" using GapRightFunctorSumComponents.Proofs
