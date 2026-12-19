import GapRightExactSquareReflectionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightExactSquareReflectionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightExactSquareReflectionValues "article.tex" using GapRightExactSquareReflectionValues.Proofs
