import GapRightPointwiseUniversalArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightPointwiseUniversalArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightPointwiseUniversalArrowValues "article.tex" using GapRightPointwiseUniversalArrowValues.Proofs
