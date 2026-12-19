import GapSubfunctorPreimageArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubfunctorPreimageArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubfunctorPreimageArrowValues "article.tex" using GapSubfunctorPreimageArrowValues.Proofs
