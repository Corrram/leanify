import GapSingleObjectTransformationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSingleObjectTransformationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSingleObjectTransformationValues "article.tex" using GapSingleObjectTransformationValues.Proofs
