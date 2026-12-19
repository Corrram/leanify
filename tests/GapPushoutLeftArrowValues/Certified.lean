import GapPushoutLeftArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutLeftArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutLeftArrowValues "article.tex" using GapPushoutLeftArrowValues.Proofs
