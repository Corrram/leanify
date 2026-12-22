import GapPushoutRightArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutRightArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutRightArrowValues "article.tex" using GapPushoutRightArrowValues.Proofs
