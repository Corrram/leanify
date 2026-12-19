import GapUnopTransformationRemoval.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnopTransformationRemoval.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnopTransformationRemoval "article.tex" using GapUnopTransformationRemoval.Proofs
