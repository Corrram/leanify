import GapInducedAddMonTransformationComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInducedAddMonTransformationComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInducedAddMonTransformationComponents "article.tex" using GapInducedAddMonTransformationComponents.Proofs
