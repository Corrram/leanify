import GapInducedCommMonTransformationComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInducedCommMonTransformationComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInducedCommMonTransformationComponents "article.tex" using GapInducedCommMonTransformationComponents.Proofs
