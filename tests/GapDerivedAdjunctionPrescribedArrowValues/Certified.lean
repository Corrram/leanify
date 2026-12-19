import GapDerivedAdjunctionPrescribedArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDerivedAdjunctionPrescribedArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDerivedAdjunctionPrescribedArrowValues "article.tex" using GapDerivedAdjunctionPrescribedArrowValues.Proofs
