import GapShiftFamilyPostcompositionIsoValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShiftFamilyPostcompositionIsoValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShiftFamilyPostcompositionIsoValues "article.tex" using GapShiftFamilyPostcompositionIsoValues.Proofs
