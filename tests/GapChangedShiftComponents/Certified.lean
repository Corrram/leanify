import GapChangedShiftComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapChangedShiftComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapChangedShiftComponents "article.tex" using GapChangedShiftComponents.Proofs
