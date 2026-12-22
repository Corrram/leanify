import GapInducedShiftZeroComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInducedShiftZeroComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInducedShiftZeroComponents "article.tex" using GapInducedShiftZeroComponents.Proofs
