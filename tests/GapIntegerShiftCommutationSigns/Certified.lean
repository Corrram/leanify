import GapIntegerShiftCommutationSigns.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntegerShiftCommutationSigns.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntegerShiftCommutationSigns "article.tex" using GapIntegerShiftCommutationSigns.Proofs
