import GapUnopUnopShiftComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnopUnopShiftComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnopUnopShiftComponents "article.tex" using GapUnopUnopShiftComponents.Proofs
