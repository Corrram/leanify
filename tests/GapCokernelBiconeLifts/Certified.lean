import GapCokernelBiconeLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCokernelBiconeLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCokernelBiconeLifts "article.tex" using GapCokernelBiconeLifts.Proofs
