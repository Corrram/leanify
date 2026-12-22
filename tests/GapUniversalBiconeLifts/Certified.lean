import GapUniversalBiconeLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUniversalBiconeLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUniversalBiconeLifts "article.tex" using GapUniversalBiconeLifts.Proofs
