import GapMonObjectIsoComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonObjectIsoComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonObjectIsoComponents "article.tex" using GapMonObjectIsoComponents.Proofs
