import GapAddMonObjectIsoComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddMonObjectIsoComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddMonObjectIsoComponents "article.tex" using GapAddMonObjectIsoComponents.Proofs
