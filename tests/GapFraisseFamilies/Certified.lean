import GapFraisseFamilies.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFraisseFamilies.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFraisseFamilies "article.tex" using GapFraisseFamilies.Proofs
