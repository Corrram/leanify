import GapPrincipalFilterBases.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrincipalFilterBases.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrincipalFilterBases "article.tex" using GapPrincipalFilterBases.Proofs
