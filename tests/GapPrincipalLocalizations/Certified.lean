import GapPrincipalLocalizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrincipalLocalizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrincipalLocalizations "article.tex" using GapPrincipalLocalizations.Proofs
