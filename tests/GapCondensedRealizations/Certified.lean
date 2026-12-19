import GapCondensedRealizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCondensedRealizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCondensedRealizations "article.tex" using GapCondensedRealizations.Proofs
