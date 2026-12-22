import GapCondensedKanRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCondensedKanRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCondensedKanRestrictions "article.tex" using GapCondensedKanRestrictions.Proofs
