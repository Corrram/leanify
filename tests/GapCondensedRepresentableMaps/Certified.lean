import GapCondensedRepresentableMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCondensedRepresentableMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCondensedRepresentableMaps "article.tex" using GapCondensedRepresentableMaps.Proofs
