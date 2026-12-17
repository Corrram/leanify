import GapCondensedValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCondensedValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCondensedValues "article.tex" using GapCondensedValues.Proofs
