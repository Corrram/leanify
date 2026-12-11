import GapFamilies2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFamilies2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFamilies2 "article.tex" using GapFamilies2.Proofs
