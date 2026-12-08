import GapFamilies32.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFamilies32.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFamilies32 "article.tex" using GapFamilies32.Proofs
