import GapFamilies31.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFamilies31.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFamilies31 "article.tex" using GapFamilies31.Proofs
