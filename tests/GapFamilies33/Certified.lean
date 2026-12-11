import GapFamilies33.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFamilies33.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFamilies33 "article.tex" using GapFamilies33.Proofs
