import GapCalculus2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCalculus2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCalculus2 "article.tex" using GapCalculus2.Proofs
