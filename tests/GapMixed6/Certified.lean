import GapMixed6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMixed6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMixed6 "article.tex" using GapMixed6.Proofs
