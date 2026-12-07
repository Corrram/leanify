import GapMaps4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMaps4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMaps4 "article.tex" using GapMaps4.Proofs
