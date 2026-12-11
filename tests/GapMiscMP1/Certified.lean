import GapMiscMP1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMiscMP1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMiscMP1 "article.tex" using GapMiscMP1.Proofs
