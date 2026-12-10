import GapMiscMP2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMiscMP2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMiscMP2 "article.tex" using GapMiscMP2.Proofs
