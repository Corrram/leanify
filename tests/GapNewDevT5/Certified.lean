import GapNewDevT5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNewDevT5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNewDevT5 "article.tex" using GapNewDevT5.Proofs
