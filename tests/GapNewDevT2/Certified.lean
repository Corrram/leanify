import GapNewDevT2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNewDevT2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNewDevT2 "article.tex" using GapNewDevT2.Proofs
