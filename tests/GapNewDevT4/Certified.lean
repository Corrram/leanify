import GapNewDevT4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNewDevT4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNewDevT4 "article.tex" using GapNewDevT4.Proofs
