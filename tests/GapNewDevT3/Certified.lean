import GapNewDevT3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNewDevT3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNewDevT3 "article.tex" using GapNewDevT3.Proofs
