import GapNumbers3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNumbers3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNumbers3 "article.tex" using GapNumbers3.Proofs
