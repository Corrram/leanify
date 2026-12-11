import GapReopenedB3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReopenedB3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReopenedB3 "article.tex" using GapReopenedB3.Proofs
