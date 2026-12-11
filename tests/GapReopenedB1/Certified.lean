import GapReopenedB1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReopenedB1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReopenedB1 "article.tex" using GapReopenedB1.Proofs
