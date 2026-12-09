import GapReopenedB2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReopenedB2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReopenedB2 "article.tex" using GapReopenedB2.Proofs
