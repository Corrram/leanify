import GapReopenedA1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReopenedA1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReopenedA1 "article.tex" using GapReopenedA1.Proofs
