import GapReopenedA4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReopenedA4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReopenedA4 "article.tex" using GapReopenedA4.Proofs
