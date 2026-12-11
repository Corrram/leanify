import GapReopenedA3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReopenedA3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReopenedA3 "article.tex" using GapReopenedA3.Proofs
