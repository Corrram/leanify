import GapTail2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTail2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTail2 "article.tex" using GapTail2.Proofs
