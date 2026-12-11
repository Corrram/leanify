import GapTail3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTail3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTail3 "article.tex" using GapTail3.Proofs
