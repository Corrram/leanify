import GapTailB1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTailB1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTailB1 "article.tex" using GapTailB1.Proofs
