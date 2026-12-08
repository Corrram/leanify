import GapTailB2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTailB2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTailB2 "article.tex" using GapTailB2.Proofs
