import GapDualJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDualJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDualJC1 "article.tex" using GapDualJC1.Proofs
