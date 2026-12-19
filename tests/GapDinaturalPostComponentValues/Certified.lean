import GapDinaturalPostComponentValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDinaturalPostComponentValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDinaturalPostComponentValues "article.tex" using GapDinaturalPostComponentValues.Proofs
