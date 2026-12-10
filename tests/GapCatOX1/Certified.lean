import GapCatOX1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOX1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOX1 "article.tex" using GapCatOX1.Proofs
