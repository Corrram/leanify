import GapCatOY1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOY1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOY1 "article.tex" using GapCatOY1.Proofs
