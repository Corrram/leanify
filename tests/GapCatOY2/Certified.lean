import GapCatOY2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOY2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOY2 "article.tex" using GapCatOY2.Proofs
