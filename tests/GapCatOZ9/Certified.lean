import GapCatOZ9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ9 "article.tex" using GapCatOZ9.Proofs
