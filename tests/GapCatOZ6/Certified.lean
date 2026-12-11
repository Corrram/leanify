import GapCatOZ6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ6 "article.tex" using GapCatOZ6.Proofs
