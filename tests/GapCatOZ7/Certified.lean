import GapCatOZ7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ7 "article.tex" using GapCatOZ7.Proofs
