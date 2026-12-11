import GapCatOZ8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ8 "article.tex" using GapCatOZ8.Proofs
