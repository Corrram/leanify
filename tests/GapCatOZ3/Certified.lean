import GapCatOZ3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ3 "article.tex" using GapCatOZ3.Proofs
