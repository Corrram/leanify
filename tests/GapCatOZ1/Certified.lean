import GapCatOZ1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ1 "article.tex" using GapCatOZ1.Proofs
