import GapCatOZ4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ4 "article.tex" using GapCatOZ4.Proofs
