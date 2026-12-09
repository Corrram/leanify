import GapCatOZ2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatOZ2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatOZ2 "article.tex" using GapCatOZ2.Proofs
