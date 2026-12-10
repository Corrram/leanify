import GapCatVY1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatVY1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatVY1 "article.tex" using GapCatVY1.Proofs
