import GapCatVZ9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatVZ9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatVZ9 "article.tex" using GapCatVZ9.Proofs
