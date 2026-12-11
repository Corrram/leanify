import GapCatVZ4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatVZ4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatVZ4 "article.tex" using GapCatVZ4.Proofs
