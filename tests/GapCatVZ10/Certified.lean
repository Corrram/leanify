import GapCatVZ10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatVZ10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatVZ10 "article.tex" using GapCatVZ10.Proofs
