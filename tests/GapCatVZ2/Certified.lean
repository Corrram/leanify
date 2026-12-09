import GapCatVZ2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatVZ2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatVZ2 "article.tex" using GapCatVZ2.Proofs
