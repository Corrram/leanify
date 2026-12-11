import GapCatVY3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatVY3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatVY3 "article.tex" using GapCatVY3.Proofs
