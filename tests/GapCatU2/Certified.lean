import GapCatU2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU2 "article.tex" using GapCatU2.Proofs
