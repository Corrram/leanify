import GapCatU3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU3 "article.tex" using GapCatU3.Proofs
