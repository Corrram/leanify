import GapCatU7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU7 "article.tex" using GapCatU7.Proofs
