import GapCatU9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU9 "article.tex" using GapCatU9.Proofs
