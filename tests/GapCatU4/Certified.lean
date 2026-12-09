import GapCatU4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU4 "article.tex" using GapCatU4.Proofs
