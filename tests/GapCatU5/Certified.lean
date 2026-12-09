import GapCatU5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU5 "article.tex" using GapCatU5.Proofs
