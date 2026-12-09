import GapCatU1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatU1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatU1 "article.tex" using GapCatU1.Proofs
