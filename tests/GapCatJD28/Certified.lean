import GapCatJD28.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD28.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD28 "article.tex" using GapCatJD28.Proofs
