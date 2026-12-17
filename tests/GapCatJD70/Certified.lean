import GapCatJD70.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD70.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD70 "article.tex" using GapCatJD70.Proofs
