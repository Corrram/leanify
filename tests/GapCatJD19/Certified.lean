import GapCatJD19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD19 "article.tex" using GapCatJD19.Proofs
