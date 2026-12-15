import GapCatJD4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD4 "article.tex" using GapCatJD4.Proofs
