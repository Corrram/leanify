import GapCatJD43.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD43.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD43 "article.tex" using GapCatJD43.Proofs
