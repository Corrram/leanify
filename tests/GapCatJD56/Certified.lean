import GapCatJD56.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD56.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD56 "article.tex" using GapCatJD56.Proofs
