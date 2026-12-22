import GapCatJD59.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD59.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD59 "article.tex" using GapCatJD59.Proofs
