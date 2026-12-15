import GapCatJD6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD6 "article.tex" using GapCatJD6.Proofs
