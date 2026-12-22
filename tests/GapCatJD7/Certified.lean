import GapCatJD7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD7 "article.tex" using GapCatJD7.Proofs
