import GapCatJD50.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD50.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD50 "article.tex" using GapCatJD50.Proofs
