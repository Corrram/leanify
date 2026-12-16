import GapCatJD37.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD37.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD37 "article.tex" using GapCatJD37.Proofs
