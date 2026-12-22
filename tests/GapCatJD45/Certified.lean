import GapCatJD45.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD45.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD45 "article.tex" using GapCatJD45.Proofs
