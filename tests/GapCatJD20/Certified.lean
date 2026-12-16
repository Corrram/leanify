import GapCatJD20.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD20.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD20 "article.tex" using GapCatJD20.Proofs
