import GapCatJD15.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD15.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD15 "article.tex" using GapCatJD15.Proofs
