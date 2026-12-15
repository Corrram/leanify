import GapCatJD9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD9 "article.tex" using GapCatJD9.Proofs
