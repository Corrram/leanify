import GapCatJD69.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD69.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD69 "article.tex" using GapCatJD69.Proofs
