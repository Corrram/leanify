import GapCatJD30.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD30.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD30 "article.tex" using GapCatJD30.Proofs
