import GapCatJD12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD12 "article.tex" using GapCatJD12.Proofs
