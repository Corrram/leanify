import GapCatJD67.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD67.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD67 "article.tex" using GapCatJD67.Proofs
