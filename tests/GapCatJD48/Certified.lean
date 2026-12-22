import GapCatJD48.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD48.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD48 "article.tex" using GapCatJD48.Proofs
