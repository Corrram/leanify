import GapCatJD66.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD66.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD66 "article.tex" using GapCatJD66.Proofs
