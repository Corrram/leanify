import GapCatJD41.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD41.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD41 "article.tex" using GapCatJD41.Proofs
