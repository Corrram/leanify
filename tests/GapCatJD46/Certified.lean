import GapCatJD46.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD46.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD46 "article.tex" using GapCatJD46.Proofs
