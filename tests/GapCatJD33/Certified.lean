import GapCatJD33.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD33.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD33 "article.tex" using GapCatJD33.Proofs
