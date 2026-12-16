import GapCatJD23.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD23.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD23 "article.tex" using GapCatJD23.Proofs
