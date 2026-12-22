import GapCatJD1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD1 "article.tex" using GapCatJD1.Proofs
