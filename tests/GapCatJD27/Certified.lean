import GapCatJD27.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD27.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD27 "article.tex" using GapCatJD27.Proofs
