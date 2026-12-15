import GapCatJD18.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD18.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD18 "article.tex" using GapCatJD18.Proofs
