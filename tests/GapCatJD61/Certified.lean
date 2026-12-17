import GapCatJD61.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD61.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD61 "article.tex" using GapCatJD61.Proofs
