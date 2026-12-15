import GapCatJD10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD10 "article.tex" using GapCatJD10.Proofs
