import GapCatJD40.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD40.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD40 "article.tex" using GapCatJD40.Proofs
