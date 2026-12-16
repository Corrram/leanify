import GapCatJD26.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD26.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD26 "article.tex" using GapCatJD26.Proofs
