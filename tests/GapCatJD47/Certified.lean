import GapCatJD47.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD47.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD47 "article.tex" using GapCatJD47.Proofs
