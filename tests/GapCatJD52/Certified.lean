import GapCatJD52.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD52.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD52 "article.tex" using GapCatJD52.Proofs
