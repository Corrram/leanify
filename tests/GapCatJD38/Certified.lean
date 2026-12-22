import GapCatJD38.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD38.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD38 "article.tex" using GapCatJD38.Proofs
