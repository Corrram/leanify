import GapCatJD44.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD44.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD44 "article.tex" using GapCatJD44.Proofs
