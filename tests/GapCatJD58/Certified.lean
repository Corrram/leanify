import GapCatJD58.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD58.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD58 "article.tex" using GapCatJD58.Proofs
