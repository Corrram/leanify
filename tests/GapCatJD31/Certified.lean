import GapCatJD31.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD31.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD31 "article.tex" using GapCatJD31.Proofs
