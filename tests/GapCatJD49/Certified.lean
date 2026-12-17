import GapCatJD49.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD49.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD49 "article.tex" using GapCatJD49.Proofs
