import GapCatJD60.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD60.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD60 "article.tex" using GapCatJD60.Proofs
