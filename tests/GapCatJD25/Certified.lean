import GapCatJD25.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCatJD25.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCatJD25 "article.tex" using GapCatJD25.Proofs
