import GapSets3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSets3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSets3 "article.tex" using GapSets3.Proofs
