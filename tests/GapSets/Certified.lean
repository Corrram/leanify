import GapSets.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSets.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSets "article.tex" using GapSets.Proofs
