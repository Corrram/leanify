import GapMatchingSieveCompatibility.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatchingSieveCompatibility.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatchingSieveCompatibility "article.tex" using GapMatchingSieveCompatibility.Proofs
