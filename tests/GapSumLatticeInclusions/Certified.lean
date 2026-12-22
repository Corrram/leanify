import GapSumLatticeInclusions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSumLatticeInclusions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSumLatticeInclusions "article.tex" using GapSumLatticeInclusions.Proofs
